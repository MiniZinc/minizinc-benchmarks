#!/usr/bin/env python3
"""Build the static benchmark browser website.

Reads every problem in problems/ (metadata.json, the .mzp project, the model
and README.md), validates it, and renders HTML pages into the output directory
(default: _site/). Data files are not copied: they are linked on
raw.githubusercontent.com at the commit being built, which keeps the site small.

Environment (set automatically by GitHub Actions):
  GITHUB_REPOSITORY  owner/repo used for GitHub links (default MiniZinc/minizinc-benchmarks)
  GITHUB_SHA         commit that file links are pinned to (default: --ref or "main")
  GITHUB_REF_NAME    branch used for "Edit" links (default: main)

Usage:
  python scripts/build-site.py [--out _site] [--ref main]
  python -m http.server -d _site   # preview at http://localhost:8000
"""

import argparse
import html
import json
import os
import re
import shutil
import sys
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import quote

from jinja2 import Environment, FileSystemLoader, StrictUndefined
from markupsafe import Markup, escape
from markdown_it import MarkdownIt
from mdit_py_plugins.dollarmath import dollarmath_plugin

ROOT = Path(__file__).resolve().parent.parent
PROBLEMS = ROOT / "problems"
EXCLUDED = ROOT / "excluded"
WWW = ROOT / "www"

TYPES = {"combi": "Combinatorial", "real": "Real-world", "puzzle": "Puzzle"}
KINDS = {"min": "Minimise", "max": "Maximise", "sat": "Satisfy"}
SCHEME = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*:")


class Links:
    """Builds GitHub URLs for the repository at the commit being built."""

    def __init__(self, repo, ref, branch):
        self.repo, self.ref, self.branch = repo, ref, branch

    def raw(self, path):
        return f"https://raw.githubusercontent.com/{self.repo}/{self.ref}/{quote(path)}"

    def blob(self, path):
        return f"https://github.com/{self.repo}/blob/{self.ref}/{quote(path)}"

    def tree(self, path=""):
        return f"https://github.com/{self.repo}/tree/{self.ref}/{quote(path)}"

    def edit(self, path):
        return f"https://github.com/{self.repo}/edit/{self.branch}/{quote(path)}"

    def commit(self):
        return f"https://github.com/{self.repo}/commit/{self.ref}"

    def playground(self, path):
        return "https://play.minizinc.org/#url=" + quote(self.raw(path), safe="")


def make_markdown(links):
    math_used = []

    def render_math(content, options):
        math_used.append(True)
        content = html.escape(content)
        return f"\\[{content}\\]" if options["display_mode"] else f"\\({content}\\)"

    md = MarkdownIt("commonmark", {"html": False, "linkify": True}).enable(["table", "strikethrough", "linkify"])
    md.use(dollarmath_plugin, allow_digits=False, renderer=render_math)

    def rewrite_relative_links(state):
        """Point relative links and images in a README at the file on GitHub."""
        base = state.env["base"]
        for token in state.tokens:
            for child in token.children or []:
                attr = "href" if child.type == "link_open" else "src" if child.type == "image" else None
                if attr is None:
                    continue
                url = child.attrGet(attr)
                if not url or url.startswith(("#", "/")) or SCHEME.match(url):
                    continue
                path = f"{base}/{url.removeprefix('./')}"
                child.attrSet(attr, links.raw(path) if attr == "src" else links.blob(path))

    md.core.ruler.push("rewrite_relative_links", rewrite_relative_links)

    def render(text, base):
        math_used.clear()
        out = md.render(text, {"base": base})
        return out, bool(math_used)

    return md, render


TEX_SYMBOLS = {
    "times": "×", "cdot": "·", "ldots": "…", "cdots": "…", "leq": "≤", "le": "≤", "geq": "≥", "ge": "≥",
    "neq": "≠", "in": "∈", "infty": "∞", "sum": "Σ", "sqrt": "√", "eta": "η", "lfloor": "⌊", "rfloor": "⌋",
    "left": "", "right": "", ",": " ",
}


def tex_to_text(tex):
    """Approximate inline TeX as plain text, for summaries shown without MathJax."""
    tex = tex.replace("\\{", "\0").replace("\\}", "\1")  # keep escaped (literal) braces
    tex = re.sub(r"\\(?:text|texttt|mathrm|mathbf|mathit)\{([^}]*)\}", r"\1", tex)
    tex = re.sub(r"\\([a-zA-Z]+|,)", lambda m: TEX_SYMBOLS.get(m.group(1), m.group(1)), tex)
    return tex.replace("{", "").replace("}", "").replace("\0", "{").replace("\1", "}")


def plain_text(markdown_inline):
    text = re.sub(r"\$\$?([^$]+)\$\$?", lambda m: tex_to_text(m.group(1)), markdown_inline)
    text = re.sub(r"\[([^\]]*)\]\(([^)]*)\)", r"\1", text)
    text = re.sub(r"[*`]|(?<!\w)_+|_+(?!\w)", "", text)  # emphasis and code marks, not snake_case
    return re.sub(r"\s+", " ", text).strip()


def split_readme(text):
    """Return (title, body without the leading H1, summary paragraph)."""
    lines = text.splitlines()
    title = None
    for i, line in enumerate(lines):
        if not line.strip():
            continue
        if line.startswith("# "):
            title = plain_text(line[2:])
            lines = lines[:i] + lines[i + 1 :]
        break
    body = "\n".join(lines)
    summary = ""
    for block in re.split(r"\n\s*\n", body):
        block = re.sub(r"^#.*$", "", block, flags=re.M).strip()
        if block and not block.startswith(("#", "-", "*", "|", "```", ">", "1.", "$$")):
            # Stop where a list starts without a blank line before it.
            lines = re.split(r"\n\s*(?:[-*+]|\d+\.)\s", block)[0]
            summary = plain_text(lines)
            break
    if len(summary) > 240:
        summary = summary[:240].rsplit(" ", 1)[0] + "…"
    elif summary.endswith(":"):  # introduces a list that the summary leaves out
        summary = summary[:-1] + "…"
    return title, body, summary


def breakable(name):
    """Escape a file name, allowing line breaks after separators so long names wrap cleanly."""
    return Markup(re.sub(r"([_.\-])", r"\1<wbr>", str(escape(name))))


def human_size(n):
    for unit in ("B", "KB", "MB"):
        if n < 1024:
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024
    return f"{n:.1f} GB"


def load_problem(directory, links, render, errors):
    name = directory.name
    rel = f"problems/{name}"

    def error(message):
        errors.append(f"{name}: {message}")

    try:
        meta = json.loads((directory / "metadata.json").read_text(encoding="utf-8"))
    except (OSError, ValueError) as e:
        error(f"cannot read metadata.json: {e}")
        return None
    for key in ("type", "kind", "globals", "challenges"):
        if key not in meta:
            error(f"metadata.json is missing '{key}'")
            return None
    if meta["type"] not in TYPES:
        error(f"metadata.json has unknown type {meta['type']!r} (expected one of {', '.join(TYPES)})")
    if meta["kind"] not in KINDS:
        error(f"metadata.json has unknown kind {meta['kind']!r} (expected one of {', '.join(KINDS)})")

    mzp = directory / f"{name}.mzp"
    try:
        project_files = json.loads(mzp.read_text(encoding="utf-8"))["projectFiles"]
    except (OSError, ValueError, KeyError) as e:
        error(f"cannot read {mzp.name}: {e}")
        project_files = []
    models = [f for f in project_files if f.endswith(".mzn")]
    if not models:
        models = sorted(p.name for p in directory.glob("*.mzn"))
    if not models:
        error("no model (.mzn) file found")
        return None
    model = models[0]
    model_path = directory / model
    if not model_path.exists():
        error(f"{mzp.name} lists {model}, which does not exist")
        return None

    data_dir = directory / "data"
    data_files = sorted(p.name for p in data_dir.iterdir() if p.is_file()) if data_dir.exists() else []
    sizes = {f: (data_dir / f).stat().st_size for f in data_files}

    challenges = []
    used_by = {}
    for challenge in sorted(meta["challenges"], key=lambda c: -c["year"]):
        for instance in challenge["instances"]:
            if instance not in sizes:
                error(f"{challenge['year']} instance {instance!r} is not in data/")
            used_by.setdefault(instance, []).append(challenge["year"])
        challenges.append(
            {
                "year": challenge["year"],
                "instances": [
                    {"file": i, "url": links.raw(f"{rel}/data/{i}"), "size": human_size(sizes.get(i, 0))}
                    for i in challenge["instances"]
                ],
            }
        )

    readme_path = directory / "README.md"
    if readme_path.exists():
        title, body, summary = split_readme(readme_path.read_text(encoding="utf-8"))
        readme_html, has_math = render(body, rel)
    else:
        error("README.md is missing")
        title, summary, readme_html, has_math = None, "", "", False

    model_size = model_path.stat().st_size
    years = sorted({c["year"] for c in challenges})
    globals_ = sorted(set(meta["globals"]))
    return {
        "name": name,
        "title": title or name,
        "summary": summary,
        "type": meta["type"],
        "type_label": TYPES.get(meta["type"], meta["type"]),
        "kind": meta["kind"],
        "kind_label": KINDS.get(meta["kind"], meta["kind"]),
        "rc": bool(meta.get("rc")),
        "sbc": bool(meta.get("sbc")),
        "globals": globals_,
        "years": years,
        "challenges": challenges,
        "instance_count": sum(len(c["instances"]) for c in challenges),
        "data_files": [
            {
                "file": f,
                "url": links.raw(f"{rel}/data/{f}"),
                "size": human_size(sizes[f]),
                "years": sorted(used_by.get(f, []), reverse=True),
            }
            for f in data_files
        ],
        "model": model,
        "model_size": human_size(model_size),
        "readme_html": readme_html,
        "has_math": has_math,
        "urls": {
            "model": links.blob(f"{rel}/{model}"),
            "files": links.tree(rel),
            "edit_readme": links.edit(f"{rel}/README.md"),
            "playground": links.playground(f"{rel}/{name}.mzp"),
        },
    }


def load_excluded(links):
    """Challenge problems left out of the benchmarks: machine-generated instances with no README."""
    excluded = []
    for directory in sorted(EXCLUDED.iterdir(), key=lambda d: d.name.casefold()):
        if not directory.is_dir():
            continue
        instances = {p.name for p in directory.glob("*.mzn")}
        years_file = directory / "years.json"
        info = json.loads(years_file.read_text(encoding="utf-8")) if years_file.exists() else {}
        years = sorted({y for f, v in info.items() if f in instances for y in v.get("years", [])})
        excluded.append(
            {
                "name": directory.name,
                "years": years,
                "instance_count": len(instances),
                "url": links.tree(f"excluded/{directory.name}"),
            }
        )
    return excluded


def export_record(p):
    """The public JSON form of a problem, written to problems.json."""
    return {
        "name": p["name"],
        "title": p["title"],
        "summary": p["summary"],
        "type": p["type"],
        "kind": p["kind"],
        "rc": p["rc"],
        "sbc": p["sbc"],
        "globals": p["globals"],
        "model": p["model"],
        "challenges": [{"year": c["year"], "instances": [i["file"] for i in c["instances"]]} for c in p["challenges"]],
        "data_files": [d["file"] for d in p["data_files"]],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--out", type=Path, default=ROOT / "_site", help="output directory (default: _site)")
    parser.add_argument("--ref", default="main", help="git ref for file links when GITHUB_SHA is unset")
    args = parser.parse_args()

    links = Links(
        repo=os.environ.get("GITHUB_REPOSITORY", "MiniZinc/minizinc-benchmarks"),
        ref=os.environ.get("GITHUB_SHA", args.ref),
        branch=os.environ.get("GITHUB_REF_NAME", "main"),
    )
    _, render = make_markdown(links)

    errors = []
    problems = []
    for directory in sorted(PROBLEMS.iterdir(), key=lambda d: d.name.casefold()):
        if directory.is_dir():
            problem = load_problem(directory, links, render, errors)
            if problem:
                problems.append(problem)
    if errors:
        print(f"{len(errors)} problem(s) found while building the site:", file=sys.stderr)
        for e in errors:
            print(f"  {e}", file=sys.stderr)
        sys.exit(1)

    global_counts = Counter(g for p in problems for g in p["globals"])
    year_counts = Counter(y for p in problems for y in p["years"])
    year_instances = Counter()
    for p in problems:
        for c in p["challenges"]:
            year_instances[c["year"]] += len(c["instances"])

    env = Environment(
        loader=FileSystemLoader(WWW / "templates"),
        autoescape=True,
        undefined=StrictUndefined,
        trim_blocks=True,
        lstrip_blocks=True,
    )
    env.filters["breakable"] = breakable
    site = {
        "repo_url": f"https://github.com/{links.repo}",
        "commit_url": links.commit(),
        "ref": links.ref,
        "commit": links.ref[:7] if re.fullmatch(r"[0-9a-f]{40}", links.ref) else links.ref,
        "built": datetime.now(timezone.utc).strftime("%Y-%m-%d"),
        "problem_count": len(problems),
        "instance_count": sum(p["instance_count"] for p in problems),
        "first_year": min(year_counts),
        "last_year": max(year_counts),
    }

    out = args.out
    if out.exists():
        shutil.rmtree(out)
    out.mkdir(parents=True)
    shutil.copytree(WWW / "static", out / "static")

    def write(path, template, depth, nav=None, **context):
        target = out / path / "index.html" if path else out / "index.html"
        target.parent.mkdir(parents=True, exist_ok=True)
        root = "../" * depth
        html_text = env.get_template(template).render(
            site=site, root=root, nav=nav, types=TYPES, kinds=KINDS, **context
        )
        target.write_text(html_text, encoding="utf-8")

    years_desc = sorted(year_counts, reverse=True)
    globals_sorted = sorted(global_counts, key=lambda g: (-global_counts[g], g))
    write(
        "",
        "index.html",
        0,
        nav="problems",
        problems=problems,
        years=years_desc,
        year_counts=year_counts,
        globals=globals_sorted,
        global_counts=global_counts,
        type_counts=Counter(p["type"] for p in problems),
        kind_counts=Counter(p["kind"] for p in problems),
        rc_count=sum(p["rc"] for p in problems),
        sbc_count=sum(p["sbc"] for p in problems),
    )
    for p in problems:
        write(f"problems/{p['name']}", "problem.html", 2, nav="problems", p=p)
    write(
        "globals",
        "globals.html",
        1,
        nav="globals",
        globals=sorted(global_counts),
        global_counts=global_counts,
    )
    for g in global_counts:
        write(
            f"globals/{g}",
            "list.html",
            2,
            nav="globals",
            heading=g,
            kicker="Global constraint",
            filter_url=f"?global={quote(g)}",
            problems=[p for p in problems if g in p["globals"]],
        )
    write(
        "challenges",
        "challenges.html",
        1,
        nav="challenges",
        years=years_desc,
        year_counts=year_counts,
        year_instances=year_instances,
        excluded=load_excluded(links),
    )
    for y in year_counts:
        write(
            f"challenges/{y}",
            "list.html",
            2,
            nav="challenges",
            heading=f"MiniZinc Challenge {y}",
            kicker="Challenge",
            filter_url=f"?year={y}",
            problems=[p for p in problems if y in p["years"]],
        )
    (out / "problems.json").write_text(
        json.dumps([export_record(p) for p in problems], indent=1, ensure_ascii=False), encoding="utf-8"
    )
    print(f"Built {len(problems)} problems, {len(global_counts)} globals, {len(year_counts)} years into {out}")


if __name__ == "__main__":
    main()
