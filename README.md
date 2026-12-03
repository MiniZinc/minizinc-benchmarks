# The MiniZinc Benchmark Suite

This is a collection of MiniZinc benchmark instances.

They are derived from models used in the MiniZinc Challenge.

## Structure

- `problems/<problem>/<model>.mzp` A project file which can be opened in the MiniZincIDE or playground
- `problems/<problem>/<model>.mzn` The model file for the problem
- `problems/<problem>/data/<data>.json` The data files in JSON format
- `problems/<problem>/metadata.json` Metadata for the problem

## Website

The catalogue at <https://benchmarks.minizinc.org> is generated from this repository by `scripts/build-site.py`, using the templates and static files in `www/`. The [Website workflow](.github/workflows/pages.yml) builds it for every pull request that touches `problems/`, `scripts/build-site.py` or `www/`, and deploys it to GitHub Pages on pushes to `main`. The build fails if a problem's `metadata.json`, `.mzp` project or `README.md` is inconsistent, for example when a challenge instance is not in `data/`.

To preview it locally:

```sh
pip install -r www/requirements.txt
python scripts/build-site.py
python -m http.server -d _site
```

Data files are not copied into the site: problem pages link to them on GitHub at the commit that was built. READMEs are rendered as CommonMark with tables; write math as `$...$` or `$$...$$`, which also renders on GitHub.

## Quality criteria

All models in this repository should satisfy the following quality criteria:

- Compile successfully with the most recent version of MiniZinc
- Consistent comments
  - Short problem description (not replicating the `README.md`)
  - Comments on "interesting" constraints
- Use idiomatic MiniZinc
  - Use enums and option types where possible
  - Use Boolean variables instead of 0/1 variables
  - Only have domains on defined variables when necessary
- Have no infinite domains (`var int`) in the generated FlatZinc
- Do not use `lb`, `ub`, `dom`, unless well justified (such as in user-defined predicates)
- Do not use multiple model files instead of data files unless absolutely necessary
- Comply with MiniZinc challenge search strategy rules
