// Client-side filtering, sorting and URL state for the problem list.
(() => {
    const table = document.getElementById('problem-table');
    const tbody = table.tBodies[0];
    const words = (s) => s.split(' ').filter(Boolean);
    const rows = Array.from(tbody.rows).map((tr) => {
        const years = words(tr.dataset.years);
        return {
            tr,
            name: tr.dataset.name,
            type: tr.dataset.type,
            kind: tr.dataset.kind,
            years: new Set(years),
            globals: new Set(words(tr.dataset.globals)),
            flags: new Set([tr.dataset.rc === '1' && 'rc', tr.dataset.sbc === '1' && 'sbc'].filter(Boolean)),
            search: tr.dataset.search,
            instances: Number(tr.dataset.instances),
            latest: years.length ? Math.max(...years.map(Number)) : 0,
        };
    });

    // The previous version of this page used #<problem> links: send those to the problem's page.
    const legacy = decodeURIComponent(location.hash.slice(1));
    if (legacy && rows.some((r) => r.name === legacy)) {
        location.replace(`problems/${encodeURIComponent(legacy)}/`);
        return;
    }

    const boxes = Array.from(document.querySelectorAll('input[data-facet]'));
    const search = document.getElementById('search');
    const globalMode = document.getElementById('global-mode');
    const globalSearch = document.getElementById('global-search');
    const resultCount = document.getElementById('result-count');
    const noResults = document.getElementById('no-results');
    const headers = Array.from(table.tHead.querySelectorAll('th[data-sort]'));
    const FACETS = ['year', 'global', 'type', 'kind', 'flag'];
    const countEls = new Map(
        Array.from(document.querySelectorAll('[data-facet-count]')).map((el) => [el.dataset.facetCount, el])
    );

    const SORTS = {
        name: { dir: 1, key: (r) => r.name.toLowerCase() },
        type: { dir: 1, key: (r) => r.type },
        kind: { dir: 1, key: (r) => r.kind },
        latest: { dir: -1, key: (r) => r.latest },
        instances: { dir: -1, key: (r) => r.instances },
    };
    let sort = { by: 'name', dir: 1 };

    function selection() {
        const sel = Object.fromEntries(FACETS.map((f) => [f, new Set()]));
        for (const box of boxes) {
            if (box.checked) sel[box.dataset.facet].add(box.value);
        }
        return sel;
    }

    // `skip` names a facet to ignore, used to count the options of an OR facet.
    function matches(r, state, skip) {
        const { sel, terms, mode } = state;
        if (terms.length && !terms.every((t) => r.search.includes(t))) return false;
        if (skip !== 'year' && sel.year.size && ![...sel.year].some((y) => r.years.has(y))) return false;
        if (skip !== 'global' && sel.global.size) {
            const has = (g) => r.globals.has(g);
            if (mode === 'all' ? ![...sel.global].every(has) : ![...sel.global].some(has)) return false;
        }
        if (skip !== 'type' && sel.type.size && !sel.type.has(r.type)) return false;
        if (skip !== 'kind' && sel.kind.size && !sel.kind.has(r.kind)) return false;
        if (![...sel.flag].every((f) => r.flags.has(f))) return false;
        return true;
    }

    function rowHas(r, facet, value) {
        switch (facet) {
            case 'year': return r.years.has(value);
            case 'global': return r.globals.has(value);
            case 'type': return r.type === value;
            case 'kind': return r.kind === value;
            case 'flag': return r.flags.has(value);
        }
        return false;
    }

    function updateCounts(state) {
        // For OR facets the count ignores that facet's own selection; for AND facets
        // (flags, and globals in "match all" mode) it narrows the current results.
        const isAnd = (f) => f === 'flag' || (f === 'global' && state.mode === 'all');
        const pools = Object.fromEntries(
            FACETS.map((f) => [f, rows.filter((r) => matches(r, state, isAnd(f) ? null : f))])
        );
        for (const box of boxes) {
            const { facet } = box.dataset;
            const n = pools[facet].filter((r) => rowHas(r, facet, box.value)).length;
            const el = countEls.get(`${facet}:${box.value}`);
            if (el) el.textContent = n;
            box.closest('label').classList.toggle('is-empty', n === 0 && !box.checked);
        }
    }

    function applySort() {
        const { key } = SORTS[sort.by];
        const sorted = [...rows].sort((a, b) => {
            const ka = key(a), kb = key(b);
            if (ka < kb) return -sort.dir;
            if (ka > kb) return sort.dir;
            return a.name.toLowerCase() < b.name.toLowerCase() ? -1 : 1;
        });
        for (const r of sorted) tbody.appendChild(r.tr);
        for (const th of headers) {
            if (th.dataset.sort === sort.by) th.setAttribute('aria-sort', sort.dir > 0 ? 'ascending' : 'descending');
            else th.removeAttribute('aria-sort');
        }
    }

    function writeUrl(state) {
        const params = new URLSearchParams();
        const q = search.value.trim();
        if (q) params.set('q', q);
        for (const f of FACETS) {
            if (state.sel[f].size) params.set(f, [...state.sel[f]].join(','));
        }
        if (state.mode === 'all') params.set('gmode', 'all');
        if (sort.by !== 'name' || sort.dir !== 1) params.set('sort', `${sort.by}${sort.dir > 0 ? '' : '-desc'}`);
        const query = params.toString().replace(/%2C/g, ',');
        history.replaceState(null, '', query ? `?${query}` : location.pathname);
    }

    function readUrl() {
        const params = new URLSearchParams(location.search);
        search.value = params.get('q') || '';
        globalMode.value = params.get('gmode') === 'all' ? 'all' : 'any';
        for (const box of boxes) {
            box.checked = (params.get(box.dataset.facet) || '').split(',').includes(box.value);
        }
        const s = (params.get('sort') || '').match(/^(\w+?)(-desc)?$/);
        if (s && SORTS[s[1]]) sort = { by: s[1], dir: s[2] ? -1 : 1 };
    }

    function update() {
        const state = {
            sel: selection(),
            terms: search.value.toLowerCase().split(/\s+/).filter(Boolean),
            mode: globalMode.value,
        };
        let shown = 0;
        for (const r of rows) {
            const ok = matches(r, state);
            r.tr.hidden = !ok;
            if (ok) shown++;
        }
        resultCount.textContent = shown === rows.length ? `${rows.length} problems` : `${shown} of ${rows.length} problems`;
        noResults.classList.toggle('is-hidden', shown > 0);
        updateCounts(state);
        writeUrl(state);
    }

    function filterGlobalOptions() {
        const q = globalSearch.value.trim().toLowerCase();
        for (const label of document.querySelectorAll('#global-options label')) {
            const box = label.querySelector('input');
            label.hidden = Boolean(q) && !box.value.includes(q) && !box.checked;
        }
    }

    for (const box of boxes) box.addEventListener('change', update);
    search.addEventListener('input', update);
    globalMode.addEventListener('change', update);
    globalSearch.addEventListener('input', filterGlobalOptions);
    document.getElementById('reset').addEventListener('click', () => {
        for (const box of boxes) box.checked = false;
        search.value = '';
        globalSearch.value = '';
        globalMode.value = 'any';
        filterGlobalOptions();
        update();
    });
    for (const th of headers) {
        th.tabIndex = 0;
        const activate = () => {
            const by = th.dataset.sort;
            sort = sort.by === by ? { by, dir: -sort.dir } : { by, dir: SORTS[by].dir };
            applySort();
            update();
        };
        th.addEventListener('click', activate);
        th.addEventListener('keydown', (e) => {
            if (e.key === 'Enter' || e.key === ' ') {
                e.preventDefault();
                activate();
            }
        });
    }

    readUrl();
    applySort();
    update();
})();
