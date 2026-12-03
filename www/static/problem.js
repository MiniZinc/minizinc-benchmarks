// Shows the MiniZinc Playground beside the problem description.
(() => {
    const toggles = Array.from(document.querySelectorAll('.playground-toggle'));
    const pane = document.getElementById('playground-pane');
    const iframe = document.getElementById('playground');
    const narrow = window.matchMedia('(max-width: 1023px)');
    const main = document.getElementById('main');
    let split = null;

    // The README pane scrolls by itself while the playground is open and the window scrolls
    // otherwise, and text rewraps at the new width. To keep the reader's place, note the first
    // element at the top of the visible area before the change and put it back there after.
    const ANCHORS = 'h1, h2, h3, h4, p, li, pre, table, dl, .buttons';

    function viewTop() {
        return document.body.classList.contains('playground-open') ? main.getBoundingClientRect().top : 0;
    }

    function captureAnchor() {
        const top = viewTop();
        for (const el of main.querySelectorAll(ANCHORS)) {
            const rect = el.getBoundingClientRect();
            if (rect.bottom > top) return { el, offset: rect.top - top };
        }
        return null;
    }

    function restoreAnchor(anchor) {
        if (!anchor) return;
        const delta = anchor.el.getBoundingClientRect().top - viewTop() - anchor.offset;
        if (document.body.classList.contains('playground-open')) main.scrollTop += delta;
        else window.scrollBy(0, delta);
    }

    function setToggles(open) {
        for (const t of toggles) {
            t.setAttribute('aria-expanded', String(open));
            t.textContent = open ? 'Close Playground' : 'Open in Playground';
        }
    }

    function open() {
        if (narrow.matches) {
            window.open(pane.dataset.src, '_blank', 'noopener');
            return;
        }
        if (!iframe.getAttribute('src')) iframe.src = pane.dataset.src;
        const anchor = captureAnchor();
        pane.hidden = false;
        document.body.classList.add('playground-open');
        if (!split) {
            split = Split(['#main', '#playground-pane'], { sizes: [45, 55], minSize: [320, 360], gutterSize: 8 });
        }
        restoreAnchor(anchor);
        setToggles(true);
        if (location.hash !== '#playground') history.replaceState(null, '', '#playground');
    }

    function close() {
        const anchor = captureAnchor();
        if (split) {
            split.destroy();
            split = null;
        }
        pane.hidden = true;
        document.body.classList.remove('playground-open');
        restoreAnchor(anchor);
        setToggles(false);
        if (location.hash === '#playground') history.replaceState(null, '', location.pathname + location.search);
    }

    for (const t of toggles) t.addEventListener('click', () => (pane.hidden ? open() : close()));
    document.getElementById('playground-close').addEventListener('click', close);
    narrow.addEventListener('change', () => narrow.matches && close());
    if (location.hash === '#playground') open();
})();
