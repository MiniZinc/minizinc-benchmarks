// Mobile navigation menu toggle.
for (const burger of document.querySelectorAll('.navbar-burger')) {
    burger.addEventListener('click', () => {
        const menu = document.getElementById(burger.dataset.target);
        const open = burger.classList.toggle('is-active');
        menu.classList.toggle('is-active', open);
        burger.setAttribute('aria-expanded', String(open));
    });
}
