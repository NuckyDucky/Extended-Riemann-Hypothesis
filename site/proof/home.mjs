// The homepage reads the original cylinder; it does not calculate a second model.
const frame = document.querySelector('#prime-cylinder-frame');
if (frame) {
  const origin = new URL(frame.src, location.href).origin;
  const outputs = Object.fromEntries(['cutoff', 'prime', 'score', 'area']
    .map(name => [name, document.querySelector('#reading-' + name)]));
  const moveNames = {fixed: 'all fixed', swap: 'swap', turn: 'three-cycle', ramified: 'ramified'};
  const finite = value => typeof value === 'number' && Number.isFinite(value);
  let lastHeight = 0;
  function resize(height) {
    if (!finite(height) || height <= 0) return;
    const next = Math.ceil(Math.max(320, Math.min(4500, height))) + 2;
    if (next !== lastHeight) {
      frame.style.height = next + 'px';
      lastHeight = next;
    }
  }
  function showReading(reading) {
    if (!reading || ![reading.x, reading.prime, reading.score, reading.smaller].every(finite)) return;
    outputs.cutoff.textContent = reading.x.toFixed(2);
    outputs.prime.textContent = reading.prime + ' · ' + (moveNames[reading.move] || 'prime event');
    outputs.score.textContent = (reading.score < 0 ? '−' : '+') + Math.abs(reading.score).toFixed(6);
    outputs.area.textContent = reading.smaller.toFixed(6);
    outputs.score.dataset.sign = reading.score < 0 ? 'negative' : 'positive';
    frame.closest('figure').dataset.playing = String(Boolean(reading.playing));
  }
  function syncLoadedFrame() {
    // An eager iframe can report before a deferred module has attached its
    // listener. Read its existing same-origin state at startup and on load too.
    try {
      const doc = frame.contentDocument;
      const content = doc?.querySelector('main.standalone-figure');
      if (content) resize(content.getBoundingClientRect().height);
      showReading(doc?.querySelector('#sextic-prime-horn')?.erhReading);
    } catch {
      // A browser may temporarily withhold the child document while navigating.
    }
  }
  window.addEventListener('message', event => {
    if (event.source !== frame.contentWindow || event.origin !== origin) return;
    const message = event.data;
    if (!message || typeof message !== 'object') return;
    if (message.type === 'erh:cylinder-resize') resize(message.height);
    if (message.type === 'erh:cylinder-reading') showReading(message.detail);
  });
  frame.addEventListener('load', syncLoadedFrame);
  syncLoadedFrame();
}

// Keep the compact article navigation in sync without intercepting native links.
const chapterLinks = [...document.querySelectorAll('.article-contents a')];
const chapters = chapterLinks.map(link => document.querySelector(link.hash)).filter(Boolean);
if ('IntersectionObserver' in window && chapters.length) {
  const observer = new IntersectionObserver(entries => {
    const entry = entries.find(item => item.isIntersecting);
    if (!entry) return;
    for (const link of chapterLinks) {
      if (link.hash === '#' + entry.target.id) link.setAttribute('aria-current', 'location');
      else link.removeAttribute('aria-current');
    }
  }, {rootMargin: '-8% 0px -72% 0px', threshold: 0});
  chapters.forEach(chapter => observer.observe(chapter));
}
