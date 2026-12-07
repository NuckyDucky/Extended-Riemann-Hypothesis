import assert from 'node:assert/strict';
import { mkdir, readFile, writeFile } from 'node:fs/promises';
import { join } from 'node:path';
import { runInNewContext } from 'node:vm';

const [site, generatedMap] = process.argv.slice(2);
if (!site || !generatedMap) {
  throw new Error('Usage: node tools/package_two_input_map.mjs SITE_DIRECTORY GENERATED_MAP_DIRECTORY');
}

const reportPath = new URL(
  '../archive/2026-11-20-hurwitz-speed-mean-square-v001/two-inputs.json', import.meta.url,
);
const mapBasename = 'two-input-dottie-map';
const pairField = 'determinant_pair_at_real_part_1';
const rootPage = join(site, 'index.html');
const rootNav = '<nav aria-label="Graph navigation"><a href="../">Proof and repository</a> · ' +
  '<a href="../two-input/">Two-input spectral map</a> · <a href="../lab/">Interactive lab</a></nav>';
const [root, map, png, reportJSON] = await Promise.all([
  readFile(rootPage, 'utf8'),
  readFile(join(generatedMap, mapBasename + '.html'), 'utf8'),
  readFile(join(generatedMap, mapBasename + '.png')),
  readFile(reportPath, 'utf8'),
]);
const { indexed_products: products } = JSON.parse(reportJSON);

assert(root.includes('<body><main>'), 'Expected the sixth-zero page to contain its main element');
assert(map.includes('<nav aria-label="Research links">'), 'Expected the interactive map to contain its research links');
const interactivePage = map.replace(
  '<nav aria-label="Research links">',
  '<nav aria-label="Graph and research links">' +
  '<a href="../">Proof and repository</a>' +
  '<a href="../graphs/">Sixth-zero graph</a>' +
  '<a href="../lab/">Interactive lab</a>' +
  '<a href="./two-input-dottie-map.png" download>Download map PNG</a>',
);

const embeddedImage = interactivePage.match(/src="data:image\/png;base64,([^"]+)"/);
assert(embeddedImage, 'Expected the standalone page to embed its map PNG');
assert(Buffer.from(embeddedImage[1], 'base64').equals(png), 'Download differs from the embedded PNG');

const elements = new Map();
function makeElement() {
  const listeners = new Map();
  const attributes = new Map();
  return {
    style: {},
    textContent: '',
    addEventListener(event, listener) { listeners.set(event, listener); },
    setAttribute(name, value) { attributes.set(name, value); },
    getAttribute(name) { return attributes.get(name); },
    click() { listeners.get('click')(); },
  };
}

const presets = [...interactivePage.matchAll(
  /<button\b[^>]*\bdata-h="(-?1)"\s+data-k="(-?1)"[^>]*>([^<]+)<\/button>/g,
)].map(([, h, k, textContent]) => ({ ...makeElement(), dataset: { h, k }, textContent }));
const document = {
  querySelectorAll(selector) {
    assert.equal(selector, 'button[data-h]');
    return presets;
  },
  getElementById(id) {
    assert(interactivePage.includes('id="' + id + '"'), 'Expected element #' + id);
    if (!elements.has(id)) elements.set(id, makeElement());
    return elements.get(id);
  },
};
const script = interactivePage.match(/<script>([\s\S]+?)<\/script>/);
assert(script, 'Expected interactive map JavaScript');
runInNewContext(script[1], {
  document,
  setTimeout: callback => callback(),
  clearTimeout() {},
}, { timeout: 2_000, filename: 'two-input/index.html' });

// The page prints six decimals. Check that the displayed rounding cell intersects
// each deposited enclosure for the corresponding full-series quantity.
function checkReading(value, [lower, upper], label) {
  const rounding = 0.5e-6 + 1e-14;
  assert(Number.isFinite(value) && value + rounding >= +lower && value - rounding <= +upper,
    `${label}: displayed ${value} disagrees with [${lower}, ${upper}]`);
}

function magnitudeBounds({ real, imag }) {
  const minAbs = ([lower, upper]) => lower <= 0 && upper >= 0
    ? 0 : Math.min(Math.abs(lower), Math.abs(upper));
  const maxAbs = range => Math.max(...range.map(value => Math.abs(value)));
  return [Math.hypot(minAbs(real), minAbs(imag)), Math.hypot(maxAbs(real), maxAbs(imag))];
}

assert.deepEqual(presets.map(button => button.textContent.trim()), ['+ +', '+ −', '− +', '− −']);
for (const button of presets) {
  button.click();
  assert.equal(button.getAttribute('aria-pressed'), 'true');
  const sign = button.textContent.replaceAll(' ', '').replaceAll('−', '-');
  const read = id => document.getElementById(id).textContent;
  assert.equal(read('h-value'), sign[0] === '+' ? 'π/6' : '−π/6');
  assert.equal(read('k-value'), sign[1] === '+' ? 'π/6' : '−π/6');
  const complex = read('full').match(/^(-?\d+\.\d{6}) ([+−]) (\d+\.\d{6})i$/);
  assert(complex, `${sign}: invalid complex readout`);
  const [, real, imaginarySign, imaginaryMagnitude] = complex;
  const pair = products[sign][pairField];
  checkReading(+real, pair.real, `${sign} real component`);
  checkReading((imaginarySign === '−' ? -1 : 1) * +imaginaryMagnitude, pair.imag, `${sign} imaginary component`);
  const change = read('angular');
  assert.match(change, /^\d+\.\d{6}$/);
  if (sign[0] === sign[1]) {
    // At equal shifts h-k=0, so setting h+k=0 takes the map to the deposited origin.
    const origin = products.origin[pairField];
    const subtract = ([lo, hi], [baseLo, baseHi]) => [lo - baseHi, hi - baseLo];
    const contrast = { real: subtract(pair.real, origin.real), imag: subtract(pair.imag, origin.imag) };
    checkReading(+change, magnitudeBounds(contrast), `${sign} angular change magnitude`);
  } else {
    // Opposite shifts already have h+k=0, so they are their own baseline.
    assert.equal(change, '0.000000', `${sign} angular change on the opposite-shift diagonal`);
  }
  console.log(`${sign}  ${read('full')}  Angular change: ${change}`);
}

// Apply a readable dark graphite/neon shell to the existing *interactive* plots.
// The computed geometry, numeric payload, and control scripts are unmodified.
const graphTheme = String.raw`<style id="erh-graph-chrome">
:root {color-scheme:dark!important;--background:#080d16!important;--foreground:#ecf8ff!important;
--muted-foreground:#a8b7cf!important;--border:#3b526b!important;
--viz-series-1:#4df4ff!important;--viz-series-2:#ff6bca!important;--viz-series-3:#a7ff74!important;}
body{background:radial-gradient(circle at 83% 3%,#1b2646,#060912 65%)!important}
body main{max-width:1120px!important;margin:auto!important;padding:clamp(1rem,4vw,3rem)!important}
body nav[aria-label="Graph navigation"]{font:700 .75rem ui-monospace,monospace;letter-spacing:.06em;text-transform:uppercase;
border-bottom:1px solid #5a7791;margin-bottom:1.7rem;padding:1rem 0;color:#a8b7cf}
body nav a{color:#4df4ff;text-decoration:none}
body nav a:hover{text-decoration:underline}
#sixth-fold-view{padding:1.5rem;background:#0c1424;border:1px solid #52677f;clip-path:polygon(0 0,calc(100% - 18px) 0,100% 18px,100% 100%,14px 100%,0 calc(100% - 14px))}
#sixth-fold-view select{background:#111c2b;color:#ecf8ff;border:1px solid #617a93}
</style>`;
const mapTheme = String.raw`<style id="erh-map-chrome">
:root{color-scheme:dark}
body{background:radial-gradient(circle at 90% 4%,#1c2844,#070a12 65%)!important;color:#e9f4ff!important}
main{max-width:1260px}
h1,h2{color:#f3f9ff}
a{color:#4df4ff}
nav{color:#9aaecb}
nav a{color:#4df4ff}
aside{background:#0d1828!important;color:#e9f4ff!important;border-color:#4e6683!important}
button,input,select{accent-color:#4df4ff}
button{background:#131e2e!important;color:#ecf8ff!important;border-color:#5a7893!important}
button[aria-pressed="true"]{background:#244257!important;border-color:#4df4ff!important}
.plot{background:#111b2a!important;border-color:#506985!important}
figcaption,footer,.hint{color:#bac8dc!important}
</style>`;

const mapDirectory = join(site, 'two-input');
await mkdir(mapDirectory, { recursive: true });
await Promise.all([
  writeFile(join(mapDirectory, 'index.html'), interactivePage.replace('</head>', mapTheme+'</head>')),
  writeFile(join(mapDirectory, mapBasename + '.png'), png),
  writeFile(rootPage, (root.includes(rootNav) ? root : root.replace('<body><main>', '<body><main>\n' + rootNav + '\n')).replace('</head>', graphTheme+'</head>')),
]);
