import assert from 'node:assert/strict';
import { readFile, stat } from 'node:fs/promises';
import { join, resolve } from 'node:path';

const [destination] = process.argv.slice(2);
assert(destination, 'Usage: node tools/check_pages_layout.mjs SITE_DIRECTORY');
const site = resolve(destination);
const files = [
  'index.html', 'style.css', 'proof/index.html',
  'graphs/index.html', 'graphs/jets.json', 'graphs/turning.json', 'graphs/revisit.json',
  'two-input/index.html', 'two-input/two-input-dottie-map.png',
];
for (const file of files) {
  assert((await stat(join(site, file))).isFile(), 'Missing deployed site file: ' + file);
}
const [home, graph, map, alias] = await Promise.all([
  readFile(join(site, 'index.html'), 'utf8'),
  readFile(join(site, 'graphs/index.html'), 'utf8'),
  readFile(join(site, 'two-input/index.html'), 'utf8'),
  readFile(join(site, 'proof/index.html'), 'utf8'),
]);
for (const link of [
  'href="./graphs/"', 'href="./two-input/"',
  'href="https://github.com/NuckyDucky/Extended-Riemann-Hypothesis"',
  'href="https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/main/README.md"',
  'href="./style.css',
]) assert(home.includes(link), 'The home page is missing ' + link);
assert(home.includes('<h1 id="title">Extended Riemann'), 'The proof is not the homepage');
assert(home.includes('<link rel="canonical" href="https://nuckyducky.github.io/Extended-Riemann-Hypothesis/">'),
  'The homepage canonical URL is incorrect');
assert(graph.includes('href="../"') && graph.includes('href="../two-input/"'),
  'The graph navigation is broken');
assert(map.includes('href="../graphs/"') && map.includes('href="../"'),
  'The interactive map navigation is broken');
assert(alias.includes('content="0; url=../"'), 'The old proof URL must redirect home');
assert(!(await stat(join(site, 'quartic-progress')).then(() => true, () => false)),
  'The retired Christmas quartic widget must not be in the Pages artifact');
for (const page of [home, graph, map, alias]) {
  assert(!page.includes('quartic-progress/'), 'The retired widget still has a published link');
}
console.log('PAGES_LAYOUT_ACCEPTED: proof at root, graphs linked, old proof bookmark retained, Christmas widget removed.');
