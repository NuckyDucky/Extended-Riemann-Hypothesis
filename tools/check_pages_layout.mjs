import assert from 'node:assert/strict';
import { readFile, stat } from 'node:fs/promises';
import { join, resolve } from 'node:path';

const [destination] = process.argv.slice(2);
assert(destination, 'Usage: node tools/check_pages_layout.mjs SITE_DIRECTORY');
const site = resolve(destination);
// The article's navigation, source citations and accessible names must resolve
// without JavaScript. Ignore script/style bodies when inspecting HTML IDs.
function checkNamedTargets(html, label) {
  const markup = html.replace(/<(script|style)\b[^>]*>[\s\S]*?<\/\1>/gi, '');
  const ids = [...markup.matchAll(/\bid="([^"]+)"/g)].map(match => match[1]);
  const known = new Set(ids);
  assert.equal(known.size, ids.length, label + ' has duplicate IDs');
  for (const [, fragment] of markup.matchAll(/\bhref="#([^"]+)"/g)) {
    assert(known.has(decodeURIComponent(fragment)), label + ' has a broken fragment: #' + fragment);
  }
  for (const [, targets] of markup.matchAll(/\baria-(?:labelledby|describedby)="([^"]+)"/g)) {
    for (const target of targets.split(/\s+/)) {
      assert(known.has(target), label + ' has a missing accessible-name target: ' + target);
    }
  }
}
const files = [
  'index.html', 'style.css', 'home.mjs', 'proof/index.html',
  'widgets/triple-helix/index.html', 'widgets/triple-helix/geometry.mjs',
  'widgets/triple-helix/paint.mjs', 'widgets/triple-helix/preview.jpg',
  'lab/index.html', 'lab/lab.mjs', 'widgets/widget.css',
  'widgets/prime-cylinder/index.html', 'widgets/prime-cylinder/widget.mjs', 'widgets/prime-cylinder/model.mjs',
  'widgets/stirling-correction/index.html', 'widgets/stirling-correction/widget.mjs', 'widgets/stirling-correction/model.mjs',
  'widgets/quaternion-painting/index.html', 'widgets/quaternion-painting/widget.mjs', 'widgets/quaternion-painting/model.mjs',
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
checkNamedTargets(home, 'Homepage');
for (const link of [
  'href="./graphs/"', 'href="./two-input/"',
  'href="https://github.com/NuckyDucky/Extended-Riemann-Hypothesis"',
  'href="https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/main/README.md"',
  'href="./style.css', 'href="./lab/"',
  'href="./widgets/prime-cylinder/?v=', 'href="./widgets/stirling-correction/"',
  'src="./widgets/prime-cylinder/?embed=1&amp;v=',
]) assert(home.includes(link), 'The home page is missing ' + link);
for (const asset of ['./style.css', './home.mjs', './widgets/prime-cylinder/']) {
  const escaped = asset.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  assert(new RegExp('(?:href|src)="' + escaped + '\\?(?:embed=1&amp;)?v=[a-f0-9]{12}"').test(home),
    'The article asset must use a content version: ' + asset);
}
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
const lab = await readFile(join(site,'lab/index.html'),'utf8');
checkNamedTargets(await readFile(join(site,'widgets/triple-helix/index.html'),'utf8'), 'Triple helix');
for (const widget of ['triple-helix','dottie-spire','prime-cylinder','stirling-correction']) {
  assert(lab.includes('href="../widgets/'+widget+'/"'), 'Lab does not link to '+widget);
}
const stirling=await readFile(join(site,'widgets/stirling-correction/index.html'),'utf8');
assert(stirling.includes('src="./widget.mjs"'), 'Stirling needs its numerical module');
const cylinder=await readFile(join(site,'widgets/prime-cylinder/index.html'),'utf8');
for(const math of ['id="sph-solid"', 'function boxVolumesAt(model, x)',
  'erh:cylinder-reading', 'id="sph-positive"', 'id="sph-negative"', 'id="sph-smaller"',
  'id="sph-motion-toggle"', 'id="sph-cylinder-orbit"', 'id="sph-cylinder-lock"',
  'id="sph-quaternion-orbit"', 'id="sph-quaternion-lock"',
  'id="sph-cylinder-state"', 'id="sph-quaternion-state"', 'erh:cylinder-resize'])
  assert(cylinder.includes(math),'The source-derived 3D cylinder is missing '+math);
checkNamedTargets(cylinder, 'Prime cylinder');
assert(!cylinder.includes('id="sph-segment"'), 'The removed segment selector must not be published');
const cylinderSurface = cylinder.match(/<div\b[^>]*class="[^"]*\bsph-scene\b[^"]*"[^>]*>([\s\S]*?)<\/div>/)?.[1] || '';
const quaternionSurface = cylinder.match(/<div\b[^>]*id="sph-quaternion-scene"[^>]*>([\s\S]*?)<\/div>/)?.[1] || '';
assert(cylinderSurface.includes('id="sph-cylinder-lock"'), 'The cylinder lock must be inside its visual panel');
assert(quaternionSurface.includes('id="sph-quaternion-lock"'), 'The quaternion lock must be inside its visual panel');
for (const section of ['prime-cylinder', 'signed-area', 'quaternions', 'late-windows']) {
  assert(home.includes('id="' + section + '"'), 'The article is missing the definition section ' + section);
}
assert(home.includes('id="prime-cylinder-frame"'), 'The live cylinder must expose its parent reading bridge');
const quaternion=await readFile(join(site,'widgets/quaternion-painting/index.html'),'utf8');
assert(quaternion.includes('content="0; url=../prime-cylinder/"'),'The old flat paint widget must redirect to the 3D cylinder');
assert(/src="\.\/widgets\/prime-cylinder\/\?embed=1&amp;v=[a-f0-9]{12}"/.test(home),'The homepage must show the versioned actual cylinder');
assert(!lab.includes('data-category="geometry"'),'The lab should not list a separate flat quaternion widget');
console.log('PAGES_LAYOUT_ACCEPTED: article and source anchors resolve; full cylinder controls present; proof at root and research routes preserved.');
