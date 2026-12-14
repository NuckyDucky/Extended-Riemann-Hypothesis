import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { copyFile, cp, mkdir, readFile, rename, writeFile } from 'node:fs/promises';
import { resolve, join, dirname } from 'node:path';

const [destination, source] = process.argv.slice(2);
assert(destination && source, 'Usage: node tools/stage_proof_homepage.mjs SITE_DIRECTORY PROOF_SOURCE_DIRECTORY');
const site = resolve(destination);
const proofSource = resolve(source);

const [proof, graph, map] = await Promise.all([
  readFile(join(proofSource, 'index.html'), 'utf8'),
  readFile(join(site, 'index.html'), 'utf8'),
  readFile(join(site, 'two-input', 'index.html'), 'utf8'),
]);

assert(proof.includes('<h1 id="title">Extended Riemann'), 'The proof landing page is missing');
assert(proof.includes('href="./graphs/"'), 'The proof landing page must link to its graph');
assert(proof.includes('href="./two-input/"'), 'The proof landing page must link to its two-input map');
assert(proof.includes('href="https://nuckyducky.github.io/Extended-Riemann-Hypothesis/"'),
  'The proof landing page must have the root canonical URL');
assert(!proof.includes('quartic-progress'), 'The retired quartic widget is still linked');
assert(proof.includes('href="./lab/"'), 'The homepage must link to the interactive lab');
assert(proof.includes('src="./widgets/prime-cylinder/?embed=1"'), 'The homepage must embed the original 3D cylinder');
for (const name of ['prime-cylinder', 'stirling-correction']) {
  assert(proof.includes('href="./widgets/' + name + '/"'), 'The homepage omits widget ' + name);
}
assert(graph.includes('<title>Three passes at T = 37.25'),
  'The expected generated sixth-zero graph was not built');
assert(graph.includes('href="../"') && graph.includes('href="../two-input/"'),
  'The sixth-zero graph has links for the wrong publication directory');
assert(!graph.includes('quartic-progress'), 'The retired widget is still in the graph navigation');
assert(map.includes('href="../graphs/"') && map.includes('href="../"'),
  'The two-input map must link to the graph and the proof homepage');

const graphDirectory = join(site, 'graphs');
await mkdir(graphDirectory, { recursive: false });
for (const name of ['index.html', 'jets.json', 'turning.json', 'revisit.json']) {
  await rename(join(site, name), join(graphDirectory, name));
}
// Pages caches child resources independently of HTML. Give each article release
// a content-derived asset URL so existing visitors receive matching controls,
// parent messages and styles after a deployment.
const articleAssets = await Promise.all([
  readFile(join(proofSource, 'style.css')),
  readFile(join(proofSource, 'home.mjs')),
  readFile(join(dirname(proofSource), 'widgets/prime-cylinder/index.html')),
]);
const articleHash = createHash('sha256');
for (const asset of articleAssets) articleHash.update(asset).update('\0');
const articleVersion = articleHash.digest('hex').slice(0, 12);
const publishedProof = proof
  .replace('href="./style.css"', `href="./style.css?v=${articleVersion}"`)
  .replace('src="./home.mjs"', `src="./home.mjs?v=${articleVersion}"`)
  .replace('src="./widgets/prime-cylinder/?embed=1"',
    `src="./widgets/prime-cylinder/?embed=1&amp;v=${articleVersion}"`)
  .replace('href="./widgets/prime-cylinder/"',
    `href="./widgets/prime-cylinder/?v=${articleVersion}"`);
await writeFile(join(site, 'index.html'), publishedProof);
await copyFile(join(proofSource, 'style.css'), join(site, 'style.css'));
await copyFile(join(proofSource, 'home.mjs'), join(site, 'home.mjs'));
// Native GitHub Pages: no runtime server, bundler, or rewriting; preserve relative URLs.
const sourceSite = dirname(proofSource);
await cp(join(sourceSite, 'lab'), join(site, 'lab'), { recursive: true, errorOnExist: true });
await cp(join(sourceSite, 'widgets'), join(site, 'widgets'), { recursive: true, errorOnExist: true });

// Preserve all existing /proof/ bookmarks without retaining a second independent homepage.
const alias = String.raw`<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta http-equiv="refresh" content="0; url=../">
  <link rel="canonical" href="https://nuckyducky.github.io/Extended-Riemann-Hypothesis/">
  <title>Proof and sources · Extended Riemann Hypothesis</title>
</head>
<body><main><p>The proof homepage has moved. <a href="../">Open the proof and sources</a>.</p></main></body>
</html>
`;
await mkdir(join(site, 'proof'), { recursive: false });
await writeFile(join(site, 'proof', 'index.html'), alias);
console.log('Staged proof at /; graphs at /graphs/; /proof/ redirects; quartic widget not staged.');
