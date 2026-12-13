// Build with c++ -std=c++17 -O2 scan_late_cylinder.cpp -o /tmp/scan_late_cylinder.
// Run with node check_descending_cylinder.cjs <scanner executable>.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const {spawnSync} = require('node:child_process');

const identity = [0, 1, 2];
const hinge = [0, 2, 1];
const actions = {'+': [1, 2, 0], '-': [2, 0, 1], swap: hinge, fixed: identity,
  still: identity, ramified: identity};
const compose = (p, q) => q.map(i => p[i]);
const inverse = p => identity.map(i => p.indexOf(i));
const tag = p => p.join('');
const parseSlots = text => {
  assert.match(text, /^(012|021|102|120|201|210)$/);
  return Array.from(text, Number);
};
const read = name => JSON.parse(fs.readFileSync(path.join(__dirname, name), 'utf8'));
const anchor = 254803968;

function scan(executable, limit, cuts) {
  const result = spawnSync(executable, ['--descending-seeds', limit, ...new Set(cuts)].map(String),
    {encoding: 'utf8'});
  assert.ifError(result.error);
  assert.equal(result.status, 0, result.stderr);
  const lines = result.stdout.trim().split(/\r?\n/).map(line => line.split('\t'));
  const [label, max, primeCount, asc, desc] = lines.pop();
  assert.equal(label, 'end');
  assert.equal(Number(max), limit);
  const seeds = new Map(lines.map(([kind, cutoff, slots]) => {
    assert.equal(kind, 'seed');
    return [Number(cutoff), parseSlots(slots)];
  }));
  assert.equal(seeds.size, new Set(cuts).size);
  return {seeds, primeCount: Number(primeCount), ascending: parseSlots(asc), descending: parseSlots(desc)};
}

function markCutoffs(marks) {
  return marks.flatMap(({prime}) => [prime - 1, prime]);
}

function checkExcerpt({focus, marks, firstSlots}, traversal) {
  const {seeds, ascending} = traversal;
  let prefix = firstSlots;
  const suffix = () => compose(hinge, compose(prefix, compose(inverse(ascending), hinge)));
  const first = marks[0].prime;
  const last = marks.at(-1).prime;
  for (const {prime, action} of marks) {
    const before = seeds.get(prime - 1);
    const after = seeds.get(prime);
    const move = actions[action];
    assert.ok(move, `Unrecognized move at ${prime}`);
    assert.deepEqual(before, suffix(), `Prefix-derived seed below ${prime}`);
    assert.deepEqual(before, compose(move, after), `Explicit reverse move at ${prime}`);
    prefix = compose(move, prefix);
    assert.deepEqual(after, suffix(), `Prefix-derived seed above ${prime}`);
  }
  return {focus, first, last, ascendingBeforeFirst: tag(firstSlots), ascendingAfterLast: tag(prefix),
    descendingRightOfLast: tag(seeds.get(last)), descendingLeftOfFirst: tag(seeds.get(first - 1))};
}

function originalMarks() {
  const source = fs.readFileSync(path.resolve(__dirname, '../../../../docs/figures/smooth-cylinder-replay.html'), 'utf8');
  const begin = source.indexOf('  const clamp');
  const end = source.indexOf('  const endX =', begin);
  assert.ok(begin >= 0 && end > begin, 'Missing original cylinder model');
  const model = vm.runInNewContext(source.slice(begin, end) + '\n({primeNames, moves, routes});', {
    preset: null, primeSelect: {add() {}}, Option: class {},
  });
  const marks = Array.from(model.primeNames, prime => {
    const move = model.moves[prime];
    const action = move.angle === Math.PI ? 'swap' : move.angle > 0 ? '+' : move.angle < 0 ? '-' : 'still';
    return {prime, action};
  });
  return {marks, model};
}

assert.equal(process.argv.length, 3, 'Supply the path to the built scanner');
const executable = path.resolve(process.argv[2]);
const local = read('smooth-turn-examples.json').map(example => ({
  focus: example.focus, marks: example.marks.map(([prime, action]) => ({prime, action})),
  firstSlots: example.slots,
}));
const farther = read('late-cylinder-excerpts.json').excerpts.map(example => ({
  focus: example.target.cutoff, marks: example.marks, firstSlots: example.initialSlots,
}));
const excerpts = [...local, ...farther];
assert.equal(excerpts.length, 5);

const original = originalMarks();
const originalCuts = [0, 120, ...markCutoffs(original.marks)];
const global = scan(executable, anchor, [...originalCuts, ...excerpts.flatMap(example => markCutoffs(example.marks))]);
assert.equal(global.primeCount, 13927652);
assert.equal(tag(global.ascending), '210');
assert.deepEqual(global.seeds.get(0), global.descending);
assert.deepEqual(global.descending, compose(hinge, compose(inverse(global.ascending), hinge)));
const checked = excerpts.map(example => checkExcerpt(example, global));

const small = scan(executable, 120, originalCuts);
assert.equal(small.primeCount, 30);
const smallExcerpt = {focus: 120, marks: original.marks, firstSlots: identity};
checkExcerpt(smallExcerpt, small);
checkExcerpt(smallExcerpt, global);
assert.deepEqual(Array.from(original.model.routes.up.permutation), small.ascending);
assert.deepEqual(Array.from(original.model.routes.down.permutation), small.descending);
assert.deepEqual(small.seeds.get(120), identity);
assert.deepEqual(small.descending, identity);

console.log(JSON.stringify({
  anchor, classifiedPrimes: global.primeCount,
  ascendingAtAnchor: tag(global.ascending), descendingThrough2: tag(global.descending),
  excerpts: checked,
  original: {markers: small.primeCount, descendingAt120FromLocalAnchor: tag(small.seeds.get(120)),
    descendingAt120FromGlobalAnchor: tag(global.seeds.get(120)),
    descendingThrough2FromLocalAnchor: tag(small.descending)},
}, null, 2));
