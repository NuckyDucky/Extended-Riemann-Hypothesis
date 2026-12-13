const assert = require('node:assert/strict');
const { createHash } = require('node:crypto');
const { readFileSync } = require('node:fs');
const { resolve } = require('node:path');
const { runInNewContext } = require('node:vm');

const args = process.argv.slice(2);
assert(args.length === 0 || (args.length === 1 && args[0] === '--restricted'),
  'Usage: node check_green_planimeter.cjs [--restricted]');

const source = resolve(__dirname, '../../../../docs/figures/sextic-cylinder-2026-12-02.html');
const sourceBytes = readFileSync(source);
const html = sourceBytes.toString('utf8');
const widget = html.indexOf("const root = document.getElementById('sextic-prime-horn');");
const first = html.indexOf("  const names = ['A', 'B', 'C'];", widget);
const last = html.indexOf('  const motion = matchMedia', first);
assert(widget >= 0 && first > widget && last > first, 'Cylinder model source markers changed');

// Execute the embedded arithmetic and geometry model before its first browser API call.
const { primes, multiply, buildModel, stateAt, phaseReadings, scoreAt, boxVolumesAt, greenBlocksAt } =
  runInNewContext(`${html.slice(first, last)}
    ({ primes, multiply, buildModel, stateAt, phaseReadings, scoreAt, boxVolumesAt, greenBlocksAt })`,
  {}, { filename: source, timeout: 5000 });

function close(label, actual, expected, tolerance = 1e-12) {
  assert(Number.isFinite(actual) && Math.abs(actual - expected) <= tolerance,
    `${label}: got ${actual}, expected ${expected} (tolerance ${tolerance})`);
}

function across(model, x, mode = 'weighted') {
  return phaseReadings(stateAt(model, x, mode).points).across;
}

function edge([x, y], [nextX, nextY]) {
  return (x * nextY - y * nextX) / 2;
}

function closedPhaseArea(model, { from, to }, mode) {
  const samples = 8192;
  const start = across(model, from, mode);
  let previous = start;
  let area = 0;
  for (let k = 1; k <= samples; ++k) {
    const next = across(model, from + (to - from) * k / samples, mode);
    area += edge(previous, next);
    previous = next;
  }
  return area + edge(previous, start);
}

// Project all three centered quaternion-rotated corners onto the same plane
// perpendicular to the rail. Close every wheel with its own straight chord.
function pairedWheelReadings(model, step) {
  const project = x => Array.from(stateAt(model, x, 'weighted').points, ([,y,z]) => [y,z]);
  const first = project(step.from);
  let previous = first;
  function wheelEdge(from, to) {
    const [a,b,c] = from, [nextA,nextB,nextC] = to;
    return [edge(a,nextA), edge(b,nextB), edge(c,nextC), edge(a,nextB) + edge(b,nextA)];
  }
  const arc = [0,0,0,0], samples = 8192;
  for (let k = 1; k <= samples; ++k) {
    const next = project(step.from + (step.to-step.from)*k/samples);
    wheelEdge(previous,next).forEach((term,i) => { arc[i] += term; });
    previous = next;
  }
  const chord = wheelEdge(previous,first);
  const wheels = ['A','B','C','mixed'].map((label,i) =>
    [label,{arc:arc[i],chord:chord[i],closed:arc[i]+chord[i]}]);
  const readings = Object.fromEntries(wheels);
  for (const part of ['arc','chord','closed']) {
    close('centered two-wheel reconstruction '+part, readings.C[part],
      readings.A[part]+readings.B[part]+readings.mixed[part], 1e-11);
  }
  for (const wheel of ['A','B','C']) {
    close('absolute corner arc '+wheel, Math.abs(readings[wheel].arc), Math.PI/3, 3e-8);
    close('absolute corner chord '+wheel, Math.abs(readings[wheel].chord), Math.sqrt(3)/4);
  }
  return readings;
}

function phaseWedgeRate(model, x, mode) {
  const eps = 1e-5;
  const [loX, loY] = across(model, x - eps, mode);
  const [hiX, hiY] = across(model, x + eps, mode);
  return edge(across(model, x, mode), [(hiX - loX) / (2 * eps), (hiY - loY) / (2 * eps)]);
}

// Read only synchronized corner positions. The arc and the straight return
// chord both enter every channel. Each step is one unblended source move.
function readWheelMotion(pointsAt, from, to) {
  const start = pointsAt(from);
  let previous = start, mixed = 0;
  const hingeAreas = [0,0,0];
  function addEdge(next) {
    const yz = p => [p[1],p[2]], xz = p => [p[0],p[2]];
    mixed += edge(yz(previous[0]),yz(next[1])) + edge(yz(previous[1]),yz(next[0]));
    for (let i=0; i<3; ++i) hingeAreas[i] += edge(xz(previous[i]),xz(next[i]));
    previous = next;
  }
  for (let k=1; k<=256; ++k) addEdge(pointsAt(from+(to-from)*k/256));
  addEdge(start);
  const hinge = hingeAreas.reduce((s,v) => s+Math.abs(v),0);
  const turnArea = Math.PI/3-Math.sqrt(3)/4;
  if (Math.abs(mixed)>turnArea/2) {
    close('turn transverse mixed amplitude', Math.abs(mixed), turnArea, 0.001);
    close('turn hinge signal', hinge, 0, 1e-9);
    return mixed>0 ? 'clockwise' : 'counterclockwise';
  }
  close('zero transverse mixed signal', mixed, 0, 1e-9);
  if (hinge>1) {
    close('two moving corners on the swap hinge', hinge, 3*Math.PI/4, 0.001);
    return 'swap';
  }
  close('stationary hinge signal',hinge,0,1e-9);
  return 'fixed';
}

function auditMotionMarks() {
  const model = buildModel(59,853);
  const tally = {clockwise:0,counterclockwise:0,swap:0,fixed:0};
  for (const step of model.steps) {
    // The reader sees no cubic label, prime weight, score or angular speed.
    const read = mode => readWheelMotion(x=>stateAt(model,x,mode).points,step.from,step.to);
    const mark = read('gap');
    assert.equal(read('weighted'), mark);
    const expected = step.move.kind === 'turn'
      ? (step.move.angle>0 ? 'counterclockwise' : 'clockwise') : step.move.kind;
    assert.equal(mark,expected,'source rotor at '+step.p);
    tally[mark]++;
  }
  return tally;
}

function sumEdges(edges, project = point => point) {
  return edges.reduce((sum, [from, to]) => sum + edge(project(from), project(to)), 0);
}

function commutatorProjection(root, [x, y]) {
  const point = [0, 0, x, y];
  const left = multiply(root, point);
  const right = multiply(point, root);
  return [left[2] - right[2], left[3] - right[3]];
}

function arithmeticTrace(candidates, cutoffs, scale, labels) {
  // Both label maps below are self-inverse. Conjugate the original permutation
  // and read A→B as +1, A→C as −1 for three-cycles only.
  const weights = candidates.map(({ p, move, weight }) => {
    const imageOfA = labels[move.perm[labels[0]]];
    const direction = move.kind === 'turn' ? (imageOfA === 1 ? 1 : -1) : 0;
    return { p, s: scale * weight, d: scale * direction * Math.log(p) };
  });
  function state(x, selected) {
    const S = selected.reduce((sum, { s }) => sum + s, 0);
    const D = selected.reduce((sum, { d }) => sum + d, 0);
    return { S, D, xy: [S / Math.sqrt(x), Math.sqrt(3) * D / Math.sqrt(x)] };
  }
  return cutoffs.map(x => {
    const entries = weights.filter(({ p }) => p === x);
    const exits = weights.filter(({ p }) => 2 * p === x);
    const left = state(x, weights.filter(({ p }) => p < x && x <= 2 * p));
    const right = state(x, weights.filter(({ p }) => p <= x && x < 2 * p));
    const delta = [entries, exits].map(group => state(x, group));
    close(`${x} scalar entry minus exit`, right.S - left.S, delta[0].S - delta[1].S);
    close(`${x} direction entry minus exit`, right.D - left.D, delta[0].D - delta[1].D);
    return { x, enters: entries.map(({ p }) => p), exits: exits.map(({ p }) => p), left, right,
      jumpArea: edge(left.xy, right.xy), jumpIncluded: x < cutoffs.at(-1) };
  });
}

function arithmeticPolygon(model, { scale, accept, total, direction829, at829, score853, pastRight }) {
  // The exact right endpoint excludes its incoming prime. Include it in the
  // source pool to calculate and separately report the excluded right limit.
  const candidates = Array.from(primes).filter(({ p }) => model.a <= 2 * p && p <= model.b && accept(p));
  const interior = [...new Set(candidates.flatMap(({ p }) => [p, 2 * p]))]
    .filter(x => model.a < x && x < model.b).sort((a, b) => a - b);
  const cutoffs = [model.a, ...interior, model.b];
  const events = arithmeticTrace(candidates, cutoffs, scale, [0, 1, 2]);
  const reversed = arithmeticTrace(candidates, cutoffs, scale, [0, 2, 1]);

  function polygonEdges(trace) {
    const jumps = trace.filter(event => event.jumpIncluded).map(({ left, right }) => [left.xy, right.xy]);
    const radials = trace.slice(1).map(({ left }, i) => [trace[i].right.xy, left.xy]);
    radials.forEach(([from, to]) => close('radial Green area', edge(from, to), 0));
    const closing = [trace.at(-1).left.xy, trace[0].left.xy];
    return { jumps, radials, closing, all: [...jumps, ...radials, closing] };
  }

  const { jumps, radials, closing, all } = polygonEdges(events);
  const area = sumEdges(all);
  close('closed arithmetic Green area', area, total);
  const event829 = events.find(({ x }) => x === 829);
  close('829 directed sum before entry', event829.left.D, direction829);
  close('829 direction unchanged', event829.right.D, event829.left.D);
  close('829 jump area', event829.jumpArea, at829);
  close('829 straight edge formula', event829.jumpArea,
    -Math.sqrt(3) * event829.left.D * (event829.right.S - event829.left.S) / (2 * 829));
  const right = events.at(-1);
  assert.deepEqual(right.enters, [853]);
  assert.equal(right.jumpIncluded, false);
  close('853 exact score', right.left.S, score853);
  close('853 post-entry score change', right.right.S - right.left.S, -2 * scale * Math.log(853));
  const includingRightJump = sumEdges([...jumps, ...radials,
    [right.left.xy, right.right.xy], [right.right.xy, events[0].left.xy]]);
  close('853 right-limit variant', includingRightJump, pastRight);

  const cubeArea = sumEdges(all, point => commutatorProjection([Math.sqrt(3) / 2, -1 / 2, 0, 0], point));
  const squareArea = sumEdges(all,
    point => commutatorProjection([Math.SQRT1_2, -Math.SQRT1_2, 0, 0], point));
  const reflectedArea = sumEdges(all, ([x, y]) => [x, -y]);
  close('cube commutator preserves area', cubeArea, area);
  close('square commutator doubles area', squareArea, 2 * area);
  close('reflection negates area', reflectedArea, -area);

  for (const [i, event] of events.entries()) {
    for (const side of ['left', 'right']) {
      close(`${event.x} ${side} relabeled scalar`, reversed[i][side].S, event[side].S);
      close(`${event.x} ${side} relabeled direction`, reversed[i][side].D, -event[side].D);
    }
    close(`${event.x} relabeled jump`, reversed[i].jumpArea, -event.jumpArea);
  }
  const relabeledArea = sumEdges(polygonEdges(reversed).all);
  close('reversing labels negates area', relabeledArea, -area);

  function railMass(trace) {
    const scoreCells = trace.slice(1).map(({ x: to }, i) =>
      ({ from: trace[i].x, to, score: trace[i].right.S }));
    return boxVolumesAt({ scoreCells }, model.b);
  }
  const masses = railMass(events);
  const relabeledMasses = railMass(reversed);
  close('reversing labels preserves rail gain', relabeledMasses.above, masses.above);
  close('reversing labels preserves rail loss', relabeledMasses.below, masses.below);
  return { events, area, jumpArea: sumEdges(jumps), radialArea: sumEdges(radials), closingArea: edge(...closing),
    includingRightJump, cubeArea, squareArea, reflectedArea, relabeledArea, masses, relabeledMasses };
}

// Fixtures for the two unit-circle arcs drawn by the published model.
const turns = [
  { segment: [59, 101], prime: 73, samples: [[72.5, 3.6713246576442424], [73.5, 7.961784098792633]] },
  { segment: [101, 167], prime: 163, samples: [[162.5, 10.44089714592284], [163.5, 15.534647346729603]] },
].map(({ segment, prime, samples }) => {
  const model = buildModel(...segment);
  const step = model.steps.find(({ p }) => p === prime);
  assert.equal(step.move.kind, 'turn');
  const weightedArea = closedPhaseArea(model, step, 'weighted');
  const gapArea = closedPhaseArea(model, step, 'gap');
  close(`${prime} weighted closed area`, weightedArea, Math.PI / 3 - Math.sqrt(3) / 4, 3e-8);
  close(`${prime} gap closed area`, gapArea, weightedArea, 5e-9);

  const mass = step.weighted.reduce((sum, { left, right }) =>
    sum + (right - left) * (model.bias + scoreAt(model.shell, (left + right) / 2)), 0);
  const expectedGapRate = Math.abs(step.move.angle) / (2 * (step.to - step.from));
  const scores = samples.map(([x, expected]) => {
    close(`${prime} published score at ${x}`, scoreAt(model.shell, x), expected);
    close(`${prime} phase radius at ${x}`, Math.hypot(...across(model, x)), 1);
    const weightedRate = Math.abs(phaseWedgeRate(model, x, 'weighted'));
    const gapRate = Math.abs(phaseWedgeRate(model, x, 'gap'));
    close(`${prime} gap wedge rate at ${x}`, gapRate, expectedGapRate, 2e-9);
    assert(Math.abs(weightedRate - gapRate) > 1e-3, `${prime} phase clocks coincide at ${x}`);
    const recovered = 2 * mass * weightedRate / Math.abs(step.move.angle) - model.bias;
    close(`${prime} recovered score at ${x}`, recovered, expected, 2e-8);
    return { x, expected, recovered };
  });
  return { prime, weightedArea, gapArea, scores, pairedWheels: pairedWheelReadings(model, step) };
});

const model = buildModel(821, 853);
const fixedStep = model.steps.find(({ p }) => p === 829);
assert.equal(fixedStep.move.kind, 'fixed');
for (const mode of ['weighted', 'gap']) {
  close(`829 ${mode} closed area`, closedPhaseArea(model, fixedStep, mode), 0);
  for (const x of [828.5, 829, 829.5]) {
    close(`829 ${mode} C at ${x}`, across(model, x, mode)[0], 0.2588190451025198);
  }
}
for (const x of [828.5, 829.5]) close(`829 phase wedge rate at ${x}`, phaseWedgeRate(model, x), 0);
const before = scoreAt(model.shell, 828.5);
const after = scoreAt(model.shell, 829.5);
close('829 score before', before, 11.60176296202959);
close('829 score after', after, -1.838677348241001);
close('829 score jump', after - before, -2 * Math.log(829));
const { above, below } = boxVolumesAt(model, 853);
const { inside, join } = greenBlocksAt(model, 853, above, below);
close('821–853 gain', above, 0.0033471852541910527);
close('821–853 loss magnitude', below, 0.001809581060511901);
close('821–853 within-block cancellation', inside, 0);
close('821–853 join cancellation', join, below);

const receipt = {
  sourceSha256: createHash('sha256').update(sourceBytes).digest('hex'),
  turns,
  motionMarks59to853: auditMotionMarks(),
  fixed829: { before, after, jump: after - before, above, below, inside, join },
};

// These fixtures use the HTML's original choice of cycle labels. Arithmetic
// vertices are (S, sqrt(3) D) / sqrt(x), distinct from the horn's rotating corners.
const arithmetic = arithmeticPolygon(model, {
  scale: 1, accept: () => true, total: -0.0035773163180383705,
  direction829: -13.738781794275887, at829: -0.19290248554238812,
  score853: -1.838677348241001, pastRight: -0.09371077210546386,
});
assert.deepEqual(arithmetic.events.map(event => event.x), [821, 823, 827, 829, 838, 839, 842, 853]);
assert.deepEqual(arithmetic.events.flatMap(event => event.exits), [419, 421]);
close('arithmetic trace rail gain', arithmetic.masses.above, above);
close('arithmetic trace rail loss', arithmetic.masses.below, below);
receipt.arithmetic821to853 = arithmetic;

if (args[0] === '--restricted') {
  // The minimal compositum's score is eight times the original weight on p ≡ 1 mod 12.
  const shell = model.shell.filter(({ p }) => p % 12 === 1)
    .map(prime => ({ ...prime, weight: 8 * prime.weight }));
  assert.deepEqual(Array.from(shell, ({ p }) => p), [541, 577, 601, 673, 829]);
  const events = [...new Set(shell.flatMap(({ p }) => [p, 2 * p]))]
    .filter(x => model.a < x && x < model.b).sort((a, b) => a - b);
  assert.deepEqual(events, [829]);
  const cuts = [model.a, ...events, model.b];
  const scoreCells = cuts.slice(1).map((to, n) => {
    const from = cuts[n];
    return { from, to, score: scoreAt(shell, (from + to) / 2) };
  });
  close('restricted score before 829', scoreCells[0].score, 204.49281447627615);
  close('restricted score after 829', scoreCells[1].score, 96.96929199411143);
  close('restricted 829 score jump', scoreCells[1].score - scoreCells[0].score, -16 * Math.log(829));
  const restricted = boxVolumesAt({ scoreCells }, 853);
  close('restricted 821–853 gain', restricted.above, 0.16447363600030457);
  close('restricted 821–853 loss magnitude', restricted.below, 0);
  const restrictedArithmetic = arithmeticPolygon(model, {
    scale: 8, accept: p => p % 12 === 1, total: 0.10564829820686583,
    direction829: 100.30488920196049, at829: 11.266828590100237,
    score853: 96.96929199411143, pastRight: -0.1066043686919933,
  });
  assert.deepEqual(restrictedArithmetic.events.map(event => event.x), [821, 829, 842, 853]);
  assert.deepEqual(restrictedArithmetic.events.flatMap(event => event.exits), [421]);
  close('restricted arithmetic trace rail gain', restrictedArithmetic.masses.above, restricted.above);
  close('restricted arithmetic trace rail loss', restrictedArithmetic.masses.below, restricted.below);
  receipt.restricted821to853 = { scoreCells, ...restricted, arithmetic: restrictedArithmetic };
}

console.log(JSON.stringify(receipt, null, 2));
