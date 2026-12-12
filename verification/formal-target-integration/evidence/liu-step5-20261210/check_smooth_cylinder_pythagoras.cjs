// Usage: node check_smooth_cylinder_pythagoras.cjs [late-cylinder-excerpts.json]
// Compare the replay's two quaternion paths without using the camera or screen pixels.
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');

const sourcePath = path.resolve(__dirname, '../../../../docs/figures/smooth-cylinder-replay.html');
const source = fs.readFileSync(sourcePath, 'utf8');
const begin = source.indexOf('  const clamp');
const end = source.indexOf('  const endX =', begin);
assert.ok(begin >= 0 && end > begin, 'Missing smooth-cylinder model');
const model = source.slice(begin, end);

function loadModel(preset) {
  return vm.runInNewContext(`${model}\n({routes, poseAt, pointsAt, primePoint, railAxis,
    radius, start, rotate, rotor, windowVolume});`, {
    preset,
    primeSelect: {add() {}},
    Option: class {},
  });
}

const axis = [1, 0, 0];
const unit = v => v.map(value => value / Math.hypot(...v));
const dot = (a, b) => a.reduce((sum, value, index) => sum + value * b[index], 0);
const sub = (a, b) => a.map((value, index) => value - b[index]);
const add = (a, b) => a.map((value, index) => value + b[index]);
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const disk = h => Math.PI * (1 - h * h);
const close = (a, b, tolerance, label) => assert.ok(Math.abs(a - b) <= tolerance, `${label}: ${a} vs ${b}`);
const round = value => +value.toFixed(9);
const letters = ['A', 'B', 'C'];

function isPrime(n) {
  if (n < 2) return false;
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return false;
  return true;
}

function nearbyPrime(n, direction) {
  do { n += direction; } while (!isPrime(n));
  return n;
}

function localCases() {
  return JSON.parse(fs.readFileSync(path.join(__dirname, 'smooth-turn-examples.json'), 'utf8')).map(example => {
    const first = example.marks[0][0];
    const last = example.marks.at(-1)[0];
    return {
      id: `smooth-turn-${example.focus}`,
      focus: example.focus,
      lo: example.marks[1][0],
      hi: example.marks.at(-2)[0],
      marks: example.marks,
      slots: example.slots,
      outerLeft: (first + nearbyPrime(first, -1)) / 2,
      outerRight: (last + nearbyPrime(last, 1)) / 2,
    };
  });
}

function fartherCases(file) {
  return JSON.parse(fs.readFileSync(file, 'utf8')).excerpts.map(excerpt => ({
    id: excerpt.id,
    focus: excerpt.target.cutoff,
    lo: excerpt.cutoffStart,
    hi: excerpt.cutoffEnd,
    marks: excerpt.marks.map(mark => [mark.prime, mark.action]),
    slots: excerpt.initialSlots,
    outerLeft: excerpt.railBoundaryBeforeFirst,
    outerRight: excerpt.railBoundaryAfterLast,
  }));
}

function prepareModel(preset, unpermuted) {
  const m = loadModel(preset);
  const route = m.routes.up;
  const timeAt = x => (x - route.first) / (route.last - route.first);
  const modes = [route.steps, route.windows];
  if (preset) {
    assert.deepEqual(Array.from(route.steps, step => step.prime), preset.marks.map(([p]) => p));
    assert.deepEqual([...preset.slots].sort(), [0, 1, 2]);
    for (const [index, slot] of preset.slots.entries()) {
      assert.deepEqual(Array.from(m.start[index]), Array.from(unpermuted[slot]), 'initial corner label');
    }
    assert.ok(preset.lo <= preset.focus && preset.focus <= preset.hi);
    const width = route.last - route.first;
    close(route.primeAt(route.steps[0].from), preset.outerLeft, 1e-7, 'leading guard');
    close(route.primeAt(route.steps.at(-1).to), preset.outerRight, 1e-7, 'trailing guard');
    for (const [index, step] of route.steps.entries()) {
      assert.ok(width * (step.to - step.from) > 0);
      const kind = preset.marks[index][1];
      const angle = {'+': 2 * Math.PI / 3, '-': -2 * Math.PI / 3, swap: Math.PI}[kind] ?? 0;
      close(step.move.angle, angle, 1e-14, `${kind} at ${step.prime}`);
    }
  }
  return {m, route, timeAt, modes};
}

function bisectorFrame([a, b, c], [dA, dB, dC]) {
  const x = add(a, b);
  const y = sub(a, b).map(value => value / Math.sqrt(3));
  close(Math.hypot(...add(x, c)), 0, 1e-12, 'centered bisector X + C');
  close(dot(x, x), 1, 1e-12, 'unit bisector X');
  close(dot(y, y), 1, 1e-12, 'unit bisector Y');
  close(dot(x, y), 0, 1e-12, 'orthogonal bisectors');
  const p = dot(axis, x);
  const q = dot(axis, y);
  const projectionSquare = p * p + q * q;
  assert.ok(projectionSquare <= 1 + 1e-12, 'rail projection onto the face plane');
  close(dC, disk(p), 1e-12, 'C disk in the bisector frame');
  const difference = dA - dB;
  close(difference, -Math.PI * Math.sqrt(3) * p * q, 1e-12, 'signed A minus B disk');
  const capSquare = 3 * dC * (Math.PI - dC);
  assert.ok(difference ** 2 <= capSquare + 1e-12, 'squared A/B gap at fixed C disk');
  return {p, q, projectionSquare, dA, dB, dC, difference, cap: Math.sqrt(Math.max(0, capSquare))};
}

function readings(context, x, checkWorld) {
  const {m, route, timeAt, modes} = context;
  const time = timeAt(x);
  const corners = modes.map(windows => {
    const pose = m.poseAt(windows, time);
    return Array.from(m.start, vertex => m.rotate(pose, vertex).map(value => value / m.radius));
  });
  const heights = corners.map(mode => mode.map(corner => dot(corner, axis)));
  const areas = heights.map(mode => mode.map(disk));
  const bisectors = corners.map((mode, index) => bisectorFrame(mode, areas[index]));
  const gaps = letters.map((_, index) => areas[0][index] - areas[1][index]);
  const bounds = letters.map((_, index) => Math.PI * Math.hypot(...cross(corners[0][index], corners[1][index])));

  for (const index of letters.keys()) {
    const s = corners[0][index];
    const b = corners[1][index];
    const hS = heights[0][index];
    const hB = heights[1][index];
    close(dot(s, s), 1, 1e-12, 'sequential corner length');
    close(dot(b, b), 1, 1e-12, 'blended corner length');
    // The sum and difference of unit vectors are orthogonal. For their unit directions
    // u and v, 2 |(axis·u)(axis·v)| <= (axis·u)^2 + (axis·v)^2 <= 1.
    close(dot(sub(b, s), add(b, s)), 0, 1e-12, 'orthogonal difference and sum');
    close(gaps[index], Math.PI * (hB - hS) * (hB + hS), 1e-12, 'signed cross term');
    close(bounds[index], Math.PI / 2 * Math.hypot(...sub(b, s)) * Math.hypot(...add(b, s)), 1e-12, 'cross norm identity');
    assert.ok(Math.abs(gaps[index]) <= bounds[index] + 1e-12, `disk bound at ${x}, ${letters[index]}`);
  }

  const normals = corners.map(mode => unit(cross(sub(mode[1], mode[0]), sub(mode[2], mode[0]))));
  for (const [index, normal] of normals.entries()) {
    const total = areas[index].reduce((sum, value) => sum + value, 0);
    close(total, 1.5 * Math.PI * (1 + dot(normal, axis) ** 2), 1e-12, 'equilateral tight frame');
  }
  const totalGap = gaps.reduce((sum, value) => sum + value, 0);
  // The three equilateral corners give 3/2 times the face-plane projector.
  // Applying the same bound to the two unit face normals controls their total gap.
  const normalBound = 1.5 * Math.PI * Math.hypot(...cross(normals[0], normals[1]));
  assert.ok(Math.abs(totalGap) <= normalBound + 1e-12, `normal bound at ${x}`);

  if (checkWorld) {
    const center = m.primePoint(x);
    const arbitraryView = m.rotor(unit([2, -3, 4]), 1.37);
    const worldAxis = m.rotate(arbitraryView, m.railAxis);
    const world = modes.map(windows => m.pointsAt(route, windows, time).map(point =>
      m.rotate(arbitraryView, sub(point, center).map(value => value / m.radius))));
    for (const index of letters.keys()) {
      const [s, b] = world.map(mode => mode[index]);
      close(disk(dot(s, worldAxis)), areas[0][index], 5e-9, 'sequential rotated world area');
      close(disk(dot(b, worldAxis)), areas[1][index], 5e-9, 'blended rotated world area');
      close(Math.PI * Math.hypot(...cross(s, b)), bounds[index], 5e-9, 'cross norm under camera rotation');
    }
  }

  return {areas, gaps, bounds, normalBound, bisectors};
}

function integrate(context, lo, hi, count) {
  const {route, modes, timeAt} = context;
  const split = [...new Set([lo, hi, ...modes.flatMap(windows => windows.flatMap(step =>
    [route.primeAt(step.from), route.primeAt(step.to)])).filter(x => lo < x && x < hi)])].sort((a, b) => a - b);
  const sums = letters.map(() => ({sequential: 0, blended: 0, signedGap: 0, absoluteGap: 0, crossBound: 0}));
  const errors = {sequential: 0, blended: 0, signedGap: 0, absoluteGap: 0, crossBound: 0, normalBound: 0};
  let normalBound = 0;

  for (let cell = 1; cell < split.length; cell++) {
    const left = split[cell - 1];
    const right = split[cell];
    const length = right - left;
    const stepSize = length / count;
    const middle = timeAt((left + right) / 2);
    const rates = modes.map(windows => {
      let speed = 0;
      let acceleration = 0;
      for (const step of windows) {
        if (!(step.from < middle && middle < step.to)) continue;
        const width = (step.to - step.from) * (route.last - route.first);
        speed += 1.5 * Math.abs(step.move.angle) / width;
        acceleration += 6 * Math.abs(step.move.angle) / (width * width);
      }
      return {speed, second: 2 * Math.PI * (acceleration + 2 * speed * speed)};
    });
    // With exact midpoint evaluations these are quadrature error bounds. The speed
    // bound is from max |smoothstep'| = 3/2 and max |smoothstep''| = 6.
    const secondFactor = length * stepSize ** 2 / 24;
    const lipschitzError = Math.PI * (rates[0].speed + rates[1].speed) * length * stepSize / 4;
    errors.sequential += secondFactor * rates[0].second;
    errors.blended += secondFactor * rates[1].second;
    errors.signedGap += secondFactor * (rates[0].second + rates[1].second);
    errors.absoluteGap += lipschitzError;
    errors.crossBound += lipschitzError;
    errors.normalBound += 1.5 * lipschitzError;

    for (let n = 0; n < count; n++) {
      const current = readings(context, left + (n + 0.5) * stepSize, n === 0);
      for (const index of letters.keys()) {
        sums[index].sequential += stepSize * current.areas[0][index];
        sums[index].blended += stepSize * current.areas[1][index];
        sums[index].signedGap += stepSize * current.gaps[index];
        sums[index].absoluteGap += stepSize * Math.abs(current.gaps[index]);
        sums[index].crossBound += stepSize * current.bounds[index];
      }
      normalBound += stepSize * current.normalBound;
    }
  }

  const totalGap = sums.reduce((sum, reading) => sum + reading.signedGap, 0);
  assert.ok(Math.abs(totalGap) <= normalBound + 1e-8);
  const corners = Object.fromEntries(letters.map((letter, index) => {
    const reading = sums[index];
    close(reading.sequential - reading.blended, reading.signedGap, 1e-8, 'integrated signed gap');
    assert.ok(Math.abs(reading.signedGap) <= reading.absoluteGap + 1e-8);
    assert.ok(reading.absoluteGap <= reading.crossBound + 1e-8);
    return [letter, Object.fromEntries(Object.entries(reading).map(([key, value]) => [key, round(value)]))];
  }));
  return {samples: (split.length - 1) * count, corners, signedGapSum: round(totalGap),
    normalBound: round(normalBound), exactEvaluationQuadratureError: Object.fromEntries(
      Object.entries(errors).map(([key, value]) => [key, Math.ceil(value * 1e12) / 1e12]))};
}

assert.ok(process.argv.length <= 3, 'Supply at most one late excerpts JSON');
const count = 1024;
const x = 50.1015;
const screenshot = prepareModel(null);
const screenshotIntegral = integrate(screenshot, x / 2, x, count);
const focus = readings(screenshot, x, true);
assert.equal(Math.sqrt(focus.areas[1][1] / Math.PI).toFixed(2), '0.99');
assert.equal(focus.areas[1][1].toFixed(2), '3.08');
assert.equal(screenshot.m.windowVolume(screenshot.route, 'blended', x / 2, x).toFixed(2), '73.86');
assert.equal(screenshot.m.windowVolume(screenshot.route, 'sequential', x / 2, x).toFixed(2), '76.15');

const cornerSource = fs.readFileSync(path.join(path.dirname(sourcePath), 'prime-cylinder-corner-replay.html'), 'utf8');
const cornerStart = cornerSource.indexOf('  const names = ');
const cornerEnd = cornerSource.indexOf('  const motion = ', cornerStart);
assert.ok(cornerStart >= 0 && cornerEnd > cornerStart, 'Missing corner horn model');
const cornersAtNoon = vm.runInNewContext(
  cornerSource.slice(cornerStart, cornerEnd) + '\n({models, stateAt});');
const noonCutoff = 99.4451874850728;
const noonRoute = cornersAtNoon.models[0];
assert.equal(noonRoute.a, 59);
assert.equal(noonRoute.b, 101);
const noon = Object.fromEntries(['weighted', 'gap'].map(mode => {
  const points = cornersAtNoon.stateAt(noonRoute, noonCutoff, mode).points;
  const result = bisectorFrame(points, points.map(point => disk(dot(point, axis))));
  close(result.dC, Math.PI, 1e-12, 'full noon C disk');
  close(result.difference, 0, 1e-12, 'noon A/B equality');
  close(result.cap, 0, 1e-12, 'vanishing noon cap');
  return [mode, result];
}));

const cases = [...localCases(), ...(process.argv[2] ? fartherCases(process.argv[2]) : [])];
const late = cases.map(preset => {
  const context = prepareModel(preset, screenshot.m.start);
  const current = readings(context, preset.focus, true);
  return {id: preset.id, window: [preset.lo, preset.hi], focus: preset.focus,
    focusGap: current.gaps.map(round), ...integrate(context, preset.lo, preset.hi, count)};
});

console.log(JSON.stringify({
  sourceSha256: crypto.createHash('sha256').update(source).digest('hex'),
  convention: 'Signed gap means sequential minus blended. Units are normalized disk area times rail distance.',
  accuracy: 'IEEE double samples. The quadrature errors are mathematical bounds for exact midpoint evaluations and exclude floating-point roundoff.',
  screenshot: {window: [x / 2, x], focusGap: focus.gaps.map(round),
    bisectors: {sequential: focus.bisectors[0], blended: focus.bisectors[1]}, ...screenshotIntegral},
  noon: {cutoff: noonCutoff, ...noon},
  late,
}, null, 2));
