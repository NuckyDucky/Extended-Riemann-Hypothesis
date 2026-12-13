// Run the widget itself against a small DOM and the independent cubic classifier.
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const assert = require('node:assert/strict');
const {action} = require('./smooth_turn_examples.cjs');
const html = fs.readFileSync(path.join(__dirname, '../../../../docs/figures/painted-prime-lines.html'), 'utf8');
const nodes = new Map();
function element() {
  return {
    children: [], value: '', textContent: '',
    add() {}, addEventListener(name, fn) { this[name] = fn; },
    replaceChildren() { this.children = []; },
    append(node) { this.children.push(node); },
    insertRow() { const row = element(); this.append(row); return row; },
    insertCell() { const cell = element(); this.append(cell); return cell; },
  };
}
function field(id) {
  if (!nodes.has(id)) nodes.set(id, element());
  return nodes.get(id);
}
const root = {querySelector: id => field(id.slice(4))};
const document = {getElementById: () => root, createElement: element};
vm.runInNewContext(html.match(/<script>([\s\S]*?)<\/script>/)[1], {
  document, window: {addEventListener() {}}, Option: class {},
});
function readings() {
  assert.equal(field('error').textContent, '');
  return Object.fromEntries(field('rows').children.map(row => {
    const [key, ...pair] = row.children.map(cell => cell.textContent);
    return [key, pair];
  }));
}
function set(key, value) {
  field(key).value = value;
  field(key).input();
}
let rows = readings();
assert.deepEqual(rows['Ascending end slots'], ['CAB', 'CAB']);
assert.deepEqual(rows['Descending end slots'], ['CAB', 'CAB']);
const exact = [8*Math.log(109*157/97**2), 8*Math.log(97*109/157**2)];
assert.deepEqual(rows['Raw score'], exact.map(v => v.toFixed(6)));
set('s', '1');
rows = readings();
assert.deepEqual(rows['Raw score'], exact.map(v => v.toFixed(6)));
assert.deepEqual(rows['Ordinary prime layer'], Array(2).fill((1/97+1/109+1/157).toFixed(6)));
assert.equal(rows['Painted prime layer'][0], (8*(-2*Math.log(97)/97+Math.log(109)/109+Math.log(157)/157)).toFixed(6));
field('real').onclick();
const actual = field('marks').value.split('\n').map(line => line.split(' '));
const primes = Array.from({length:60}, (_,i) => i+61)
  .filter(p => !Array.from({length:Math.floor(Math.sqrt(p))-1}, (_,j) => j+2).some(d => p%d===0));
assert.deepEqual(actual.map(row => +row[0]), primes);
for (const [p,a,b] of actual) {
  const mark = action(+p);
  assert.equal(a, {swap:'S', fixed:'F'}[mark] ?? mark);
  assert.equal(b, a);
}
rows = readings();
assert.deepEqual(rows['Raw score'], [(8*Math.log(73)).toFixed(6), (-16*Math.log(101)).toFixed(6)]);
set('marks', '91 F F');
assert.equal(field('result').hidden, true);
field('triple').onclick();
set('marks', '79 F +\n157 + F');
assert.equal(field('range').textContent, '1 listed primes in (79, 158]');
console.log('PAINTED_PRIME_LINES_WIDGET_OK');
