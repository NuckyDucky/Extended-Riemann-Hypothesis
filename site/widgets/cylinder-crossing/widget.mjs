import {sites, presets, pairs, match, loops, totals} from './model.mjs';

const $ = id => document.getElementById(id);
const bits = [0,1];
const button = (text, label) => {
  const node = document.createElement('button');
  node.type = 'button';
  node.textContent = text;
  node.setAttribute('aria-label', label);
  return node;
};
let masks = [...presets.triple];
let hidden = -1;

function showWords(site) {
  hidden = site;
  Array.from($('views').children).forEach((node,i) => {
    node.setAttribute('aria-pressed', String(i-1 === site));
  });
  $('rows').replaceChildren(...pairs(site).map(row => {
    const cell = word => {
      const tile = document.createElement('span');
      tile.textContent = word;
      tile.dataset.word = word;
      if (site < 0 && match(word)) {
        tile.classList.add('hit');
        tile.setAttribute('aria-label', word+' matches both opposite pairs');
      }
      return tile;
    };
    const line = document.createElement('div');
    line.className = 'rows';
    const mid = document.createElement('i');
    mid.textContent = site < 0 ? '↔' : '=';
    line.append(cell(row.left), mid, cell(row.right));
    return line;
  }));
  score();
  $('caption').textContent = site < 0
    ? '✓ marks a cylinder match. Each small number on the left counts the counter’s loops for that word.'
    : 'With '+sites[site]+' hidden, all eight triples occur once on each side. Flipping that bit reverses parity.';
}

function score() {
  const counts = totals(masks, $('direction').value, loops);
  const target = totals(masks, $('direction').value, match);
  [$('ce').textContent, $('co').textContent] = target;
  [$('te').textContent, $('to').textContent] = counts;
  if (hidden < 0) for (const cell of $('rows').querySelectorAll('[data-word]')) {
    const word = cell.dataset.word;
    const value = loops(word, masks, $('direction').value);
    cell.dataset.count = value;
    cell.setAttribute('aria-label', word+', cylinder '+match(word)+', counter '+value);
  }
  const same = counts[0] === counts[1];
  const sameTotals = counts[0] === target[0] && counts[1] === target[1];
  $('outcome').textContent = same
    ? 'The counter gives equal totals. Only the cylinder distinguishes the collections here.'
    : sameTotals ? 'These totals match the cylinder’s. Compare the individual words to see whether the rules agree.'
    : 'This counter distinguishes the collections. A witness for this counter would need a different pair.';
}

function paint() {
  $('masks').replaceChildren(...[...sites].map((name,i) => {
    const box = document.createElement('div');
    box.className = 'mask';
    box.setAttribute('role','group');
    box.setAttribute('aria-label','Mask '+name);
    const text = (str, tag='span') => {
      const node = document.createElement(tag);
      node.textContent = str;
      box.append(node);
    };
    text(name,'b');
    bits.forEach(bit => text(bit));
    for (const row of bits) {
      text(row);
      for (const col of bits) {
        const pos = row*2+col;
        const cell = button('', name+' visible '+row+', hidden '+col);
        const update = () => {
          cell.textContent = masks[i][pos];
          cell.setAttribute('aria-pressed',String(masks[i][pos] === '1'));
        };
        update();
        cell.addEventListener('click', () => {
          const mask = masks[i];
          masks[i] = mask.slice(0,pos)+(1-Number(mask[pos]))+mask.slice(pos+1);
          $('preset').value = 'custom';
          update();
          score();
        });
        box.append(cell);
      }
    }
    return box;
  }));
  score();
}

['Show all', ...[...sites].map(s => 'Hide '+s)].forEach((name,i) => {
  const control = button(name, name);
  control.addEventListener('click', () => showWords(i-1));
  $('views').append(control);
});
$('preset').addEventListener('change', () => {
  masks = [...presets[$('preset').value]];
  paint();
});
$('direction').addEventListener('change', score);
showWords(hidden);
paint();
