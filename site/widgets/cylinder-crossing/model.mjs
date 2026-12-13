// At width one, either i,k are bits or x,y are bits. The other pair is fixed.
export const sites = 'ABCD';
export const presets = Object.freeze({
  triple: ['1001', '1001', '1000', '1010'],
  pairs:  ['1001', '1001', '1001', '1001'],
  point:  ['1000', '1000', '1000', '1000'],
  open:   ['1111', '1111', '1111', '1111']
});

export const words = Array.from({length:16}, (_,i) => i.toString(2).padStart(4, '0'));
export const parity = word => [...word].filter(x => x === '1').length % 2;
export const match = word => Number(word[0] === word[2] && word[1] === word[3]);

export function loops(word, masks, direction) {
  let count = 0;
  for (let p = 0; p <= 1; ++p) {
    for (let q = 0; q <= 1; ++q) {
      const hidden = direction === 'AB' ? [p,p,q,q] : [q,p,p,q];
      if (masks.every((mask,i) => mask[2*Number(word[i]) + hidden[i]] === '1')) ++count;
    }
  }
  return count;
}

export function pairs(hide) {
  const site = hide < 0 ? 3 : hide;
  const view = word => hide < 0 ? word : word.slice(0,site)+'·'+word.slice(site+1);
  return words.filter(w => !parity(w)).map(w => {
    const twin = w.slice(0,site)+(1-Number(w[site]))+w.slice(site+1);
    return {even:w, odd:twin, left:view(w), right:view(twin)};
  }).sort((x,y) => x.left.localeCompare(y.left));
}

export function totals(masks, direction, score) {
  const out = [0,0];
  for (const word of words) out[parity(word)] += score(word, masks, direction);
  return out;
}
