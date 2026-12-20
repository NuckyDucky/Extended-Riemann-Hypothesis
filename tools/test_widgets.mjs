import test from 'node:test';
import { levels, measured, turn } from '../site/widgets/triple-helix/geometry.mjs';
import { words, match, loops, parity, pairs, presets, totals } from '../site/widgets/cylinder-crossing/model.mjs';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { Script } from 'node:vm';
import {primesThrough,rootCountCubic,classifyPrime,primeBox,primeDataset}
  from '../site/widgets/prime-cylinder/model.mjs';
import {exactLogRemainder,dyadicRemainder,leadingStirlingLog,logFactorial}
  from '../site/widgets/stirling-correction/model.mjs';
import {I,J,K,ZERO,multiply,threeReadings,undoThree,recoveryError}
  from '../site/widgets/quaternion-painting/model.mjs';

test('cubic root classes distinguish same-residue 101 and 193',()=>{
 assert.equal(101%23,193%23);
 assert.equal(rootCountCubic(101),3);
 assert.equal(rootCountCubic(193),0);
 assert.deepEqual([classifyPrime(101).coefficient,classifyPrime(193).coefficient],[-2,1]);
 assert.equal(classifyPrime(829).kind,'split');
 assert.equal(classifyPrime(23).kind,'ramified');
 assert.deepEqual(primesThrough(12),[2,3,5,7,11]);
});
test('prime cutoff uses a half-open window and signed log weights',()=>{
 const records=primeDataset(853);
 const box=primeBox(853,records);
 const manual=records.filter(p=>p.prime>=853/2&&p.prime<853&&p.kind!=='ramified')
  .reduce((v,p)=>v+p.coefficient*Math.log(p.prime),0);
 assert.ok(Math.abs(box.score-manual)<1e-12);
 assert.ok(box.split>0&&box.cycles>0);
 assert.equal(primeBox(829,records).split,records.filter(p=>p.prime>=829/2&&p.prime<829&&p.kind==='split').length);
});
test('dyadic Laplace evaluator agrees with direct factorial remainder',()=>{
 for(const n of [1,2,10,50,100]){
  const direct=exactLogRemainder(n),series=dyadicRemainder(n);
  assert.ok(Math.abs(direct-series.value)<5e-7,'remainder mismatch at '+n+': '+direct+' / '+series.value);
  assert.ok(series.value>0);
  assert.ok(series.tailUpperBound>0&&series.tailUpperBound<1e-8);
  assert.ok(Math.abs(logFactorial(n)-leadingStirlingLog(n)-direct)<1e-12);
 }
});
test('Hamilton basis order is noncommutative',()=>{
 const ij=multiply(I,J),ji=multiply(J,I);
 assert.deepEqual(ij,K);
 assert.deepEqual(ji,[0,0,0,-1]);
 assert.deepEqual(multiply(I,I),[-1,0,0,0]);
});
test('three painted readings recover their ordered quaternion inputs',()=>{
 const samples=[
  [[.6,.3,-.5,.2],[.2,-.6,.7,.3],[.4,.8,.1,-.4]],
  [ZERO,I,J],
  [[2,-1,3,-4],[0,0,0,0],[-1,2,0,.75]]
 ];
 for(const input of samples){
  assert.ok(recoveryError(input)<1e-12);
  const restored=undoThree(threeReadings(...input));
  for(let j=0;j<3;j++)for(let k=0;k<4;k++)assert.ok(Math.abs(restored[j][k]-input[j][k])<1e-12);
 }
});

test('the published 3D cylinder preserves source computations and parses its inline scripts',()=>{
 const html=readFileSync(new URL('../site/widgets/prime-cylinder/index.html',import.meta.url),'utf8');
 for(const phrase of [
   'id="sph-solid"', 'id="sph-moving"', 'id="sph-phase"', 'id="sph-profile"',
   'function buildModel(a,b)', "function stateAt(model,x,mode='weighted')",
   'function boxVolumesAt(model, x)', 'function drawBase()',
   'erh:cylinder-reading', 'erh:cylinder-resize',
   'id="sph-score"', 'id="sph-positive"', 'id="sph-negative"', 'id="sph-smaller"',
   'id="sph-motion-toggle"', 'id="sph-cylinder-lock"', 'id="sph-quaternion-lock"',
   'id="sph-cylinder-orbit"', 'id="sph-quaternion-orbit"'
 ])assert.ok(html.includes(phrase),'Missing original calculation, live reading or camera control: '+phrase);
 const scripts=[...html.matchAll(/<script(?:\s[^>]*)?>([\s\S]*?)<\/script>/g)];
 assert.ok(scripts.length>=2,'Expected the mathematical engine and embedded-view setup');
 for(const [,code] of scripts)assert.doesNotThrow(()=>new Script(code));
 const timeline=html.match(/<input\b[^>]*id="sph-x"[^>]*>/)?.[0]||'';
 for(const attribute of ['min="821"','max="853"','value="829"'])
   assert.ok(timeline.includes(attribute),'The default prime interval is missing '+attribute);
 assert.match(html,/\bboxView\s*=\s*true\b/,'Default must show the signed-area geometry');
 assert.ok(!html.includes('id="sph-segment"'),'The retired segment selector must not return');
});
test('green 829 enters the half-open prime box only after 829',()=>{
 const entries=primeDataset(850);
 const before=primeBox(829,entries),after=primeBox(830,entries);
 assert.ok(before.score>0,'The cited 829 reading should be positive at its boundary');
 assert.ok(after.score<0,'The cited 830 reading should be negative after green 829 enters');
 assert.equal(classifyPrime(829).coefficient,-2);
 assert.equal(classifyPrime(827).coefficient,0);
 assert.equal(classifyPrime(839).coefficient,0);
});
test('marked S3 matrices give the expected canonical split/turn/swap trace',()=>{
 const rep=perm=>{
  const m=(i,j)=>Number(perm[j]===i)-Number(perm[2]===i);
  return [[m(0,0),m(0,1)],[m(1,0),m(1,1)]];
 };
 for(const [perm,coefficient] of [
   [[0,1,2],-2], [[0,2,1],0], [[1,2,0],1], [[2,0,1],1]
 ]){
   const m=rep(perm),q=[m[0][0],m[1][0],m[0][1],m[1][1]];
   assert.equal(-(m[0][0]+m[1][1])||0,coefficient);
   assert.equal(q.length,4);
   assert.ok(q.every(Number.isInteger));
 }
});
test('the standalone quaternion page links into the unified 3D reading',()=>{
 const html=readFileSync(new URL('../site/widgets/quaternion-painting/index.html',import.meta.url),'utf8');
 assert.ok(html.includes('content="0; url=../prime-cylinder/"'));
 assert.ok(!html.includes('id="paint-plot"'));
});

test('opposite matches survive all four hidden-site comparisons', () => {
  for (let hide = 0; hide < 4; hide++) {
    const rows = pairs(hide);
    assert.equal(new Set(rows.map(row => row.left)).size, 8);
    for (const row of rows) {
      assert.equal(row.left, row.right);
      assert.equal(parity(row.even), 0);
      assert.equal(parity(row.odd), 1);
    }
  }
  assert.deepEqual(words.filter(match), ['0000','0101','1010','1111']);
  assert.deepEqual(totals(presets.triple, 'AB', loops), [2,2]);
  assert.deepEqual(totals(presets.point, 'AB', loops), [1,0]);
  assert.deepEqual(totals(presets.open, 'BC', loops), [32,32]);
  assert.equal(loops('0011', presets.pairs, 'AB'), 1);
  assert.equal(loops('0011', presets.pairs, 'BC'), 0);
});

test('all 131072 oriented one-bit products agree with direct matrix multiplication', () => {
  // For a fixed pair of letters the number of common hidden bits is
  // the dot product of two rows. The two disjoint edges then multiply.
  const tables = Array.from({length:16}, (_,i) => i.toString(2).padStart(4,'0'));
  for (const direction of ['AB','BC']) {
    let tie = 0, sameTotals = 0, identical = 0;
    for (let n=0; n<65536; ++n) {
      const masks = [0,4,8,12].map(k => tables[(n >> k) & 15]);
      const score = [0,0];
      let same = true;
      for (const word of words) {
        const dot = (left,right) => {
          const i = 2*word[left], j = 2*word[right];
          return masks[left][i]*masks[right][j] + masks[left][i+1]*masks[right][j+1];
        };
        const product = direction === 'AB' ? dot(0,1)*dot(2,3) : dot(1,2)*dot(3,0);
        const count = loops(word, masks, direction);
        assert.equal(count, product);
        score[parity(word)] += count;
        if (count !== match(word)) same = false;
      }
      if (score[0] === score[1]) ++tie;
      if (score[0] === 4 && score[1] === 0) ++sameTotals;
      if (same) ++identical;
    }
    assert.deepEqual([tie, sameTotals, identical], [54720,32,0]);
  }
});


test('triple helix uses the two integer counts at each doubling of 59', () => {
  // An independent count using the original forms. Both forms are at
  // least (x²+y²)/2, so this square contains all solutions.
  for (const { n, A, B, D } of levels) {
    const limit = Math.floor(Math.sqrt(2*n));
    let a = 0, b = 0;
    for (let x = -limit; x <= limit; x++) {
      for (let y = -limit; y <= limit; y++) {
        if (x*x + x*y + 6*y*y === n) a++;
        if (2*x*x + x*y + 3*y*y === n) b++;
      }
    }
    assert.deepEqual([A, B, D], [a, b, a-b]);
  }
  assert.equal(measured.length, 7);
  for (const [k, [x, y]] of measured.entries()) {
    const { n, A, B, D } = levels[k];
    assert.equal(n, 59*2**k);
    assert.equal(D + levels[k+1].D + levels[k+2].D, 0);
    if (k >= 3) assert.deepEqual([A,B], [levels[k-3].A+4,levels[k-3].B+4]);
    assert.ok(Math.abs(x*x+y*y-1) < 1e-12);
    for (let j = 0; j < 3; j++) {
      const [u,v] = turn(k,j);
      const [mx,my] = measured[(k+j)%3];
      assert.ok(Math.hypot(u-mx,v-my) < 1e-12);
    }
  }
  for (let k = 0; k < 6; k++) {
    const [x,y] = turn(k,0), [u,v] = turn(k+1,0);
    assert.ok(Math.abs(x*v-y*u + Math.sqrt(3)/2) < 1e-12);
  }
});
