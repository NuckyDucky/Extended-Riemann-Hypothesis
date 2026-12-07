import test from 'node:test';
import assert from 'node:assert/strict';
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
 assert.deepEqual(ji,K.map(v=>-v));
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