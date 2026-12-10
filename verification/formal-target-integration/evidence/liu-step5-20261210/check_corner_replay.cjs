// Check the restored shared quaternion motion, its rail velocity, and the restricted field on the same cutoff.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');

const figureDir = path.resolve(__dirname, '../../../../docs/figures');
function loadModel(filename, extra) {
  const html = fs.readFileSync(path.join(figureDir, filename), 'utf8');
  const root = html.indexOf("const root = document.getElementById('sextic-prime-horn')");
  const start = html.indexOf("  const names = ['A', 'B', 'C'];", root);
  const end = html.indexOf('  const motion = matchMedia', start);
  assert(root > 0 && start > root && end > start);
  return vm.runInNewContext(html.slice(start, end) +
    '\n({models,stateAt,scoreAt,boxVolumesAt,axialScale' + extra + '})', {}, {filename,timeout:5000});
}
const original = loadModel('sextic-cylinder-2026-12-02.html', '');
const replay = loadModel('prime-cylinder-corner-replay.html', ',restricted');
function close(value, expected, tolerance = 1e-9) {
  assert(Number.isFinite(value) && Math.abs(value-expected) <= tolerance, `${value} differs from ${expected}`);
}
for (const [i, model] of replay.models.entries()) {
  const reference = original.models[i];
  const field = replay.restricted[i];
  for (let j=0; j<=160; j++) {
    const x=model.a+(model.b-model.a)*j/160;
    const state=replay.stateAt(model,x), archived=original.stateAt(reference,x);
    for (let k=0; k<3; k++) {
      state.points[k].forEach((v,l)=>close(v,archived.points[k][l]));
      close(state.speeds[k],archived.speeds[k]);
      const next=state.points[(k+1)%3];
      close(Math.hypot(...state.points[k].map((v,l)=>v-next[l])),Math.sqrt(3));
    }
    for (let k=0; k<3; k++) close(state.points.reduce((n,p)=>n+p[k],0),0);
    close(state.speeds.reduce((a,b)=>a+b,0),3);
    const exact=reference.classShell.reduce((s,p)=>
      p.p%12===1 && p.p<x && x<=2*p.p?s+8*p.weight:s,0);
    close(replay.scoreAt(field.shell,x),exact);
  }
}
for(const [index,x,prime,hinge] of [[0,64.75,67,1],[0,76.75,79,0],[2,825.75,827,1]]) {
  const model=replay.models[index];
  const state=replay.stateAt(model,x);
  assert.equal(state.step.p,prime);
  close(state.speeds[hinge],1);
  assert(state.speeds[2]<0);
  const dt=1e-4;
  const before=replay.stateAt(model,x-dt), after=replay.stateAt(model,x+dt);
  for (let k=0;k<3;k++) {
    const offsetSpeed=replay.axialScale*(after.points[k][0]-before.points[k][0])/(2*dt);
    close(1+offsetSpeed,state.speeds[k],2e-7);
  }
  const diskArea=points=>Math.PI*(points[2][1]**2+points[2][2]**2);
  const field=replay.restricted[index];
  const gainAt=t=>replay.boxVolumesAt(field,t).above;
  console.log('C_REPLAY',JSON.stringify({prime,x,axialSpeeds:state.speeds,
    restrictedScore:replay.scoreAt(field.shell,x),
    hornDiskShrinks:diskArea(after.points)<diskArea(before.points),
    restrictedAreaIncreases:gainAt(x+dt)>gainAt(x-dt)}));
}
const field=replay.restricted[2];
const score=x=>replay.scoreAt(field.shell,x);
close(score(829.001)-score(829),-16*Math.log(829));
const area=replay.boxVolumesAt(field,853);
close(area.above,.164473636,5e-10);
close(area.below,0);
// In these equal-length swaps C starts in the same slot, with the same
// rotation axis and angular speed. Translation by 12 identifies its entire path.
const model=replay.models[0], firstField=replay.restricted[0];
const first=model.steps.find(step=>step.p===67), second=model.steps.find(step=>step.p===79);
assert.deepEqual([first.from,first.to,second.from,second.to],[64,69,76,81]);
for(const step of [first,second]) {
  assert.equal(step.move.kind,'swap');
  assert.equal(step.slots[2],2);
  assert.equal(step.weighted.length,1);
  close(step.weighted[0].phase,0);
  close(step.weighted[0].slope,Math.PI/5);
}
for(let i=0;i<100;i++) {
  const t=(i+.5)/20;
  const left=replay.stateAt(model,64+t),right=replay.stateAt(model,76+t);
  left.points[2].forEach((v,k)=>close(v,right.points[2][k]));
  close(left.speeds[2],right.speeds[2]);
  close(replay.scoreAt(firstField.shell,64+t),0);
  close(replay.scoreAt(firstField.shell,76+t),8*Math.log(73));
}
const positiveArea=(a,b)=>replay.boxVolumesAt(firstField,b).above-replay.boxVolumesAt(firstField,a).above;
close(positiveArea(64,69),0);
close(positiveArea(76,81),16*Math.log(73)*(1/Math.sqrt(76)-1/9));
console.log('MATCHED_C_PATH',JSON.stringify({first:[64,69],second:[76,81],
  firstPositiveArea:positiveArea(64,69),secondPositiveArea:positiveArea(76,81)}));
console.log('CORNER_REPLAY_PASS four windows, 644 common poses and three backward velocities');
