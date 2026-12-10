const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const {action,samples} = require('./smooth_turn_examples.cjs');
const late = require('./late-cylinder-excerpts.json').excerpts;
const small = samples();
const examples = small.map(e=>({...e,label:'score crosses zero'})).concat(late.map(e=>({
  label:e.target.velocity.blended<0?'C in retrograde':'C advancing',
  focus:e.target.cutoff,lo:e.cutoffStart,hi:e.cutoffEnd,outerLeft:e.railBoundaryBeforeFirst,
  outerRight:e.railBoundaryAfterLast,marks:e.marks.map(m=>[m.prime,m.action]),slots:e.initialSlots,
  initial:e.initialScore,events:e.events.map(v=>[v.cutoff,v.coefficient,v.prime])
})));
const file=path.resolve(__dirname,'../../../../docs/figures/smooth-cylinder-replay.html');
let source=fs.readFileSync(file,'utf8');
const dataLine='const excerpts = /* EXCERPT_DATA */ '+JSON.stringify(examples)+';';
if(process.argv.includes('--embed')) {
  source=source.replace(/const excerpts = \/\* EXCERPT_DATA \*\/ .*?;\r?$/m,dataLine);
  fs.writeFileSync(file,source);
}
assert(source.includes(dataLine));
const math=source.slice(source.indexOf('  const clamp ='),source.indexOf('  const endX ='));
function load(preset) {
  return vm.runInNewContext(math+';({r:routes.up,routes,rotate,poseAt,start,radius,windowVolume,moves,readPaint,paintProbes,multiply})',
    {preset,primeSelect:{add(){}},Option:class{}});
}
function close(a,b,tol=1e-8) {assert(Math.abs(a-b)<tol,`${a} vs ${b}`);}
const original=load(null);
function sameQuaternion(actual,expected) {
  assert.equal(actual.length,4);
  expected.forEach((v,n)=>close(actual[n],v));
}
const unitMarks=[[0,1,-1,0],[0,0,1,1],[0,-1,0,-1]].map(q=>q.map(x=>x/Math.sqrt(2)));
for (const [n,mark] of unitMarks.entries()) {
  sameQuaternion(original.readPaint(original.start,String(n),[],'hamilton')[0],mark);
}
for (const mode of ['roots','seven']) {
  const [I,J]=original.paintProbes(mode), mul=original.multiply;
  const cube=mul(mul(I,I),I), square=mul(J,J);
  sameQuaternion(cube, square);
  sameQuaternion(cube,mode==='roots'?[0,-1,0,0]:mul(I,J.map((v,n)=>n?-v:v)));
}
const unitQ=[1,0,0,0];
const [wI,wJ]=original.paintProbes('scaled'), wK=[0,0,0,1/Math.sqrt(3)];
for (const [axis,weight] of [[wI,1],[wJ,2],[wK,3]]) {
  sameQuaternion(original.multiply(axis,axis).map(n=>weight*n),unitQ.map(n=>-n));
}
for(const [p,move] of Object.entries(original.moves)) {
  if(+p===120)continue;
  const key=move.angle===0?(+p===23?'ramified':'fixed'):move.color==='swap'?'swap':move.angle>0?'+':'-';
  assert.equal(action(+p),key);
}
function lead(m,x,k,kind) {
  const t=(x-m.r.first)/(m.r.last-m.r.first);
  return m.rotate(m.poseAt(kind==='blended'?m.r.windows:m.r.steps,t),m.start[k])[0];
}
for(const [index,e] of [null,...examples].entries()){
  const m=load(e),focus=e?e.focus:50.1015;
  for (const route of Object.values(m.routes)) {
    for (const windows of [route.steps,route.windows]) {
      for (const t of [0,.137,.5,(focus-route.first)/(route.last-route.first),.931,1]) {
        const pose=m.poseAt(windows,t), vectors=route.initial.map(p=>m.rotate(pose,p));
        for (const mode of ['hamilton','scaled','roots','seven']) {
          const read=(target,weights)=>m.readPaint(vectors,target,weights,mode);
          for (const value of read('mix',[1,1,1])) sameQuaternion(value,[0,0,0,0]);
          const [Q,L,R,even,odd]=read('mix',[2,-1,.5]);
          close(Math.hypot(...Q)**2,(3**2+1.5**2+1.5**2)/2);
          L.forEach((v,n)=>{close(even[n]+odd[n],v);close(even[n]-odd[n],R[n]);});
          for (const target of ['0','1','2']) close(Math.hypot(...read(target,[])[0]),1);
          if (mode==='hamilton') {
            const [w,x,y,z]=Q;
            sameQuaternion(even,[0,-y,-x,0]); sameQuaternion(odd,[z,0,0,w]);
          }
        }
      }
    }
  }
  for(const kind of ['sequential','blended']){
    const span=e?[e.lo,e.hi]:[2,120];
    for(let j=0;j<=80;j++){
      const x=span[0]+j*(span[1]-span[0])/80;
      close([0,1,2].reduce((s,k)=>s+lead(m,x,k,kind),0),0);
    }
    if(index===0){
      const area=Math.PI*(1-(lead(m,focus,1,kind)/m.radius)**2);
      if(kind==='blended')close(area,3.07680232246445);
      close(m.windowVolume(m.r,kind,focus/2,focus),kind==='blended'?73.86056215486818:76.1493782526044);
    }else if(index>small.length){
      const a=late[index-1-small.length].anchors;
      for(const row of a){
        close(lead(m,row.cutoff,2,kind),row.cAxialLead[kind],5e-8);
        const l=row.cutoff-.001,h=row.cutoff+.001;
        close(.074+(lead(m,h,2,kind)-lead(m,l,2,kind))/(h-l),row.velocity[kind],5e-6);
      }
    }
  }
}
console.log('SMOOTH_WINDOW_REPLAY_OK',examples.length,'late excerpts, screenshot readings and three-corner closure');

// Compare the independently seeded words at the same physical cutoff.
const descendingSeeds=['102','210','102','120','120'];
for(const [index,e] of [null,...examples].entries()){
  const m=load(e), lo=e?e.lo:2, hi=e?e.hi:120;
  if(e) {
    const canonical=original.start.map(v=>Array.from(v).join(','));
    const seeds=Array.from(m.routes.down.initial,v=>canonical.indexOf(Array.from(v).join(','))).join('');
    assert.equal(seeds,descendingSeeds[index-1]);
  }
  for(const kind of ['steps','windows']){
    const nodes=new Set([e?e.focus:50.1015]);
    for(let j=0;j<=1000;j++) nodes.add(lo+(hi-lo)*j/1000);
    for(const route of Object.values(m.routes)){
      for(const mark of route[kind]){
        for(const t of [mark.from,mark.to,(mark.from+mark.to)/2]){
          const x=route.primeAt(t);
          if(lo<=x && x<=hi) nodes.add(x);
        }
      }
    }
    for(const x of nodes){
      const diskSets=[];
      for(const route of [m.routes.up,m.routes.down]){
        const t=(x-route.first)/(route.last-route.first),q=m.poseAt(route[kind],t);
        const disks=Array.from(route.initial,p=>Math.PI*(1-(m.rotate(q,p)[0]/m.radius)**2));
        const activeSwap=route[kind].find(s=>s.move.color==='swap'&&s.from<t&&t<s.to);
        let angle=0;
        if(activeSwap){
          const z=(t-activeSwap.from)/(activeSwap.to-activeSwap.from);
          angle=Math.PI*z*z*(3-2*z);
        }
        close(disks.reduce((a,b)=>a+b,0),1.5*Math.PI*(1+Math.cos(angle)**2));
        diskSets.push(disks);
      }
      const delta=diskSets[1].map((v,j)=>v-diskSets[0][j]);
      close(delta[0]+delta[1]+delta[2],0);
      if(!e && kind==='windows' && x===50.1015){
        close(delta[0],.15925349488); close(delta[1],-.55069578559); close(delta[2],.39144229071);
        console.log('MATCHED_ORDER_DELTA',x,delta);
      }
    }
  }
}

// Green's signed reading for the radius-normalized (axial lead, transverse distance)
// projection. Exact circular-arc integrals add with their direction. A straight
// chord from the last point to the first supplies the remaining determinant.
function semicircle(m,lo,hi) {
  function point(x) {
    const h=Math.max(-1,Math.min(1,lead(m,x,2,'blended')/m.radius));
    return [h,Math.sqrt(Math.max(0,(1-h)*(1+h)))];
  }
  const first=point(lo);
  let previous=first, sectors=0, variation=0;
  for(let i=1;i<=1000;i++){
    const current=point(lo+(hi-lo)*i/1000);
    const det=previous[0]*current[1]-previous[1]*current[0];
    const dot=previous[0]*current[0]+previous[1]*current[1];
    const angle=Math.atan2(det,dot);
    sectors+=angle/2;
    variation+=Math.abs(angle);
    previous=current;
  }
  const difference=Math.atan2(previous[1],previous[0])-Math.atan2(first[1],first[0]);
  const closed=sectors+(previous[0]*first[1]-previous[1]*first[0])/2;
  close(closed,(difference-Math.sin(difference))/2);
  assert(Math.abs(closed)<=Math.PI/2+1e-10);
  return {closed,variation};
}
for(const e of [null,...examples]){
  const m=load(e), lo=e?e.lo:50.1015/2, hi=e?e.hi:50.1015;
  const forward=semicircle(m,lo,hi), reverse=semicircle(m,hi,lo);
  close(forward.closed,-reverse.closed);
  console.log('CENTERED_SEMICIRCLE',lo,hi,forward);
}
