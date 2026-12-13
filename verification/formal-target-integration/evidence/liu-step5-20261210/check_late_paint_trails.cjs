// Carry the full arithmetic paint rigidly with the labelled triangle, then
// evaluate the widget's two probe pairs in each order at matched physical cuts.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const evidence = require('./late-cycle-paint.json');
const source = fs.readFileSync(path.resolve(__dirname,'../../../../docs/figures/smooth-cylinder-replay.html'),'utf8');
const presets = JSON.parse(source.match(/const excerpts = \/\* EXCERPT_DATA \*\/ (.*);/)[1]);
const model = source.slice(source.indexOf('  const clamp ='),source.indexOf('  const endX ='));
const close = (a,b)=>assert(Math.abs(a-b)<1e-8*Math.max(1,Math.abs(a),Math.abs(b)),a+' vs '+b);
const rounded = x=>Number(x.toFixed(6));
const midpoint = pair=>(pair[0]+pair[1])/(2*evidence.scale);

function read(m,Q,mode) {
  const [u,v] = m.paintProbes(mode);
  const L = m.multiply(m.multiply(u,Q),v), R = m.multiply(m.multiply(v,Q),u);
  const odd = L.map((value,n)=>(value-R[n])/2);
  const gain = Math.abs(u[1]*v[0]-v[1]*u[0]);
  const transverse = Math.hypot(...odd)/gain;
  close(transverse,Math.hypot(Q[2],Q[3]));
  close(Math.hypot(...L),Math.hypot(...Q));
  close(Math.hypot(...R),Math.hypot(...Q));
  return {odd:rounded(Math.hypot(...odd)),transverse};
}

const results = presets.map((preset,n)=>{
  const m=vm.runInNewContext(model+';({routes,rotate,poseAt,unit,sub,cross,cornerPaint,paintProbes,multiply})',
    {preset,primeSelect:{add(){}},Option:class{}});
  return evidence.trails[n].map((endpoint,k)=>{
    const x=endpoint.cutoff, score=midpoint(endpoint.scoreScaled), d=midpoint(endpoint.directionScaled);
    assert.equal(x,[preset.lo,preset.focus,preset.hi][k]);
    // The restricted score uses the same shell in both routes. Verify it against the replay.
    let archived=preset.initial;
    for (const [cut,coeff,p] of preset.events) if(cut>=preset.lo && cut<=x) archived+=coeff*Math.log(p);
    close(archived,score);
    const readings={};
    for (const [name,route] of Object.entries(m.routes)) {
      const time=(x-route.first)/(route.last-route.first);
      const pose=m.poseAt(route.windows,time);
      const [A,B,C]=route.initial.map(v=>m.rotate(pose,v));
      // The arithmetic imaginary direction (1,1,-1) is opposite the initial
      // painted face normal. Reconstruct the current labelled normal from A,B,C.
      const normal=m.cornerPaint(m.cross(m.sub(B,A),m.sub(C,A))).slice(1);
      const Q=[score,...normal.map(v=>-Math.sqrt(3)*d*v)];
      close(Math.hypot(...Q),endpoint.magnitudeApprox);
      const seven=read(m,Q,'seven'), spire=read(m,Q,'roots');
      close(seven.transverse,spire.transverse);
      // sqrt(||Q||² - transverse²) is an upper bound for |score|;
      // hypot avoids subtracting nearly equal floating-point squares.
      const cap=Math.hypot(score,Q[1]);
      close(Math.hypot(cap,seven.transverse),Math.hypot(...Q));
      readings[name]={sevenOdd:seven.odd,spireOdd:spire.odd,magnitudeCapApprox:rounded(cap)};
    }
    return {cutoff:x,scoreApprox:rounded(score),magnitudeApprox:endpoint.magnitudeApprox,...readings};
  });
});
const out=path.join(__dirname,'late-paint-trails.json');
if(process.argv.includes('--write')) fs.writeFileSync(out,JSON.stringify(results,null,2)+'\n');
else assert.deepEqual(results,JSON.parse(fs.readFileSync(out,'utf8')));
console.log('PAINT_TRAILS_OK',results.length,'late excerpts, both blended paths and both full magnitude probes');
