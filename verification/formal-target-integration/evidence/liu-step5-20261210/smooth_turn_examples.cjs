// Generate small playable excerpts, carrying the original ascending pose all the way from 2.
// The bound keeps every intermediate coefficient below Number.MAX_SAFE_INTEGER.
const fs = require('node:fs');
const path = require('node:path');
const limit = 1_120_000;
const squares23 = new Set(Array.from({length: 23}, (_, x) => x * x % 23));

function action(p) {
  if (p === 2) return '+';
  if (p === 23) return 'ramified';
  if (!squares23.has(p % 23)) return 'swap';
  const mod = x => ((x % p) + p) % p;
  // Coefficients in F_p[t]/(t³-t-1).
  function mul([a,b,c],[d,e,f]) {
    const t3 = b*f+c*e, t4 = c*f;
    return [mod(a*d+t3), mod(a*e+b*d+t3+t4), mod(a*f+b*e+c*d+t4)];
  }
  const t = [0,1,0];
  let n=p, b=[1,0,0], base=t;
  while (n) {
    if (n%2) b=mul(b,base);
    base=mul(base,base);
    n=Math.floor(n/2);
  }
  if (b[0]===0 && b[1]===1 && b[2]===0) return 'fixed';
  const c=t.map((v,i)=>mod(-v-b[i]));
  const sub=(u,v)=>u.map((q,i)=>mod(q-v[i]));
  const delta=mul(mul(sub(t,b),sub(b,c)),sub(c,t));
  if (delta[1] || delta[2] || mod(delta[0]**2+23)!==0) throw Error('orientation at '+p);
  return delta[0]<p-delta[0]?'+':'-';
}

function samples() {
  const composite=new Uint8Array(limit+1);
  const marks=[], checkpoints=[], events=[];
  let slots=[0,1,2];
  for(let p=2;p<=limit;p++) {
    if(composite[p]) continue;
    for(let m=p*p;m<=limit;m+=p) composite[m]=1;
    const move=action(p);
    if(p>=998000) checkpoints.push(slots);
    marks.push([p,move]);
    if(move==='swap') slots=slots.map(i=>[0,2,1][i]);
    if(move==='+' || move==='-') slots=slots.map(i=>(i+(move==='+'?1:2))%3);
    const coefficient=p%12!==1?0:move==='fixed'?-16:move==='swap'?0:8;
    if(coefficient) {
      events.push([p,coefficient,p]);
      if(2*p<=limit) events.push([2*p,-coefficient,p]);
    }
  }
  events.sort((a,b)=>a[0]-b[0]);
  const offset=marks.findIndex(([p])=>p>=998000);
  const candidates=[];
  let score=0, compensation=0, j=offset;
  for(const [x,c,p] of events) {
    const before=score, term=c*Math.log(p)-compensation;
    score=before+term;
    compensation=(score-before)-term;
    if(x<1_000_000 || x>limit-200) continue;
    while((marks[j][0]+marks[j+1][0])/2<x) j++;
    // The exit of p at 2p can occur in the middle of an unrelated swap.
    const [q,move]=marks[j];
    if(move!=='swap' || checkpoints[j-offset][2]===0) continue;
    const left=(q+marks[j-1][0])/2, right=(q+marks[j+1][0])/2;
    if(x<=left+1 || x>=right-1 || right-left>19) continue;
    // Use examples with both a sign change and enough room to see the turn.
    if(Math.sign(before)===Math.sign(score)) continue;
    const first=j-5,last=j+5, lo=marks[first+1][0],hi=marks[last-1][0];
    const windowEvents=events.filter(e=>e[0]>=lo && e[0]<=hi);
    const initial=before-windowEvents.filter(e=>e[0]<x).reduce((s,e)=>s+e[1]*Math.log(e[2]),0);
    candidates.push({focus:x,prime:q,lo,hi,outerLeft:(marks[first-1][0]+marks[first][0])/2,
      outerRight:(marks[last][0]+marks[last+1][0])/2,marks:marks.slice(first,last+1),slots:checkpoints[first-offset],
      initial,events:windowEvents,before,after:score,left,right});
    if(candidates.length===2) break;
  }
  if(candidates.length!==2) throw Error('Missing score-changing examples');
  return candidates;
}
if(require.main===module) {
  const generated=JSON.stringify(samples(),null,2)+'\n';
  const dest=path.join(__dirname,'smooth-turn-examples.json');
  if(process.argv.includes('--write')) fs.writeFileSync(dest,generated);
  else if(fs.readFileSync(dest,'utf8').replaceAll('\r\n','\n')!==generated) throw Error('Example mismatch');
  console.log(generated);
}
module.exports={action,samples};
