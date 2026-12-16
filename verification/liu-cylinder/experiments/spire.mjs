// Run with Node.js >= 18. Output files are written beside this module.
import {writeFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const {PI, sin, cos, tan, exp, hypot, sqrt, abs, max} = Math;
const save = (name, text) => writeFileSync(new URL(name, import.meta.url), text);
const lin = (a,b,n) => Array.from({length:n+1},(_,i)=>a+(b-a)*i/n);
const sorted = xs => [...new Set(xs)].sort((x,y)=>x-y);
const t = PI/4;
let d = .74;
for(let k=0;k<8;k++) d -= (d-cos(d))/(1+sin(d));
const height = u => u/cos(u)*exp(-u*tan(u));
const A = height(t), D = height(d);
const one=[1,0,0,0], zero=[0,0,0,0], I=[0,1,0,0], J=[0,0,1,0], K=[0,0,0,1];
const mul = ([a,b,c,e],[w,x,y,z]) => [
  a*w-b*x-c*y-e*z, a*x+b*w+c*z-e*y, a*y-b*z+c*w+e*x, a*z+b*y-c*x+e*w
];
const add = (p,q) => p.map((v,i)=>v+q[i]);
const scale = (s,p) => p.map(v=>v*s);
const dist = (p,q) => hypot(...p.map((v,i)=>v-q[i]));
function hExp([a,b,c,e]){
  const r=hypot(b,c,e), R=exp(a), s=r===0 ? R : R*sin(r)/r;
  return [R*cos(r),s*b,s*c,s*e];
}
function step(y,[p,q]){
  return [hExp(mul(scale(y,I),q)),hExp(mul(scale(-y,I),p))];
}
const residual = (p,q) => max(dist(p[0],q[0]),dist(p[1],q[1]));
const coords = ([x,i,j,k]) => ({real:x,imag:i,rho:hypot(j,k)});
const tol=1e-12, limit=20000;
function cap(y){
  let pair=[one,one];
  for(let n=0;;n++){
    // In the invariant conjugate plane both output norms are exp(y Im_i P).
    if(abs(y*pair[0][1])>700) return {y,...coords(pair[0]),n,err:'',status:'range'};
    const next=step(y,pair), err=residual(pair,next);
    assert.ok(pair.every(q=>q[2]===0 && q[3]===0));
    const s=hypot(...next[0]);
    const status=err<=tol?'pass':s>1e6||s<1e-100?'range':n===limit?'budget':null;
    if(status) return {y,...coords(pair[0]),n,err,status};
    pair=next;
  }
}
function family(r){
  const a=r===t?t:r/tan(r), y=r/sin(r)*exp(-a), radius=sqrt(r*r-a*a);
  let err=0,p;
  for(const theta of lin(0,2*PI,8).slice(0,-1)){
    const b=radius*cos(theta), c=radius*sin(theta);
    p=scale(1/y,[a,a,b,c]);
    const q=scale(1/y,[a,-a,c,-b]); // -i B
    err=max(err,residual([p,q],step(y,[p,q])));
  }
  assert.ok(err<1e-13);
  return {y,r,...coords(p),err};
}

// Propagate the epsilon coefficient in exp(X+epsilon H), epsilon central, epsilon²=0.
// Right multiplication preserves the order of every insertion of H.
function taggedExp(x,h){
  let a=one,b=zero,p=a,q=b;
  for(let m=1;m<=32;m++){
    b=scale(1/m,add(mul(b,x),mul(a,h)));
    a=scale(1/m,mul(a,x));
    p=add(p,a); q=add(q,b);
  }
  return [p,q];
}
function tagStep(y,[p,h]){
  const L=scale(y,I);
  return taggedExp(mul(L,p),mul(L,h));
}
function probe(u){
  const y=height(u), p=scale(exp(u*tan(u)),[cos(u),sin(u),0,0]);
  const q=[p[0],-p[1],0,0];
  const err=residual([p,q],step(y,[p,q]));
  assert.ok(err<1e-13);
  const target=[(u/cos(u))**2,tan(u)**2];
  const gains=[];
  let mismatch=0,fd=0;
  for(const v of [one,I,J,K]){
    const [back,w]=tagStep(y,tagStep(-y,[p,v]));
    assert.ok(dist(back,p)<1e-13);
    mismatch=max(mismatch,dist(w,scale(target[gains.length>>1],v)));
    gains.push(hypot(...w));
    const shifted=h=>step(y,step(y,[add(p,scale(h,v)),q]))[0];
    const h=1e-5;
    fd=max(fd,dist(w,scale(.5/h,add(shifted(h),scale(-1,shifted(-h))))));
  }
  assert.ok(mismatch<1e-13 && fd<1e-8);
  return {u,y,planar:gains[0],transverse:gains[2],err,mismatch,fd};
}
assert.equal(dist(mul(I,J),K),0);
assert.equal(dist(mul(J,I),scale(-1,K)),0);
const circles=sorted([...lin(t,2*t,240),...lin(t,t+.02,200)]).map(family);
const marked=sorted([...lin(0,2*t,250),...lin(.5,.512,120),A,D,D-1e-8,D+1e-8,
  ...circles.filter(p=>p.y<=.512 && p.r>t).map(p=>p.y)]).map(cap);
const tags=sorted([...lin(0,1,200),d,t]).map(probe);
assert.ok(marked.find(p=>p.y===A).status==='pass');
assert.ok(abs(tags.find(p=>p.u===d).planar-1)<1e-14);
assert.ok(abs(tags.find(p=>p.u===t).transverse-1)<1e-14);
for(const [name,rows] of Object.entries({marked,circles,tags})){
  save(name+'.csv',[Object.keys(rows[0]),...rows.map(Object.values)].join('\n')+'\n');
}
console.log({A,D,d,counts:Object.fromEntries(['pass','range','budget'].map(s=>[s,marked.filter(p=>p.status===s).length])),
  familyMax:max(...circles.map(p=>p.err)),tagMax:max(...tags.map(p=>p.mismatch)),fdMax:max(...tags.map(p=>p.fd))});
console.table(marked.filter(p=>[A,D,D-1e-8,D+1e-8].includes(p.y)));
console.table(tags.filter(p=>[t,d].includes(p.u)));

// Vector figure. Each marker has a native SVG tooltip.
const ink='#172e43',muted='#526980',blue='#2059b2',orange='#bb491e',teal='#007765',purple='#763da2';
const parts=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 1080" width="1200" height="1080" role="img" aria-labelledby="title desc">',
  '<title id="title">The cap and the fixed circles</title>',
  '<desc id="desc">Three coordinates of P against Y with detail at the branch opening. The planar derivative reaches one before the transverse derivative as u increases.</desc>',
  '<rect width="1200" height="1080" fill="#f8fafc"/><g font-family="Segoe UI,DejaVu Sans,sans-serif">'];
const draw=s=>parts.push(s);
const f=x=>+x.toFixed(3);
function label(x,y,text,size=14,color=ink,weight=400,anchor='start'){
  draw(`<text x="${f(x)}" y="${y}" font-size="${size}" fill="${color}" font-weight="${weight}" text-anchor="${anchor}">${text}</text>`);
}
function line(x,y,X,Y,c,w=1,dash=''){
  draw(`<path d="M${f(x)} ${f(y)} L${f(X)} ${f(Y)}" fill="none" stroke="${c}" stroke-width="${w}" stroke-dasharray="${dash||'none'}"/>`);
}
function point(x,y,c,r,title,fill=c){
  draw(`<circle cx="${f(x)}" cy="${f(y)}" r="${r}" stroke="${c}" stroke-width="1.3" fill="${fill}"><title>${title}</title></circle>`);
}
function curve(rows,x,y,c){
  draw(`<path d="M${rows.map(p=>f(x(p))+' '+f(y(p))).join(' L')}" fill="none" stroke="${c}" stroke-width="2.7" stroke-linejoin="round"/>`);
}
label(48,48,'The cap and the fixed circles',32,ink,700);
label(48,79,'Left Hamilton product    F(P, Q) = (exp(iYQ), exp(−iYP))     •     ρ = √(Pⱼ² + Pₖ²)',17,muted);
for(const [x,c,name] of [[49,blue,'Cap (1, 1)   ·   residual ≤ 10⁻¹²'],[372,orange,'Explicit fixed family   ·   seeded directly'],[793,muted,'Cap unresolved   ·   ticks below ρ']]){
  line(x,112,x+24,112,c,3);
  label(x+34,117,name,15,c,600);
}
function frame(x0,y0,w,h,lo,hi,xt,yt,formatter){
  const x=v=>x0+w*(v-lo)/(hi-lo);
  const y=v=>y0+h*(1-(v-yt[0])/(yt.at(-1)-yt[0]));
  draw(`<rect x="${x0}" y="${y0}" width="${w}" height="${h}" fill="#fff"/>`);
  for(const v of xt){
    line(x(v),y0,x(v),y0+h,'#e5ebf1');
    if(formatter) label(x(v),y0+h+30,formatter(v),13,muted,400,'middle');
  }
  for(const v of yt){
    line(x0,y(v),x0+w,y(v),'#d4dfe9');
    label(x0-10,f(y(v)+5),String(v),13,muted,400,'end');
  }
  return [x,y];
}
for(const zoom of [false,true]){
  const left=zoom?683:108, w=465, lo=zoom?.504:0, hi=zoom?.512:2*t;
  const xt=zoom?[.504,.506,.508,.510,.512]:[0,.4,.8,1.2,2*t];
  label(left,164,zoom?'02    Opening and fold':'01    Full sampled range',20,ink,650);
  const fmt=v=>zoom?v.toFixed(3):v===2*t?'π/2':String(v);
  const inside=p=>p.y>=lo && p.y<=hi;
  for(const [k,key] of ['real','imag','rho'].entries()){
    const y0=211+141*k;
    const yt=zoom?[[1.3,1.4,1.5,1.6],[1,1.2,1.4,1.6],[0,.2,.4]][k]:[0,.8,1.6];
    const [x,y]=frame(left,y0,w,111,lo,hi,xt,yt,k===2?fmt:null);
    label(left-42,y0+60,['Re P','Imᵢ P','ρ'][k],16,ink,600,'end');
    if(zoom){
      for(const [a,c,title] of [[A,purple,'π/4  opening'],[D,teal,'d  fold']]){
        line(x(a),y0,x(a),y0+111,c,1.4,'4 4');
        if(!k) label(x(a),199,title,14,c,600,'middle');
      }
    }
    for(const [rows,c] of [[circles,orange],[marked,blue]]){
      const visible=rows.filter(p=>inside(p) && (!p.status||p.status==='pass'));
      assert.ok(visible.every(p=>p[key]>=yt[0]-1e-12 && p[key]<=yt.at(-1)+1e-12));
      curve(visible,p=>x(p.y),p=>y(p[key]),c);
      for(const p of visible.filter((p,i)=>i%4===0||i===visible.length-1)){
        const tip=(p.status?'cap, n='+p.n:'family, r='+p.r.toFixed(7))+
          ' • Y='+p.y.toFixed(10)+' • '+key+'='+p[key].toFixed(7)+' • residual '+p.err.toExponential(2);
        point(x(p.y),y(p[key]),c,zoom?2:1.35,tip);
      }
    }
    if(k===2) for(const p of marked.filter(p=>inside(p)&&p.status!=='pass')){
      line(x(p.y),y0+116,x(p.y),y0+123,muted,1);
    }
    if(k===2) label(left+w/2,661,'Y   ·   coupling',15,ink,600,'middle');
  }
}
line(48,689,1152,689,'#c2d2df');
label(48,729,'03    Two-step gain at a planar fixed pair',22,ink,650);
label(48,758,'Curves give the formulas. Rings show independent square-zero measurements.',15,muted);
const [x,y]=frame(108,800,575,190,.6,.9,[.6,.65,.7,.75,.8,.85,.9],[0,.5,1,1.5,2,2.5],v=>String(v));
line(108,y(1),683,y(1),ink,1.6,'6 5');
for(const [a,c,name,fn,key] of [[d,teal,'d',u=>(u/cos(u))**2,'planar'],[t,purple,'π/4',u=>tan(u)**2,'transverse']]){
  line(x(a),800,x(a),990,c,1.2,'4 4');
  label(x(a),791,name,15,c,600,'middle');
  curve(lin(.6,.9,200),x,u=>y(fn(u)),c);
  for(const p of tags.filter((p,i)=>p.u>=.6 && p.u<=.9 && (i%3===0||p.u===a))){
    point(x(p.u),y(p[key]),c,p.u===a?5:3,`u=${p.u} • Y=${p.y} • ${key}=${p[key]}`,'white');
  }
}
label(395,1050,'u   ·   planar phase (radians)',15,ink,600,'middle');
label(743,804,'Planar   (u / cos u)²',20,teal,650);
label(743,831,'Gain 1 at d ≈ 0.739085   •   Y ≈ 0.509864',16);
label(743,880,'Transverse   tan² u',20,purple,650);
label(743,907,'Gain 1 at π/4 ≈ 0.785398   •   Y ≈ 0.506420',16);
label(743,958,'Y turns back at d. The circles open on the',16,muted);
label(743,982,'returning branch. At that same Y the cap',16,muted);
label(743,1006,'reaches a different planar point.',16,muted);
draw('</g></svg>');
save('spire.svg',parts.join('\n')+'\n');
