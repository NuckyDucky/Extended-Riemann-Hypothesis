#!/usr/bin/env node
import assert from 'node:assert/strict';
const p4=h=>4n**BigInt(h),sum=xs=>xs.reduce((a,b)=>a+b,0n);
const port=(b,c)=>p4(Math.min(b.h,c?b.u:b.v));
const load=(t,c)=>t.reduce((s,b,i)=>s*port(b,c[i]),1n);
const mass=t=>t.reduce((s,b)=>s*(port(b,0)+port(b,1)),1n);
const bad=t=>t.reduce((s,b)=>s+Number(b.u<b.h)+Number(b.v<b.h),0);
const cutLoad=(ts,c)=>sum(ts.map(t=>load(t,c)));
function choose(ts,m){
  const c=[];
  for(let i=0;i<m;i++){
    const future=d=>sum(ts.map(t=>t.reduce((s,b,k)=>s*(k<d.length?port(b,d[k]):port(b,0)+port(b,1)),1n)));
    c.push(future([...c,0])<=future([...c,1])?0:1);
  }
  assert(cutLoad(ts,c)*2n**BigInt(m)<=sum(ts.map(mass)));
  return c;
}
let seed=0x5e7c2026;
function rng(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;seed>>>=0;return seed%n;}
function makeTerm(hs){
  const t=hs.map(h=>({h,u:0,v:0}));
  const w=hs.reduce((a,b)=>a+b,0);
  for(let i=0;i<w;i++){const b=t[rng(t.length)];if(rng(2))b.u++;else b.v++;}
  return t;
}
function budget(t,B){
  const w=t.reduce((s,b)=>s+b.h,0),k=bad(t);
  assert(t.every(b=>b.h<=B));
  assert(t.reduce((s,b)=>s+b.u+b.v,0)<=w);
  assert(k*B>=w);
  assert(8n**BigInt(k)*mass(t)<=5n**BigInt(k)*2n**BigInt(t.length)*p4(w));
}
function exhaustive(ts,m){
  let total=0n,lowest=null;
  for(let x=0;x<2**m;x++){
    const c=Array.from({length:m},(_,i)=>(x>>i)&1),z=cutLoad(ts,c);
    total+=z;lowest=lowest===null||z<lowest?z:lowest;
  }
  assert.equal(total,sum(ts.map(mass)));return lowest;
}
function digits(x,base,m){
  const ds=[];for(let i=0;i<m;i++){ds.push(x%base);x=Math.floor(x/base);}return ds;
}
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function norm(row,rel){
  let g=0n;for(const x of row)g=gcd(g,x);for(const x of rel.values())g=gcd(g,x);
  if(g>1n){row=row.map(x=>x/g);rel=new Map([...rel].map(([k,v])=>[k,v/g]));}
  return [row,rel];
}
function kernelRow(W){
  const basis=new Map();
  for(let i=0;i<W.length;i++){
    let row=W[i].map(BigInt),rel=new Map([[i,1n]]);
    for(let j=0;j<row.length;j++){
      if(row[j]===0n)continue;
      if(!basis.has(j)){basis.set(j,[row,rel]);break;}
      const [r,s]=basis.get(j),a=r[j],b=row[j];
      row=row.map((v,k)=>a*v-b*r[k]);
      const nr=new Map([...rel].map(([k,v])=>[k,a*v]));
      for(const [k,v] of s)nr.set(k,(nr.get(k)||0n)-b*v);
      rel=new Map([...nr].filter(([,v])=>v!==0n));
      [row,rel]=norm(row,rel);
    }
    if(row.every(x=>x===0n)){
      assert(rel.size>0);
      for(let j=0;j<W[0].length;j++)assert.equal(sum([...rel].map(([k,v])=>v*BigInt(W[k][j]))),0n);
      return rel;
    }
  }
  throw Error('no integer kernel');
}
function face(n,U,V){return Array.from({length:n},()=>Array.from({length:U},()=>Array.from({length:V},()=>rng(3)-1)));}
function local(b){
  const n=2**b.h,U=2**b.u,V=2**b.v;
  const A=face(n,U,V),B=face(n,U,V),C=face(n,U,V),D=face(n,U,V);
  function T(a,b,c,d){
    let s=0;
    for(let i=0;i<U;i++)for(let j=0;j<U;j++)for(let x=0;x<V;x++)for(let y=0;y<V;y++)
      s+=A[a][i][y]*B[b][i][x]*C[c][j][x]*D[d][j][y];
    return s;
  }
  function factor(cut){
    const r=n*n,P=cut?U*U:V*V,L=[],R=[];
    for(let z=0;z<r;z++){
      const a=Math.floor(z/n),b=z%n;
      if(P>r){
        L.push(Array.from({length:r},(_,i)=>Number(i===z)));
        R.push(Array.from({length:r},(_,i)=>{
          const c=Math.floor(i/n),d=i%n;return cut?T(c,b,a,d):T(c,d,a,b);
        }));
      }else{
        const l=[],q=[];
        for(let k=0;k<P;k++){
          const x=Math.floor(k/(cut?U:V)),y=k%(cut?U:V);let p=0,t=0;
          if(cut){for(let v=0;v<V;v++){p+=A[a][x][v]*D[b][y][v];t+=C[a][y][v]*B[b][x][v];}}
          else{for(let u=0;u<U;u++){p+=A[a][u][y]*B[b][u][x];t+=C[a][u][x]*D[b][u][y];}}
          l.push(p);q.push(t);
        }
        L.push(l);R.push(q);
      }
    }
    for(let x=0;x<r;x++)for(let y=0;y<r;y++){
      const a=Math.floor(x/n),b=x%n,c=Math.floor(y/n),d=y%n;
      assert.equal(L[x].reduce((s,v,k)=>s+v*R[y][k],0),cut?T(a,d,c,b):T(a,b,c,d));
    }
    return {L,R,T,n};
  }
  return {factor};
}
const kronRows=rows=>rows.reduce((a,b)=>a.flatMap(x=>b.map(y=>BigInt(x)*BigInt(y))),[1n]);
function certificate(ts){
  const m=ts[0].length,h=ts[0][0].h,base=4**h,n=2**h,S=base**m;
  assert(ts.every(t=>t.every(b=>b.h===h)));
  const c=choose(ts,m),fs=ts.map(t=>t.map((b,i)=>local(b).factor(c[i])));
  const W=Array.from({length:S},(_,z)=>{const x=digits(z,base,m);return fs.flatMap(t=>kronRows(t.map((f,i)=>f.L[x[i]])));});
  assert(W[0].length*2<=S);
  const f=kernelRow(W),q=[...f.keys()][0],qd=digits(q,base,m);
  let max=0n,l1=0n;for(const v of f.values()){const a=abs(v);if(a>max)max=a;l1+=a;}
  for(const t of fs){
    let s=0n;
    for(const [z,v] of f){
      const zd=digits(z,base,m);let val=1n;
      for(let i=0;i<m;i++){
        const a=Math.floor(zd[i]/n),b=zd[i]%n,x=Math.floor(qd[i]/n),y=qd[i]%n;
        val*=BigInt(c[i]?t[i].T(a,y,x,b):t[i].T(a,b,x,y));
      }
      s+=v*val;
    }
    assert.equal(s,0n);
  }
  assert(f.get(q)!==0n);
  assert(max<=(2n**BigInt(h*m))**6n);
  return {w:h*m,terms:ts.length,cut:c,common0:String(cutLoad(ts,Array(m).fill(0))),
    common1:String(cutLoad(ts,Array(m).fill(1))),ports:W[0].length,support:f.size,
    max:String(max),l1:String(l1),target:String(f.get(q)),column:q,
    witness:[...f].map(([z,v])=>[z,String(v)])};
}
function run(){
  let random=0,exhausted=0,over=0;
  for(let B=1;B<=5;B++)for(let m=2;m<=9;m++)for(let trial=0;trial<20;trial++){
    const hs=Array.from({length:m},()=>1+rng(B));
    const ts=Array.from({length:2+rng(14)},()=>makeTerm(hs));
    ts.forEach(t=>{budget(t,B);if(t.some(b=>b.u+b.v>b.h))over++;});
    const c=choose(ts,m);
    if(m<=7){assert(exhaustive(ts,m)<=cutLoad(ts,c));exhausted++;}
    random++;
  }
  const examples=[];
  for(let trial=0;trial<12;trial++){
    const h=2,m=2;
    const a=Array.from({length:m},()=>({h,u:0,v:h})),b=Array.from({length:m},()=>({h,u:h,v:0}));
    const t=[a,b];if(trial%2)t.push([{h,u:0,v:3},{h,u:1,v:0}]);
    examples.push(certificate(t));
  }
  for(let trial=0;trial<4;trial++){
    const h=1,m=6;
    examples.push(certificate([Array.from({length:m},()=>({h,u:0,v:1})),Array.from({length:m},()=>({h,u:1,v:0}))]));
  }
  const large=[];
  for(const w of [32,64,128]){
    const B=2,hs=Array(w/B).fill(B),r=128;
    const ts=Array.from({length:r},()=>makeTerm(hs)),c=choose(ts,hs.length),z=cutLoad(ts,c);
    assert(2n*z<=p4(w));large.push({w,terms:r,ports:String(z),dimension:String(p4(w))});
  }
  return {random_profiles:random,exhaustive_cut_sums:exhausted,overallocated_terms:over,examples,large};
}
console.log(JSON.stringify(run(),null,2));
