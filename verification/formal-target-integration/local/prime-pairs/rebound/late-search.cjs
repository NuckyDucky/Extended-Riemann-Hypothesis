// Exploratory search for a late spike. An independent integer enclosure is required for any witness.
'use strict';
const fs=require("node:fs");
const limit=2**34-1;
const start=Date.now();
const tick=s=>console.error(s,Math.round((Date.now()-start)/1000)+'s');
const assert = t=>{if(!t)throw Error('scan invariant')};
// A bit for each form in the progression n=12k+1. Enumerate
// 4A n = u^2 + 23 y^2 with u congruent to plus or minus y mod 2A.
const n=Math.floor((limit-1)/12), packed=new Uint8Array(Math.floor(n/4)+1);
for(let A=1;A<=2;A++){
  const mod=48*A;
  tick("form "+A);
  for(let y=0,c=0;c<=4*A*limit;++y,c=23*y*y){
    for(let first=y%2;first<mod;first+=2){
      if(((first-y)%(2*A)&&(first+y)%(2*A))||(first*first+c)%mod!==4*A)continue;
      for(let u=first;u*u+c<=4*A*limit;u+=mod){
        const k=Math.floor((u*u+c)/mod);
        packed[k>>>2]|=A<<((k&3)*2);
      }
    }
  }
}
// For each candidate divisor coprime to 6, d^2 is 1 modulo 12.
tick("sieve");
const comp=new Uint8Array(Math.floor(Math.sqrt(limit))+1);
for(let d=5;d*d<=limit;d+=2){
  if(d%3===0 || comp[d])continue;
  for(let j=d*d;j<comp.length;j+=d)comp[j]=1;
  for(let k=(d*d-1)/12;k<=n;k+=d)packed[k>>>2]&=~(3<<((k&3)*2));
}

tick("write masks");
if(process.argv[2])fs.writeFileSync(process.argv[2],packed);
let sums=[0,0,0,0,0,0],best=sums.slice(),peak=sums.slice(),states=sums.slice(),sh=0,dl=0,next=0;
const starts=[46,1048576,254803968,2**31,2**32,2**33];let ix=-1;
function check(m){let r=sh>0?sh*sh/dl:0;states[ix]++;if(r>best[ix]){best[ix]=r;peak[ix]=m}}
function step(k,a,sign,cut){
  if(!a||cut>limit)return;
  assert(a!==3);
  while(next<starts.length&&starts[next]<=cut){
    ix=next++;tick('enter '+starts[ix]+' previous '+best[ix-1]+' at '+peak[ix-1]);
    if(cut>starts[ix])check(starts[ix])
  }
  let p=12*k+1, w=(a===1?-2:1)*Math.log(p);
  sh+=sign*w;dl+=sign*w*w;
  if(ix>=0)check(cut)
}
for(let k=1;k<=n;k++){
 let a=(packed[k>>>2]>>>((k&3)*2))&3;
 if(a)step(k,a,1,12*k+1);
 if(k%2===0){let h=k>>>1;let f=(packed[h>>>2]>>>((h&3)*2))&3;if(f)step(h,f,-1,12*k+2)}
}
tick("complete");console.log(JSON.stringify({limit,starts,peak,best,states},null,2));
