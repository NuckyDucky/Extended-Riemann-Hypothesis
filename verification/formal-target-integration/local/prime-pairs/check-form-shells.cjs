// Run with Node.js. This program checks the two quadratic forms only.
// No input files. Prime events occur at p and 2p. Reported ratios are
// rounded up to thousandths from integer interval endpoints.
'use strict';
function checkFormShells(limit=2147483647) {
const assert = test => {if(!test) throw Error('certificate failed')};
assert(Number.isSafeInteger(limit) && limit>=254803968 && limit<=2147483647);
const T = 10n**22n;
const floorDiv = (n,d) => n>=0n ? n/d : -((-n+d-1n)/d);
const ceilDiv = (n,d) => -floorDiv(-n,d);
// 2 atanh(z) with z=(n-d)/(n+d). For 0<=z<=1/3, the tail
// starting at odd j is at most 2*z^j/(j*(1-z^2)) <= 3*z^j/j.
function logRatio(n,d,terms){
  assert(d>0n && d<=n && n<=2n*d);
  const zl=T*(n-d)/(n+d), zh=ceilDiv(T*(n-d),n+d);
  const sl=zl*zl/T, sh=ceilDiv(zh*zh,T);
  let lo=0n,hi=0n,l=zl,h=zh;
  for(let i=0;i<terms;i++){
    const j=BigInt(2*i+1);
    lo+=2n*l/j;hi+=ceilDiv(2n*h,j);
    l=l*sl/T;h=ceilDiv(h*sh,T);
  }
  return [lo,hi+ceilDiv(3n*h,BigInt(2*terms+1))];
}

const bins=65536, Q=1n<<20n;
const bot=new Int32Array(bins+1), top=new Int32Array(bins+1);
for(let j=0;j<=bins;j++){
  const [l,h]=logRatio(BigInt(bins+j),BigInt(bins),24);
  bot[j]=Number(l*Q/T);
  top[j]=Number(ceilDiv(h*Q,T));
}
// A bit for each form in the progression n=12k+1. Enumerate
// 4A n = u^2 + 23 y^2 with u congruent to plus or minus y mod 2A.
const n=Math.floor((limit-1)/12), packed=new Uint8Array(Math.floor(n/4)+1);
for(let A=1;A<=2;A++){
  const mod=48*A;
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
for(let d=5;d*d<=limit;d+=2){
  if(d%3===0)continue;
  for(let k=(d*d-1)/12;k<=n;k+=d)packed[k>>>2]&=~(3<<((k&3)*2));
}
const starts=[46,1048576,254803968], result=starts.map((first,j)=>({
  first,last:(starts[j+1]??(limit+1))-1,states:0,upperThousandths:0,at:null}));
let sh=0,dl=0,next=0,principal=0,other=0;
function check(m){
  const row=result[m>=starts[2]?2:m>=starts[1]?1:0];
  row.states++;
  assert(dl>=0 && Number.isSafeInteger(dl) && Number.isSafeInteger(sh));
  if(sh<=0)return;
  assert(dl>0);
  const upper=Number(ceilDiv(1000n*BigInt(sh)**2n,BigInt(dl)<<30n));
  if(upper>row.upperThousandths){row.upperThousandths=upper;row.at=m;}
}
function until(cut){
  while(next<starts.length && starts[next]<cut)check(starts[next++]);
  if(next<starts.length && starts[next]===cut)next++;
}
function step(k,sign,cut){
  const a=(packed[k>>>2]>>>((k&3)*2))&3;
  if(!a || cut>limit)return;
  assert(a!==3);
  const p=12*k+1;
  if(sign===1){if(a===1)principal++;else other++;}
  until(cut);
  const b=31-Math.clz32(p), j=Math.floor(p*2**(16-b))-bins;
  const low=b*bot[bins]+bot[j],high=b*top[bins]+top[j+1];
  // Scale log weights by 2^20 and the diagonal by 2^10.
  // The common factor 8 cancels. Subtract the same endpoints on exit.
  const v=a===1?2*low:low;
  assert(j>=0 && j<bins && Number.isSafeInteger(v*v));
  sh+=sign*(a===1?-2*low:high);
  dl+=sign*Math.floor(v*v/2**30);
  if(cut>=46)check(cut);
}
for(let k=1;k<=n;k++){
  step(k,1,12*k+1);
  if(k%2===0)step(k/2,-1,12*k+2);
}
until(limit+1);
return {limit,principal,other,result};
}
const report=checkFormShells();
console.log(JSON.stringify(report,null,2));
if(report.result.some(row=>row.upperThousandths>=7000))throw Error("Ratio at least seven cannot be excluded");
