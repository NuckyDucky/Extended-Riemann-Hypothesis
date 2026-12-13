// Integer enclosures for a single shell using binary range reduction.
// Use after late-search.cjs late.bin, with the same masks checked by the
// separate cubic program. All coefficients have the common factor 8 removed.
'use strict';
const fs=require('fs'),{createHash}=require('crypto'),assert=require('assert/strict');
const packed=fs.readFileSync(process.argv[2]||'late.bin'),m=13360686397;
const indexOf=p=>Math.floor((p-1)/12);
const read=k=>(packed[k>>>2]>>>((k&3)*2))&3;
assert(packed.length>indexOf(m)/4);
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


const bins=65536,Q=1n<<34n;
const bot=new Float64Array(2*bins),top=new Float64Array(2*bins),[l2,h2]=logRatio(2n,1n,32);
for(let j=0;j<bins;j++){
  let [lo,hi]=logRatio(BigInt(bins+j),BigInt(bins),26);
  for(let v of [0,1]){
    bot[v*bins+j]=Number((BigInt(32+v)*l2+lo)*Q/T);
    top[v*bins+j]=Number(ceilDiv((BigInt(32+v)*h2+hi)*Q,T));
  }
}
// p = t+r, t = 2^(b-16)*(65536+j). Then r/p <= log(p/t) <= r/t.
// All products below are exact integers smaller than 2^53, or BigInt.
let tl=0n,th=0n,fl=0n,fh=0n,dl=0n,dh=0n,nt=0,nf=0;
let largest=0n;
const loK=indexOf(Math.floor(m/2))+1,hiK=indexOf(m);
assert(12*(loK-1)+1<=m/2 && 12*loK+1>m/2 && 12*hiK+1===m);
function bounds(k,a){
 if(a===3)throw Error('overlap');
 let p=12*k+1,high=p>=2**33?1:0,w=high?131072:65536,t=Math.floor(p/w)*w;
 let j=t/w-bins+high*bins,n=(p-t)*2**34;
 let l=Math.floor(n/p),u=Math.ceil(n/t);
 if(j<0||j>=bins*2||l*p>n||u*t<n||u*t>=2**53||l*p>=2**53)throw Error('invalid quotient');
 let L=BigInt(bot[j]+l),H=BigInt(top[j]+u);
 return [L,H];
}
for(let k=loK;k<=hiK;++k){
 let a=read(k);if(!a)continue;
 let [L,H]=bounds(k,a);
 if(a===1){nf++;fl+=L;fh+=H;L*=2n;H*=2n}
 else{nt++;tl+=L;th+=H}
 dl+=L*L;dh+=H*H;if(H>largest)largest=H;
}
let sl=tl-2n*fh,sh=th-2n*fl;
assert(sl>0n&&dl>0n&&sh>=sl);
assert(sl>=257068n*Q&&dh<=38416436000n*Q*Q&&largest<=47n*Q);
const ratio=[1000000n*sl*sl/dh,ceilDiv(1000000n*sh*sh,dl)];
assert(sl*sl*1000n>1271n*dh);
// direct bound on one 246-wide cluster of contributing primes
let shortened=sl-21n*largest;
assert(shortened>0n);
let result={m,maskSHA256:createHash('sha256').update(packed).digest('hex'),loK,hiK,nt,nf,countExcess:nt-2*nf,scale:Q.toString(),turnLog:[tl,th],fixedLog:[fl,fh],Sdiv8:[sl,sh],Ddiv64:[dl,dh],ratioMillionths:ratio,ratioLowerWithout21:shortened*shortened*1000000n/dh,largestWeightDiv8AtMost:largest,
 ratioLowerWithout42:(sl-42n*largest)**2n*1000000n/dh};
// Check the two adjacent states independently of peak selection.
// Given a fixed set, remove the same interval endpoints that entered.
// The bound is thus an interval for the current sum alone.
function expand(sign){
 let u=hiK+(sign===1?1:0),v=loK-(sign===1?0:1),a=sl,b=sh,c=dl,d=dh;
 let last=m,newest,nearby=[],samples=[],events=0,goal=1271n;
 for(;;){
   while(!read(u))u+=sign;while(!read(v))v+=sign;
   let high=12*u+1,low=24*v+2,top=sign===1?high<low:high>low;
   let k=top?u:v,cut=(top?high:low)-(sign===1?0:1);
   assert(cut>2**33&&cut<2**34&&Math.abs(cut-m)<1e9);
   let f=read(k),[l,h]=bounds(k,f),delta=BigInt((top?1:-1)*sign);
   if(f===1){l*=2n;h*=2n;}
   a+=delta*(f===1?-h:l);b+=delta*(f===1?-l:h);
   c+=delta*l*l;d+=delta*h*h;
   if(top)u+=sign;else v+=sign;
   events++;assert(a>0n&&c>0n);
   const over=1000n*a*a>goal*d,under=1000n*b*b<goal*c;
   if(events<=3||!over||Math.abs(cut-last)>=100000){
     newest={cut,changedPrime:12*k+1,edge:top?'upper':'lower',kind:f===1?'fixed':'turn',
          lo:Number(1000000n*a*a/d)/1e6,hi:Number(ceilDiv(1000000n*b*b,c))/1e6};
     if(events<=3)nearby.push(newest);
     samples.push([cut,newest.lo,newest.hi]);last=cut;
   }
   if(!over)return {events,nearby,insideEdge:cut-sign,outside:newest,strictOutside:under,samples};
 }
}
result.before=expand(-1);result.after=expand(1);
result.runLength=result.after.insideEdge-result.before.insideEdge+1;
let bound=0n;
while(sl-(bound+1n)*largest>0n&&1000n*(sl-(bound+1n)*largest)**2n>1271n*dh)bound++;
result.removalGuarantee=bound;
assert(sl>750n*largest);result.lowerAfter750=(sl-750n*largest)**2n*1000000n/dh;
assert(result.before.strictOutside && result.after.strictOutside);
assert.equal(result.before.insideEdge,13322851466);
assert.equal(result.after.insideEdge,13420852705);
assert.equal(result.runLength,98001240);
assert.equal(result.ratioMillionths[0],1720203n);
assert.equal(result.ratioMillionths[1],1720204n);
assert.equal(result.maskSHA256,'9902535793d569eb65914b8b1b82e87852febda9c794ccac42899fa0fc6714cb');
assert(result.removalGuarantee>=750n);
console.log(JSON.stringify(result,(k,v)=>typeof v==='bigint'?v.toString():v,2));
