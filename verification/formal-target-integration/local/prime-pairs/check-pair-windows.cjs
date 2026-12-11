// node check-pair-windows.cjs PATH-TO-SCAN.tsv [OUTPUT.json]
// Numerical audit of the historical degree-24 prime labels, separate from Lean.
// All logarithms and integration bounds use directed integer arithmetic.
// The scan hash fixes the input. This script does not certify the splitting oracle.
'use strict';
const fs = require('node:fs');
const {createHash} = require('node:crypto');
const assert = require('node:assert/strict');
const input = fs.readFileSync(process.argv[2]);
const digest = createHash('sha256').update(input).digest('hex');
assert.equal(digest,'a8594c30c06beb27e29d3bf64fcb073a983572dc5801294589718e30f77c6255');
const text = input.toString('ascii');
assert.equal(text.trim().split('\n').at(-1).trim(), 'end\t254803968\t13927652\t210');
const T = 10n**22n, W = 10n**15n, R = 10n**14n;
const floorDiv = (n,d) => n>=0n ? n/d : -((-n+d-1n)/d);
const ceilDiv = (n,d) => -floorDiv(-n,d);
const min = (a,b) => a<b?a:b;
const max = (a,b) => a>b?a:b;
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
const g=1024;
const grid = Array.from({length:g+1},(_,i)=>logRatio(BigInt(g+i),BigInt(g),24));
const two=grid[g];
function logP(n){
  const k=31-Math.clz32(n);
  assert(k>=10 && n<2**31);
  const b=2**(k-10);
  const q=Math.floor(n/b);
  const h=grid[q-g], r=logRatio(BigInt(n),BigInt(q*b),3);
  return [(BigInt(k)*two[0]+h[0]+r[0])/(T/W),
          ceilDiv(BigInt(k)*two[1]+h[1]+r[1],T/W)];
}
const count=1737381;
const p=new Int32Array(count+1);
const lo=new BigInt64Array(count), hi=new BigInt64Array(count);
let i=0;
for (const [,pp,cc] of text.matchAll(/^field\t(\d+)\t(-?\d+)\r?$/gm)){
  const n=Number(pp), c=BigInt(cc);
  assert(i<count && n%12===1 && n>=2**18 && (c===8n || c===-16n) && (!i || p[i-1]<n));
  p[i]=n;
  let [l,h]=logP(n);
  const a=min(c*l,c*h), b=max(c*l,c*h);
  assert(a*b>0n && a>-(2n**63n) && b<2n**63n);
  lo[i]=a; hi[i]=b;
  i++;
}
assert.equal(i,count);
p[count]=2147483647;
function square(l,h){
  return [l<=0n && h>=0n ? 0n : min(l*l,h*h),max(l*l,h*h)];
}
function product(l,h,u,v){
  const a=l*u,b=l*v,c=h*u,d=h*v;
  return [min(min(a,b),min(c,d)),max(max(a,b),max(c,d))];
}
function show(n) {
  const a=n<0n?-n:n;
  return (n<0n?'-':'')+(a/R).toString()+'.'+(a%R).toString().padStart(14,'0');
}
const interval=(a,b)=>[show(a),show(b)];
function scan(t){
  const X=t**4,Y=t**5,H=t;
  assert(X/2>=2**18 && Y<=254803968);
  let left=0,right=0,x=X,events=0;
  let strongest=0n, where=0, eligible=0;
  while (2*p[left]<=X)left++;
  right=left;
  let sl=0n,sh=0n,dl=0n,dh=0n,nl=0n,nh=0n;
  let El=0n,Eh=0n,Dl=0n,Dh=0n,Nl=0n,Nh=0n;
  // Maintain exact sums of the endpoints of all active term intervals.
  // On removal, subtract the same lower endpoint from the lower sum.
  function update(index,sign){
    const l=lo[index],h=hi[index];
    const [a,b]=square(l,h);
    sl+=sign*l;sh+=sign*h;dl+=sign*a;dh+=sign*b;
    nl+=sign*a;nh+=sign*b;
    const step=sign===1n?-1:1;
    for(let j=index+step;j>=left && j<right && Math.abs(p[j]-p[index])<=H;j+=step) {
      const [u,v]=product(l,h,lo[j],hi[j]);
      nl+=sign*2n*u;nh+=sign*2n*v;
    }
  }
  while(x<Y){
    while(2*p[left]<=x && left<right){update(left,-1n);left++;}
    while(p[right]<=x){update(right,1n);right++;}
    const y=Math.min(Y,p[right],2*p[left]);
    assert(y>x && sl<=sh && nl<=nh);
    // On [x,y) the integral of dx / x^2 is exactly (y-x)/(x*y).
    const dx=BigInt(y-x), den=BigInt(x)*BigInt(y)*(W*W/R);
    const [a,b]=square(sl,sh);
    // This certifies every active state. If S might be positive, bound
    // S^2/diagonal and the sign of the radicand in SignedPrimePairPeaks.
    if(sh>0n){
      assert(dl>0n);
      const ratio=ceilDiv(sh*sh*R,dl);
      if(ratio>strongest){ strongest=ratio;where=x; }
      if(b-nl>2n*(2n*BigInt(H)+1n)*dl)eligible++;
    }
    El+=floorDiv(a*dx,den);Eh+=ceilDiv(b*dx,den);
    Dl+=floorDiv(dl*dx,den);Dh+=ceilDiv(dh*dx,den);
    Nl+=floorDiv(nl*dx,den);Nh+=ceilDiv(nh*dx,den);
    x=y;events++;
  }
  console.error("Peak audit t="+t+" states="+events+" possiblePeaks="+eligible+
    " max(S_+^2 / diagonal) <= "+show(strongest)+" at upper-bound cutoff "+where);
  assert.equal(eligible,0);
  // With the exact diagonal at H=0, this excludes every H simultaneously.
  assert(strongest<2n*R);
  assert(El<=Eh && Dl<=Dh && Nl<=Nh && Eh<Nl);
  // The Lean scaled area bound with scale 6 is 3 log t + E/6.
  // Integer certificate for 3 log t + E/6 < t.
  const [,logT]=logRatio(BigInt(t),32n,24);
  const upper=ceilDiv(3n*(5n*two[1]+logT)*R,T)+ceilDiv(Eh,6n);
  assert(upper<BigInt(t)*R);
  return {t,X,Y,H,events,energy:interval(El,Eh),diagonal:interval(Dl,Dh),
    nearIncludingDiagonal:interval(Nl,Nh),distinctPairs:interval(El-Dh,Eh-Dl),
    distantPairs:interval(El-Nh,Eh-Nl),scaledAreaUpper:show(upper),allowance:t};
}
const result={scanSHA256:digest,source:'scan_late_cylinder.cpp, degree 24 against degree 8',
  scope:'Finite arithmetic on archived labels. No assertion of cofinality or independent certification of the labels.',
  logWindowWidthRatio:'1/4',epsilon:'1/4',intervals:'Inclusive endpoints. All products count ordered pairs.',
  weights:'8 log p or -16 log p on the retained primes',windows:[32,36,40,48].map(scan)};
const out=JSON.stringify(result,null,2)+'\n';
if(process.argv[3])fs.writeFileSync(process.argv[3],out);else process.stdout.write(out);
