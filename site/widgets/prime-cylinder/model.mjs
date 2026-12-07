/** Exact finite arithmetic for the discrimant -23 cubic X^3-X-1. */
export function primesThrough(limit) {
 const n=Math.floor(limit);
 if(n<2) return [];
 const sieve=new Uint8Array(n+1);
 const result=[];
 for(let p=2;p<=n;p++){
  if(sieve[p])continue;
  result.push(p);
  if(p*p<=n)for(let k=p*p;k<=n;k+=p)sieve[k]=1;
 }
 return result;
}
export function rootCountCubic(p) {
 if(!Number.isSafeInteger(p)||p<2)throw new RangeError('Prime must be >=2');
 let count=0;
 for(let x=0;x<p;x++)if((((x*x*x-x-1)%p)+p)%p===0)count++;
 return count;
}
export function classifyPrime(p) {
 if(p===23)return {prime:p,roots:null,kind:'ramified',coefficient:0};
 const roots=rootCountCubic(p);
 if(roots===3)return {prime:p,roots,kind:'split',coefficient:-2};
 if(roots===1)return {prime:p,roots,kind:'transposition',coefficient:0};
 if(roots===0)return {prime:p,roots,kind:'three-cycle',coefficient:1};
 throw new Error('Unexpected repeated-root count outside discriminant prime: '+p);
}
export function primeDataset(limit=1200) {
 return primesThrough(limit).map(classifyPrime);
}
/** Signed open-end prime-box weight S(x) = sum_(x/2 <= p < x) c_p log(p). */
export function primeBox(cutoff,records) {
 const included=records.filter(o=>o.prime>=cutoff/2 && o.prime<cutoff && o.kind!=='ramified');
 return {score:included.reduce((sum,o)=>sum+o.coefficient*Math.log(o.prime),0),
   split:included.filter(o=>o.kind==='split').length,
   cycles:included.filter(o=>o.kind==='three-cycle').length,
   transpositions:included.filter(o=>o.kind==='transposition').length,
   count:included.length};
}