/** Hamilton quaternion arithmetic and the exact ordered three-reading map. */
export const ZERO=[0,0,0,0];
export const I=[0,1,0,0],J=[0,0,1,0],K=[0,0,0,1];
export const add=(a,b)=>a.map((v,i)=>v+b[i]);
export const sub=(a,b)=>a.map((v,i)=>v-b[i]);
export const neg=a=>a.map(v=>-v);
export function multiply(a,b) {
 const [w,x,y,z]=a,[v,p,q,r]=b;
 return [w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v];
}
export const norm=a=>Math.hypot(...a);
export function threeReadings(a,b,c) {
 const x=multiply(a,I),y=multiply(b,J),z=multiply(c,K);
 return [add(add(x,y),z),add(x,y),add(x,z)];
}
export function undoThree([total,ab,ac]) {
 return [multiply(sub(add(ab,ac),total),neg(I)),
         multiply(sub(total,ac),neg(J)),
         multiply(sub(total,ab),neg(K))];
}
export function recoveryError(originals){
 const recovered=undoThree(threeReadings(...originals));
 return Math.max(...originals.flatMap((q,i)=>q.map((v,j)=>Math.abs(v-recovered[i][j]))));
}