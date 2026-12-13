// Floating-point diagnostics. The separate interval enclosure certifies
// the selected shell. Times count integer cutoffs, including long plateaus.
'use strict';
const fs=require('fs'),mask=fs.readFileSync(process.argv[2]||'late.bin'),m=13360686397,last=2**34-1;
const label=k=>(mask[k>>>2]>>>((k&3)*2))&3;
const event=(p,k,a)=>({p,kind:a===1?'fixed':'turn',label:a===1?-2:1});
let bins=Array.from({length:8},(_,i)=>({first:Math.floor(m*(8+i)/16)+1,last:Math.floor(m*(9+i)/16),turn:0,fixed:0,count:0,s:0,d:0}));
let full=0,sq=0,nt=0,nf=0,queue=[],start=0,cluster=0,clusterAt=null,bestBalance=0,bestAt=null;
for(let k=Math.floor((m/2-1)/12)+1;k<=Math.floor((m-1)/12);k++){
 let a=label(k);if(!a)continue;
 const p=k*12+1,w=a===1?-2:1,wt=w*Math.log(p);
 let ix=Math.floor(p*16/m)-8;if(p===m)ix=7;
 let b=bins[ix];b.turn+=a===2;b.fixed+=a===1;b.count+=w;b.s+=wt;b.d+=wt*wt;
 nt+=a===2;nf+=a===1;full+=wt;sq+=wt*wt;
 while(start<queue.length&&p-queue[start]>246)start++;
 queue.push(p);
 if(queue.length-start>cluster){cluster=queue.length-start;clusterAt=queue.slice(start)}
 if(start>=100){queue=queue.slice(start);start=0}
}
let vals=[0,1,12,246,1000,10000,100000,1000000,1e7,5e7,1e8,2e8,5e8,1e9,2e9];
function walk(sign){
 let turn=nt,fixed=nf,s=full,d=sq,u=Math.floor((m-1)/12)+(sign===1?1:0);
 let v=Math.floor((m-2)/24)+(sign===1?1:0),rows=[],j=0,steps=0;
 let checks=[1.72,1.70,1.6,1.5,1.271,1,0.5],hits={},neighbors=[];
 let count=[0,0,0,0];
 const record=()=>({ratio:Math.max(s,0)**2/d,S:s,D:d,turn,fixed,excess:turn-2*fixed,events:count.slice()});
 while(j<vals.length){
   while(!label(u))u+=sign;while(!label(v))v+=sign;
   let hi=12*u+1,lo=24*v+2,top=sign===1?hi<lo:hi>lo;
   let k=top?u:v,p=12*k+1,a=label(k),cut=(top?hi:lo)-(sign===1?0:1);
   while(j<vals.length&&Math.abs(cut-m)>vals[j])rows.push({m:m+sign*vals[j++],...record()});
   if(j>=vals.length)break;
   let factor=(top?1:-1)*sign,wt=(a===1?-2:1)*Math.log(p);
   s+=factor*wt;d+=factor*wt*wt;turn+=factor*(a===2);fixed+=factor*(a===1);
   count[(top?0:2)+(a===1?1:0)]++;
   if(neighbors.length<6)neighbors.push({cut,top,...event(p,k,a),...record()});
   if(checks.length&&Math.max(s,0)**2/d<=checks[0]){while(checks.length&&Math.max(s,0)**2/d<=checks[0])hits[checks.shift()]={cut,...record()}}
   if(top)u+=sign;else v+=sign;steps++
 }
 return {rows,hits,neighbors,steps}
}
const before=walk(-1),after=walk(1);
const out={m,nt,nf,count:nt-2*nf,unitRatio:(nt-2*nf)**2/(nt+4*nf),full,sq,ratio:full**2/sq,cluster,clusterAt,bins,before,after};
console.log(JSON.stringify(out,null,2));
