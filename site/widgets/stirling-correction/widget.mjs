import {exactLogRemainder,firstOrder,dyadicRemainder} from './model.mjs';
const cache=new Map();
function point(n){if(!cache.has(n)){cache.set(n,{n,direct:exactLogRemainder(n),dyadic:dyadicRemainder(n),first:firstOrder(n)});}return cache.get(n);}
const nEl=document.querySelector('#n'),maxEl=document.querySelector('#max-n'),scaleEl=document.querySelector('#scale'),canvas=document.querySelector('#remainder-plot'),ctx=canvas.getContext('2d'),tooltip=document.querySelector('#tooltip');
let last=[];
const fmt=x=>x.toExponential(8);
function update(){
 const n=+nEl.value,maxN=+maxEl.value;document.querySelector('#n-out').textContent=String(n);
 document.querySelector('#max-n-out').textContent=String(maxN);
 const current=point(n);
 document.querySelector('#direct').textContent=fmt(current.direct);
 document.querySelector('#dyadic').textContent=fmt(current.dyadic.value);
 document.querySelector('#difference').textContent=fmt(Math.abs(current.direct-current.dyadic.value));
 document.querySelector('#bound').textContent='≤ '+fmt(current.dyadic.tailUpperBound)+' (series truncation only)';
 draw();
}
function draw(){
 const rect=canvas.getBoundingClientRect(),w=Math.max(320,rect.width),h=Math.max(350,rect.height),dpr=Math.min(devicePixelRatio||1,2);
 if(canvas.width!==Math.round(w*dpr)||canvas.height!==Math.round(h*dpr)){canvas.width=Math.round(w*dpr);canvas.height=Math.round(h*dpr);}
 ctx.setTransform(dpr,0,0,dpr,0,0);ctx.clearRect(0,0,w,h);ctx.fillStyle='#07101a';ctx.fillRect(0,0,w,h);
 const left=64,right=w-24,top=32,bottom=h-45,maxN=+maxEl.value,log=scaleEl.value==='log';
 const valueY=v=>log?Math.log10(Math.max(1e-7,v)):v;
 const all=Array.from({length:maxN},(_,i)=>point(i+1)),max=valueY(point(1).first)*1.08;
 const min=log?-4.5:0;
 const x=n=>left+(right-left)*(n-1)/(maxN-1);
 const y=v=>bottom-(valueY(v)-min)/(max-min)*(bottom-top);
 ctx.strokeStyle='#58728b33';ctx.font='11px ui-monospace, monospace';
 ctx.fillStyle='#9daec3';
 for(let i=0;i<=5;i++){const yy=top+(bottom-top)*i/5;ctx.beginPath();ctx.moveTo(left,yy);ctx.lineTo(right,yy);ctx.stroke();const val=min+(max-min)*(1-i/5);ctx.fillText(log?'10^'+val.toFixed(1):val.toFixed(3),7,yy+4);}
 for(let i=0;i<=5;i++){const xx=left+(right-left)*i/5;ctx.beginPath();ctx.moveTo(xx,top);ctx.lineTo(xx,bottom);ctx.stroke();ctx.fillText(String(Math.round(1+(maxN-1)*i/5)),xx-5,h-18);}
 for(const [key,color] of [['first','#ffd376'],['dyadic','#ff63ce'],['direct','#4df4ff']]){
  ctx.beginPath();ctx.lineWidth=key==='direct'?2.5:1.7;ctx.strokeStyle=color;ctx.shadowBlur=key==='direct'?9:4;ctx.shadowColor=color;
  all.forEach((row,i)=>{const val=key==='dyadic'?row.dyadic.value:row[key];const px=x(row.n),py=y(val);if(i===0)ctx.moveTo(px,py);else ctx.lineTo(px,py);});
  ctx.stroke();ctx.shadowBlur=0;
 }
 const selected=point(Math.min(+nEl.value,maxN));const xp=x(selected.n),yp=y(selected.direct);
 ctx.setLineDash([4,5]);ctx.strokeStyle='#a9b8d68a';ctx.beginPath();ctx.moveTo(xp,top);ctx.lineTo(xp,bottom);ctx.stroke();ctx.setLineDash([]);
 ctx.beginPath();ctx.arc(xp,yp,5,0,2*Math.PI);ctx.fillStyle='#4df4ff';ctx.shadowBlur=15;ctx.shadowColor='#4df4ff';ctx.fill();ctx.shadowBlur=0;
 ctx.fillStyle='#a6b5c9';ctx.fillText('n',right-8,h-18);ctx.fillText(log?'log₁₀ ρₙ':'ρₙ',10,18);
 last={left,right,top,bottom,maxN,x,y};
}
canvas.addEventListener('pointermove',event=>{
 const rect=canvas.getBoundingClientRect(),px=event.clientX-rect.left;
 if(!last.x)return;
 const n=Math.max(1,Math.min(last.maxN,Math.round(1+(px-last.left)*(last.maxN-1)/(last.right-last.left))));
 const p=point(n);
 tooltip.hidden=false;tooltip.textContent='n = '+n+'\nDirect: '+fmt(p.direct)+'\nDyadic: '+fmt(p.dyadic.value)+'\nFirst order: '+fmt(p.first);
 tooltip.style.left=Math.min(Math.max(8,px+12),rect.width-210)+'px';tooltip.style.top='16px';
});
canvas.addEventListener('pointerleave',()=>{tooltip.hidden=true;});
canvas.addEventListener('click',event=>{if(!last.x)return;const r=canvas.getBoundingClientRect();const n=Math.round(1+(event.clientX-r.left-last.left)*(last.maxN-1)/(last.right-last.left));nEl.value=String(Math.max(1,Math.min(200,n)));update();});
canvas.addEventListener('keydown',event=>{if(!['ArrowLeft','ArrowRight'].includes(event.key))return;event.preventDefault();nEl.value=String(Math.max(1,Math.min(200,+nEl.value+(event.key==='ArrowLeft'?-1:1))));update();});
for(const element of [nEl,maxEl,scaleEl])element.addEventListener('input',update);
document.querySelector('#reset').addEventListener('click',()=>{nEl.value=10;maxEl.value=80;scaleEl.value='log';update();});
new ResizeObserver(draw).observe(canvas);update();
