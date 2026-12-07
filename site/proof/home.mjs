import {primeDataset} from './widgets/prime-cylinder/model.mjs';

const canvas=document.querySelector('#hero-cylinder');
if(canvas?.getContext){
 const ctx=canvas.getContext('2d'),primes=primeDataset(853);
 let theta=.3,drag=null;
 const palette={split:'#9dff79',transposition:'#4df4ff','three-cycle':'#ff63ce',ramified:'#ffd376'};
 function draw(){
   const r=canvas.getBoundingClientRect(),w=Math.max(260,r.width),h=Math.max(260,r.height),dpr=Math.min(window.devicePixelRatio||1,2);
   if(canvas.width!==Math.round(w*dpr)||canvas.height!==Math.round(h*dpr)){canvas.width=Math.round(w*dpr);canvas.height=Math.round(h*dpr);}
   ctx.setTransform(dpr,0,0,dpr,0,0);ctx.clearRect(0,0,w,h);
   const cx=w/2,top=h*.1,bottom=h*.85,rad=Math.min(w*.36,170),ry=h*.07;
   for(let ring=0;ring<=8;ring++){const y=top+(bottom-top)*ring/8;ctx.beginPath();ctx.ellipse(cx,y,rad,ry,0,0,2*Math.PI);ctx.strokeStyle=ring%4===0?'#70a6b45e':'#4a698b32';ctx.stroke();}
   const pts=primes.map(o=>{const ang=theta+2*Math.PI*(o.prime%23)/23;return {...o,depth:Math.sin(ang),x:cx+rad*Math.cos(ang),y:bottom-(bottom-top)*Math.log(o.prime)/Math.log(853)+ry*Math.sin(ang)};});
   pts.sort((a,b)=>a.depth-b.depth);
   for(const p of pts){const inBox=p.prime>=853/2;const color=palette[p.kind];ctx.globalAlpha=inBox?1:.27;ctx.beginPath();ctx.arc(p.x,p.y,inBox?3.7:2,0,2*Math.PI);ctx.fillStyle=color;if(inBox){ctx.shadowBlur=13;ctx.shadowColor=color;}ctx.fill();ctx.shadowBlur=0;}
   ctx.globalAlpha=1;ctx.fillStyle='#94b1c7';ctx.font='11px ui-monospace,monospace';ctx.fillText('S₃ / 23',15,22);ctx.fillText('↔ DRAG / ROTATE',15,h-13);
 }
 canvas.addEventListener('pointerdown',e=>{drag={x:e.clientX,theta};canvas.setPointerCapture(e.pointerId)});
 canvas.addEventListener('pointermove',e=>{if(!drag)return;theta=drag.theta+(e.clientX-drag.x)*.009;draw();});
 canvas.addEventListener('pointerup',()=>{drag=null});
 canvas.addEventListener('pointercancel',()=>{drag=null});
 canvas.addEventListener('keydown',e=>{if(e.key==='ArrowLeft'||e.key==='ArrowRight'){e.preventDefault();theta+=e.key==='ArrowLeft'?-0.14:0.14;draw();}});
 new ResizeObserver(draw).observe(canvas);draw();
}
