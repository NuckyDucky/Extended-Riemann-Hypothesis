import {primeDataset,primeBox} from './model.mjs';
const records=primeDataset(1200);
const colors={split:'#9dff79','three-cycle':'#ff63ce',transposition:'#4df4ff',ramified:'#ffd376'};
const canvas=document.querySelector('#prime-plot'),ctx=canvas.getContext('2d');
const tooltip=document.querySelector('#tooltip');
const cutoffEl=document.querySelector('#cutoff'),rotEl=document.querySelector('#rotation'),filterEl=document.querySelector('#filter');
let cutoff=853, rotation=0, filter='all', points=[],drag=null,animation=0,lastFrame=0,hovered=null;
const format=x=>x.toLocaleString('en-US',{maximumFractionDigits:5,minimumFractionDigits:5});
function draw(){
 const rect=canvas.getBoundingClientRect(),w=Math.max(rect.width,320),h=Math.max(rect.height,300);
 const dpr=Math.min(window.devicePixelRatio||1,2);
 if(canvas.width!==Math.round(w*dpr)||canvas.height!==Math.round(h*dpr)){canvas.width=Math.round(w*dpr);canvas.height=Math.round(h*dpr);}
 ctx.setTransform(dpr,0,0,dpr,0,0);ctx.clearRect(0,0,w,h);
 ctx.fillStyle='#07101b';ctx.fillRect(0,0,w,h);
 const cx=w*.5,top=h*.14,bottom=h*.89,radius=Math.min(w*.34,205),ellipse=Math.min(h*.092,51);
 ctx.lineWidth=1;
 for(let i=0;i<=8;i++){const y=top+(bottom-top)*i/8;ctx.beginPath();ctx.ellipse(cx,y,radius,ellipse,0,0,Math.PI*2);ctx.strokeStyle=i===0||i===8?'#5c7c9b75':'#46678036';ctx.stroke();}
 for(let i=0;i<12;i++){const theta=rotation+i*Math.PI/6;const x=cx+radius*Math.cos(theta),yOffset=ellipse*Math.sin(theta);ctx.beginPath();ctx.moveTo(x,top+yOffset);ctx.lineTo(x,bottom+yOffset);ctx.strokeStyle='#385b7633';ctx.stroke();}
 points=[];
 for(const row of records){
   if(row.prime>=cutoff)continue;
   const visible=filter==='all'||filter==='window'&&row.prime>=cutoff/2||row.kind===filter;
   if(!visible)continue;
   const theta=rotation+2*Math.PI*(row.prime%23)/23;
   const depth=Math.sin(theta);
   const radial=Math.log(row.prime)/Math.log(cutoff);
   const x=cx+radius*Math.cos(theta),y=bottom-(bottom-top)*radial+ellipse*depth;
   const inWindow=row.prime>=cutoff/2&&row.prime<cutoff;
   points.push({...row,x,y,depth,inWindow});
 }
 points.sort((a,b)=>a.depth-b.depth);
 for(const p of points){
   const color=colors[p.kind],r=(p.inWindow?5.7:3.7)*(p.depth>=0?1:.85);
   ctx.globalAlpha=p.inWindow?1:.38;
   if(p.inWindow){ctx.shadowBlur=19;ctx.shadowColor=color;}
   ctx.beginPath();ctx.arc(p.x,p.y,r,0,Math.PI*2);ctx.fillStyle=color;ctx.fill();
   ctx.shadowBlur=0;
   if(hovered&&hovered.prime===p.prime){ctx.beginPath();ctx.arc(p.x,p.y,r+6,0,Math.PI*2);ctx.strokeStyle='#fff';ctx.stroke();}
 }
 ctx.globalAlpha=1;
 ctx.font='12px ui-monospace, monospace';ctx.fillStyle='#a3b7ca';
 ctx.fillText('mod 23 / cubic root classes',18,27);
 ctx.fillText('cutoff x = '+cutoff,18,h-19);
 ctx.fillStyle='#9dff79';ctx.fillText('green (−2)',w-118,h-19);
}
function update(){
 cutoff=+cutoffEl.value;rotation=(+rotEl.value)*Math.PI/180;filter=filterEl.value;
 document.querySelector('#cutoff-out').textContent=String(cutoff);
 document.querySelector('#rotation-out').textContent=Math.round(rotation*180/Math.PI)+'°';
 const box=primeBox(cutoff,records);
 document.querySelector('#signed-score').textContent=(box.score>=0?'+':'')+format(box.score);
 document.querySelector('#split-count').textContent=String(box.split);
 document.querySelector('#cycle-count').textContent=String(box.cycles);
 hovered=null;tooltip.hidden=true;draw();
}
function hit(x,y){let best=null,min=18*18;for(const p of points){const d=(p.x-x)**2+(p.y-y)**2;if(d<min){min=d;best=p;}}return best;}
function locate(ev){const b=canvas.getBoundingClientRect();return {x:ev.clientX-b.left,y:ev.clientY-b.top};}
function inspect(ev){
 if(drag)return;
 const {x,y}=locate(ev),match=hit(x,y);
 hovered=match;tooltip.hidden=!match;
 if(match){
  tooltip.textContent='p = '+match.prime+'\nClass: '+match.kind+'\nRoots mod p: '+(match.roots===null?'ramified':match.roots)+'\nCoefficient: '+match.coefficient+'\nIn [x/2, x): '+(match.inWindow?'yes':'no');
  tooltip.style.left=Math.max(8,Math.min(x+16,canvas.getBoundingClientRect().width-206))+'px';
  tooltip.style.top=Math.max(8,Math.min(y+16,canvas.getBoundingClientRect().height-130))+'px';
 }
 draw();
}
canvas.addEventListener('pointerdown',ev=>{const p=locate(ev);drag={x:p.x,rotation:+rotEl.value};canvas.setPointerCapture(ev.pointerId);});
canvas.addEventListener('pointermove',ev=>{if(!drag){inspect(ev);return;}const p=locate(ev);let r=drag.rotation+(p.x-drag.x)*.5;r=Math.max(-180,Math.min(180,r));rotEl.value=String(r);update();});
canvas.addEventListener('pointerup',()=>{drag=null;});canvas.addEventListener('pointercancel',()=>{drag=null;});
canvas.addEventListener('pointerleave',()=>{if(!drag){hovered=null;tooltip.hidden=true;draw();}});
canvas.addEventListener('keydown',ev=>{if(ev.key!=='ArrowLeft'&&ev.key!=='ArrowRight')return;ev.preventDefault();rotEl.value=String(Math.max(-180,Math.min(180,(+rotEl.value)+(ev.key==='ArrowLeft'?-8:8))));update();});
for(const el of [cutoffEl,rotEl,filterEl])el.addEventListener('input',update);
function tick(t){if(!animation)return;const delta=Math.min(0.05,(t-lastFrame)/1000||.016);lastFrame=t;let deg=(+rotEl.value)+delta*22;if(deg>180)deg-=360;rotEl.value=String(deg);update();animation=requestAnimationFrame(tick);}
document.querySelector('#animate').addEventListener('click',ev=>{if(animation){cancelAnimationFrame(animation);animation=0;ev.currentTarget.setAttribute('aria-pressed','false');ev.currentTarget.textContent='Rotate automatically';}else{lastFrame=performance.now();animation=requestAnimationFrame(tick);ev.currentTarget.setAttribute('aria-pressed','true');ev.currentTarget.textContent='Pause rotation';}});
document.querySelector('#reset').addEventListener('click',()=>{cutoffEl.value=853;rotEl.value=0;filterEl.value='all';update();});
new ResizeObserver(draw).observe(canvas);update();
