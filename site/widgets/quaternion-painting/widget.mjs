import {threeReadings,undoThree,recoveryError,norm,multiply,I,J,K} from './model.mjs';
const palettes=[
 [[.6,.3,-.5,.2],[.2,-.6,.7,.3],[.4,.8,.1,-.4]],
 [[.8,-.8,.2,.3],[.1,.3,.8,-.2],[-.3,.5,-.7,.9]],
 [[-.2,.9,.6,-.4],[.7,-.1,-.4,.6],[.1,.5,.8,-.5]],
];
let inputs=palettes[0].map(q=>[...q]),selected=0,presetIndex=0;
const colors=['#4df4ff','#ff63ce','#9dff79'];
const sliders=['qw','qi','qj','qk'].map(id=>document.getElementById(id));
const canvas=document.querySelector('#paint-plot'),ctx=canvas.getContext('2d');
const f=v=>Number(v).toFixed(2).replace('-','−');
function loadControls(){sliders.forEach((slider,i)=>{slider.value=String(inputs[selected][i]);document.querySelector('#'+slider.id+'-out').textContent=f(inputs[selected][i]);});document.querySelectorAll('[data-mark]').forEach(button=>button.setAttribute('aria-pressed',String(+button.dataset.mark===selected)));}
function update(){
 sliders.forEach((slider,i)=>{inputs[selected][i]=+slider.value;document.querySelector('#'+slider.id+'-out').textContent=f(inputs[selected][i]);});
 const reading=threeReadings(...inputs),error=recoveryError(inputs);
 document.querySelector('#selected-norm').textContent=norm(inputs[selected]).toFixed(5);
 document.querySelector('#error').textContent=error.toExponential(2);
 document.querySelector('#total-norm').textContent=norm(reading[0]).toFixed(5);
 const fmt=q=>'('+q.map(f).join(', ')+')';
 document.querySelector('#readings').textContent='R₀ = '+fmt(reading[0])+' · R₁ = '+fmt(reading[1])+' · R₂ = '+fmt(reading[2]);
 draw();
}
function draw(){
 const r=canvas.getBoundingClientRect(),w=Math.max(320,r.width),h=Math.max(350,r.height),dpr=Math.min(devicePixelRatio||1,2);
 if(canvas.width!==Math.round(w*dpr)||canvas.height!==Math.round(h*dpr)){canvas.width=Math.round(w*dpr);canvas.height=Math.round(h*dpr);}
 ctx.setTransform(dpr,0,0,dpr,0,0);ctx.clearRect(0,0,w,h);ctx.fillStyle='#080c17';ctx.fillRect(0,0,w,h);
 const cx=w/2,cy=h/2,rad=Math.min(w,h)*.28;
 for(let radius=.5;radius<=2.5;radius+=.5){ctx.beginPath();ctx.ellipse(cx,cy,rad*radius,rad*radius,0,0,Math.PI*2);ctx.strokeStyle='#39556d50';ctx.lineWidth=1;ctx.stroke();}
 ctx.beginPath();ctx.moveTo(cx,18);ctx.lineTo(cx,h-18);ctx.moveTo(18,cy);ctx.lineTo(w-18,cy);ctx.strokeStyle='#50779790';ctx.stroke();
 const painted=[multiply(inputs[0],I),multiply(inputs[1],J),multiply(inputs[2],K)];
 for(let k=0;k<3;k++){
  const q=painted[k],x=cx+q[1]*rad,y=cy-q[2]*rad,color=colors[k];
  ctx.beginPath();ctx.moveTo(cx,cy);ctx.lineTo(x,y);ctx.strokeStyle=color;ctx.shadowColor=color;ctx.shadowBlur=12;ctx.lineWidth=selected===k?3:1.7;ctx.stroke();
  ctx.beginPath();ctx.arc(x,y,selected===k?11:7,0,Math.PI*2);ctx.fillStyle=color;ctx.fill();
  ctx.shadowBlur=0;ctx.fillStyle='#e5efff';ctx.font='bold 13px ui-monospace, monospace';ctx.fillText(['Ai','Bj','Ck'][k],x+15,y-11);
 }
 ctx.fillStyle='#a1afc5';ctx.font='12px ui-monospace, monospace';
 ctx.fillText('+j',cx+8,22);ctx.fillText('+i',w-44,cy-10);
 ctx.fillText('Painted full quaternions projected onto (i,j)',18,h-18);
}
document.querySelectorAll('[data-mark]').forEach(button=>button.addEventListener('click',()=>{selected=+button.dataset.mark;loadControls();update();}));
sliders.forEach(slider=>slider.addEventListener('input',update));
document.querySelector('#preset').addEventListener('click',()=>{presetIndex=(presetIndex+1)%palettes.length;inputs=palettes[presetIndex].map(q=>[...q]);loadControls();update();});
document.querySelector('#reset').addEventListener('click',()=>{presetIndex=0;selected=0;inputs=palettes[0].map(q=>[...q]);loadControls();update();});
new ResizeObserver(draw).observe(canvas);loadControls();update();
