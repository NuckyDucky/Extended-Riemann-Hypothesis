'use strict';
const $=id=>document.getElementById(id), m=$('stage'), bar=$('bar'), w=4097, h=3512;
const points=new Map(), bytes=Uint8Array.from(atob(arcData),c=>c.charCodeAt(0));
const data=new DataView(bytes.buffer);
for(let k=0;k<bytes.length;k+=12){
  const [j,i,a,b,p,g]=Array.from({length:6},(_,l)=>data.getInt16(k+2*l,true));
  points.set(i*2049+j,{a,b,p,g});
}
let x=0,y=0,z=1,move=null,spot=null;
function label(i,j){
  const row=points.get(j*2049+Math.abs(i-2048));
  const basis='Re L '+((i-2048)*.14/2048).toFixed(10)+' · Im L '+(.745-.24*j/3511).toFixed(10)+' · '+(100*z).toFixed(0)+'%';
  if(!row)return basis;
  const {a,b,p,g}=row;
  return basis+' · + / − paths '+(i<2048?b:a)+' / '+(i<2048?a:b)+' · Interval period '+p+(g>0&&g!==p?' · GPU '+g:'');
}
function draw(){
  for(const el of document.images)Object.assign(el.style,{left:x+'px',top:y+'px',width:w*z+'px',height:h*z+'px',imageRendering:z>=1?'pixelated':'auto'});
  $('mark').hidden=!spot;
  if(spot){
    const [i,j]=spot;
    Object.assign($('mark').style,{left:(x+(i+.5)*z)+'px',top:(y+(j+.5)*z)+'px'});
    $('probe').textContent=label(i,j);
  }
}
function center(s){
  spot=null;
  $('phase').hidden=true;
  for(const btn of document.querySelectorAll('.samples button'))btn.setAttribute('aria-pressed','false');
  z=s;x=(m.clientWidth-w*z)/2;y=(m.clientHeight-h*z)/2;draw();
  $('probe').textContent='Drag the divider to compare · Scroll to zoom · Drag to pan';
}
function fit(){center(Math.min(m.clientWidth/w,m.clientHeight/h))}
function zoom(k,u=m.clientWidth/2,v=m.clientHeight/2){
  const t=Math.max(.025,Math.min(24,z*k));
  x=u-(u-x)*t/z;y=v-(v-y)*t/z;z=t;draw();
}
function split(n){
  n=Math.max(0,Math.min(n,100));bar.style.left=n+'%';
  $('right').style.clipPath='inset(0 0 0 '+n+'%)';bar.setAttribute('aria-valuenow',Math.round(n));
}
bar.onkeydown=e=>{
  if(e.key==='ArrowLeft'||e.key==='ArrowRight'){
    e.preventDefault();split(+bar.getAttribute('aria-valuenow')+(e.key==='ArrowLeft'?-3:3));
  }
};
m.onwheel=e=>{
  e.preventDefault();const r=m.getBoundingClientRect();
  zoom(Math.exp(-e.deltaY*.0018),e.clientX-r.left,e.clientY-r.top);
};
function probe(e){
  const r=m.getBoundingClientRect();
  const i=Math.floor((e.clientX-r.left-x)/z),j=Math.floor((e.clientY-r.top-y)/z);
  $('probe').textContent=i>=0&&j>=0&&i<w&&j<h?label(i,j):'Outside grid';
}
m.onpointerdown=e=>{
  move={divider:e.target===bar,dx:e.clientX-x,dy:e.clientY-y};
  m.setPointerCapture(e.pointerId);
  if(!move.divider)probe(e);
};
m.onlostpointercapture=()=>move=null;
m.onpointerleave=()=>{if(spot)$('probe').textContent=label(...spot)};
m.onpointermove=e=>{
  if(move){
    if(move.divider)split((e.clientX-m.getBoundingClientRect().left)/m.clientWidth*100);
    else{x=e.clientX-move.dx;y=e.clientY-move.dy;draw()}
  }
  probe(e);
};
$('one').onclick=()=>center(1);$('fit').onclick=fit;$('plus').onclick=()=>zoom(1.6);$('minus').onclick=()=>zoom(.625);
function mode(id){
  const period=id==='period';
  for(const k of ['period','recovery'])$(k).setAttribute('aria-pressed',id===k);
  $('after').src=period?'refined.png':'recovery.png';
  $('after').alt=period?'Hybrid period map':'Sources of recovered details';
  $('b').textContent=period?'Triton + CPU':'Recovery map';
  const colors=period?[['#ffe595','Cycle colors'],['#ffb651','Multiple only']]:
    [['#b6c853','Grey recovered'],['#f07ab4','Horizon recovered'],['#ffb651','Two paths'],['#536c93','Original result'],['#ffffff','Disagreement']];
  colors.push(['#36c3bb','One path only'],['#798799','Unresolved'],['#424762','Arithmetic limit']);
  $('key').replaceChildren(...colors.map(([color,s])=>{
    const el=document.createElement('span');el.textContent=s;el.style.setProperty('--c',color);return el;
  }));
}
for(const id of ['period','recovery'])$(id).onclick=()=>mode(id);
function locate(id,i,j,s){
  mode('period');split(19);z=12;spot=[i,j];
  x=Math.floor(m.clientWidth*.5)-(i+.5)*z;y=Math.floor(m.clientHeight*.5)-(j+.5)*z;
  for(const btn of document.querySelectorAll('.samples button'))btn.setAttribute('aria-pressed',btn.id===id);
  $('explain').textContent=s;draw();phaseReadout();
  if(m.getBoundingClientRect().bottom<200)m.scrollIntoView({block:'center'});
}
for(const [id,i,j,s] of [
  ['p32',2163,379,'Hold P fixed and slide Q through its 64 phases. The orbit repeats every 32 positions. Each of the 32 orbits has period 128.'],
  ['p1932',2186,967,'A · The two-step scalar periods are 42 and 23. The combined period is lcm(46, 84) = 1,932. Compare B.'],
  ['p1932b',2170,398,'B · The scalar periods are 42 and 46. Doubling the second one leaves lcm(92, 84) at 1,932.'],
  ['p5040',2110,483,'Both paths return after even lengths. Their first simultaneous return occurs at lcm(80, 126) = 5,040.'],
  ['p128',2074,409,'The 17-step path joins the 128-step loop. The offset is not a half turn. The interval result corrects the GPU estimate of 144.']
])$(id).onclick=()=>locate(id,i,j,s);
// The even scalar product evolves by (i,j) -> (i+1,j+1).
// When the two primitive lengths differ, an odd paired time swaps them.
let shift=1;
function phaseReadout(){
  if(!spot)return;
  const [i,j]=spot, r=points.get(j*2049+Math.abs(i-2048));
  $('phase').hidden=!r||r.a===r.b||r.a%2!==0||r.b%2!==0;
  if($('phase').hidden)return;
  const P=(i<2048?r.a:r.b)/2, Q=(i<2048?r.b:r.a)/2;
  shift=Math.min(shift,Q);
  $('offset').max=Q;
  $('offset').value=shift;
  $('shiftLabel').textContent=shift+' / '+Q;
  for(const k of [1,2]){
    $('shift'+k).disabled=k>Q;
    $('shift'+k).setAttribute('aria-pressed',k===shift);
  }
  const datum=j===379 && phaseSamples[i]?.[shift%Q];
  const measure=$('measure');
  measure.hidden=!datum;
  if(datum){
    measure.textContent=datum.lo?
      'Both log₁₀ |ΔQ| and log₁₀ |Q| lie between '+datum.lo+' and '+datum.hi+'.':
      '|ΔQ| ≈ '+datum[0]+'  ·  |Q| ≈ '+datum[1];
    measure.title='FLINT interval readings from the limiting phase. P stays fixed.';
  }
  let g=P,b=Q;
  while(b)[g,b]=[b,g%b];
  let t=0;
  while(t*2<r.p && t%Q!==shift%Q)t+=P;
  const intro='P = '+P+' · Q = '+Q+' · Orbit '+(shift%g+1)+' of '+g+'. ';
  $('phaseResult').textContent=intro+(t*2<r.p?
    'Same orbit. After '+(2*t).toLocaleString('en-US')+' paired updates P returns and Q advances by '+shift+' modulo '+Q+'.':
    'Different orbit. No paired update returns P and advances Q by '+shift+' modulo '+Q+'.');
}
for(const n of [1,2])$('shift'+n).onclick=()=>{shift=n;phaseReadout()};
$('offset').oninput=()=>{shift=+$('offset').value;phaseReadout()};
// A viewport change (including mobile browser controls) must not discard
// the selected sample, phase, or the point centered by a manual pan.
let lastWidth=m.clientWidth,lastHeight=m.clientHeight;
window.onresize=()=>{
  const width=m.clientWidth,height=m.clientHeight;
  x+=(width-lastWidth)/2;
  y+=(height-lastHeight)/2;
  lastWidth=width;
  lastHeight=height;
  if(spot)draw();
  else fit();
};
mode('period');fit();

// Group first returns modulo path exchange. One location per unordered pair.
const families=new Map();
for(const [key,r] of points){
  if(r.a%2||r.b%2)continue;
  const pair=[Math.min(r.a,r.b),Math.max(r.a,r.b)].join('/');
  if(!families.has(r.p))families.set(r.p,new Map());
  families.get(r.p).set(pair,{...r,i:2048+key%2049,j:Math.floor(key/2049)});
}
for(const [p,pairs] of [...families].sort(([a],[b])=>a-b)){
  if(pairs.size>1)$('periods').add(new Option('T = '+p,p));
}
function showEntry(step=0,mirror=false){
  const list=[...families.get(Number($('periods').value)).values()];
  const k=position=(position+step+list.length)%list.length;
  const {i,j,a,b,p}=list[k];
  const [u,v]=mirror?[b,a]:[a,b];
  locate('visit',mirror?w-1-i:i,j,'Period '+p+' · Pair '+(k+1)+' of '+list.length+
    '. The directed returns are '+u+' and '+v+'. The two-step scalar periods are '+v/2+' and '+u/2+'.');
  $('visit').textContent='Pair '+(k+1)+' / '+list.length+'  ·  '+u+' & '+v;
}
let position=0;
$('periods').value='120';
$('periods').onchange=()=>{position=0;showEntry()};
$('visit').onclick=()=>showEntry();
$('prev').onclick=()=>showEntry(-1);$('next').onclick=()=>showEntry(1);
$('mirror').onclick=()=>{
  if(!spot){showEntry(0,true);return}
  const i=w-1-spot[0],j=spot[1];
  locate('mirror',i,j,'Reflection changes the sign of Re L and swaps the directed paths. The paired period is unchanged.');
};
