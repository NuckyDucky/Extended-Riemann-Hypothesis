'use strict';
const $=id=>document.getElementById(id), globe=$('globe'),ctx=globe.getContext('2d');
let orbit=0, track='sink', star=location.hash==='#sirius',back=false,t=0,yaw=.6,pitch=.29,timer,drag;
const TAU=2*Math.PI;
const row=()=>star?study.sirius[track]:study.cycles[orbit];
const sign=v=>(v>=0?'+':'')+v.toFixed(3);
const fmt=x=>x<.0001?x.toExponential(3):+x.toPrecision(5);
const color=([x,y,z],a=1)=>'hsla('+(180+360*Math.atan2(y,x)/TAU)+',82%,'+(55+z*24)+'%,'+a+')';
const index=(i,n)=>back?(n-i)%n:i;
function press(el,on){el.setAttribute('aria-pressed',String(on))}
function arc(x,y,r,a=0,b=TAU){ctx.beginPath();ctx.arc(x,y,r,a,b)}
function line(x,y,X,Y,c,w){
  ctx.beginPath();ctx.moveTo(x,y);ctx.lineTo(X,Y);ctx.strokeStyle=c;ctx.lineWidth=w;ctx.stroke()
}
function rotate([x,y,z]){
  const u=x*Math.cos(yaw)+z*Math.sin(yaw),v=z*Math.cos(yaw)-x*Math.sin(yaw);
  return [480+330*u,420-330*(y*Math.cos(pitch)-v*Math.sin(pitch)),v*Math.cos(pitch)+y*Math.sin(pitch)]
}
function draw(){
  const points=row().points,n=points.length,at=index(t,n);
  $('phaseNo').textContent='Phase '+at+' / '+(n-1);
  $('phase').value=t;
  $('direction').textContent=points[at].map(sign).join('  ');
  ctx.clearRect(0,0,960,840);
  const bg=ctx.createRadialGradient(372,273,33,480,420,333);
  bg.addColorStop(0,'#28435c');bg.addColorStop(.75,'#13263d');bg.addColorStop(1,'#0a1526');
  arc(480,420,330);ctx.fillStyle=bg;ctx.fill();ctx.lineWidth=2;ctx.strokeStyle='#43607a';ctx.stroke();
  for(let k=-3;k<=7;k++){
    let prev;
    for(let i=0;i<=96;i++){
      const a=i*TAU/96,b=k*Math.PI/8,ca=Math.cos(a),sa=Math.sin(a),cb=Math.cos(b),sb=Math.sin(b);
      const p=rotate(k<4?[ca*cb,sb,sa*cb]:[ca*cb,sa,ca*sb]);
      if(prev&&p[2]>0)line(...prev.slice(0,2),p[0],p[1],'#5877946e',1.8);
      prev=p
    }
  }
  const v=points.map(rotate);
  for(let i=0;i<n;i++){
    const a=TAU*i/n-Math.PI/2,j=index(i,n),u=v[j],w=v[index((i+1)%n,n)];
    arc(480,420,379,a,a+TAU/n-.002);ctx.lineWidth=30;ctx.strokeStyle=color(points[j]);ctx.stroke();
    line(u[0],u[1],w[0],w[1],color(points[j],.16),1.7)
  }
  for(const j of v.map((_,i)=>i).sort((x,y)=>v[x][2]-v[y][2])){
    const [x,y,z]=v[j];arc(x,y,7+z*3);ctx.fillStyle=color(points[j],z<0?.44:1);ctx.fill();
    ctx.strokeStyle='#071326';ctx.lineWidth=1.6;ctx.stroke()
  }
  for(let k=6;k>0;k--){
    const a=v[index((t+n-k)%n,n)],b=v[index((t+n-k+1)%n,n)];
    line(a[0],a[1],b[0],b[1],color(points[index((t+n-k)%n,n)],1-.11*k),6)
  }
  const [x,y]=v[at],angle=TAU*(t+.5)/n-Math.PI/2;
  line(480,420,x,y,'#ffffffa6',2);arc(x,y,15);ctx.fillStyle=color(points[at]);ctx.fill();
  ctx.lineWidth=5;ctx.strokeStyle='#fff';ctx.stroke();
  line(480+352*Math.cos(angle),420+352*Math.sin(angle),480+407*Math.cos(angle),420+407*Math.sin(angle),'white',6)
}
function refresh(){
  const r=row();$('many').hidden=star;$('star').hidden=!star;
  press($('atlas'),!star);press($('sirius'),star);press($('forward'),!back);press($('reverse'),back);
  $('name').textContent=star?r.label:'Orbit '+(orbit+1)+'  ·  period 128';
  $('trace').textContent=(back?r.reverse:r.forward).toFixed(8);
  $('phase').max=r.points.length-1;
  $('other').textContent=star?'Full return gain':'log₁₀ |M|';
  $('number').textContent=star?({sink:'1.3964e−6',source:'2.42181',cap:'0.16371 max',pairedSource:'2.42181 / 38'})[track]:r.logMoment.toFixed(orbit===0?3:6);
  [...$('choices').children].forEach((el,i)=>{
    press(el,i===orbit);
    const c=el.querySelector('canvas').getContext('2d'),p=study.cycles[i].points;
    for(let j=0;j<128;j++){c.fillStyle=color(p[index(j,128)]);c.fillRect(j*3,0,3,36)}
  });
  for(const el of $('tracks').children)press(el,el.id===track);
  $('story').textContent=({
    sink:'The five gains multiply to about 0.0000013964. The third visit more than compensates for the expansion during the second and fourth visits.',
    source:'One scalar return of 19 steps expands small displacements by about 2.42181. The five nearby visits belong to the attracting 95-cycle.',
    cap:'The two gains after 190 simultaneous updates are about 0.0000013964 and 0.16371. Both coordinates contract.',
    pairedSource:'The paired cycle closes after 19 updates. Two laps put the coordinates back in their original order and expand both by a factor of about 2.42181.'
  })[track];
  display()
}
function display(){
  for(const el of $('visits').querySelectorAll('button'))press(el,track==='sink'&&Math.floor(index(t,95)/19)===+el.dataset.k);
  draw()
}
function pause(){clearInterval(timer);timer=null;$('play').textContent='Play orbit'}
function choose(s,k,phase=0){pause();star=s;if(s)track=k;else orbit=k;t=phase;refresh()}
study.cycles.forEach((r,i)=>{
  const el=document.createElement('button');el.id='o'+(i+1);
  el.setAttribute('aria-label','Orbit '+(i+1));
  el.innerHTML=String(i+1).padStart(2,'0')+'<canvas width="384" height="36"></canvas>';
  el.onclick=()=>choose(false,i);$('choices').appendChild(el)
});
for(const [key,item] of Object.entries(study.sirius)){
  const el=document.createElement('button');el.id=key;el.textContent=item.label;
  el.onclick=()=>choose(true,key);$('tracks').appendChild(el)
}
study.visits.forEach(([d,g,h],i)=>{
  const el=document.createElement('button');el.className='row';el.dataset.k=i;
  el.innerHTML='<span>'+19*i+'</span><span>'+d.toFixed(7)+'</span><span class="'+(g>1?'grow':'fall')+'">'+fmt(g)+'</span><span>'+h.toFixed(5)+'</span>';
  el.onclick=()=>{back=false;choose(true,'sink',19*i)};$('visits').appendChild(el)
});
$('phase').oninput=e=>{pause();t=+e.target.value;display()};
$('atlas').onclick=()=>choose(false,orbit);$('sirius').onclick=()=>choose(true,track);
$('play').onclick=()=>{if(timer){pause();return}
  $('play').textContent='Pause';timer=setInterval(()=>{t=(t+1)%row().points.length;display()},155)
};
for(const id of ['forward','reverse'])$(id).onclick=()=>{
  if(back!==(id==='reverse')){back=!back;t=(row().points.length-t)%row().points.length;refresh()}
};
$('reset').onclick=()=>{yaw=.6;pitch=.29;draw()};
globe.onpointerdown=e=>{drag=[e.clientX,e.clientY];globe.setPointerCapture(e.pointerId)};
globe.onlostpointercapture=()=>drag=null;
globe.onpointermove=e=>{if(!drag)return;yaw+=(e.clientX-drag[0])*.011;pitch+=(e.clientY-drag[1])*.011;drag=[e.clientX,e.clientY];draw()};
globe.onkeydown=e=>{
  if(!['ArrowUp','ArrowDown','ArrowLeft','ArrowRight'].includes(e.key))return;
  e.preventDefault();yaw+=.12*((e.key==='ArrowRight')-(e.key==='ArrowLeft'));pitch+=.12*((e.key==='ArrowDown')-(e.key==='ArrowUp'));draw()
};
refresh();
