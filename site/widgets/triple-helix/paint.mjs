import { turn } from './geometry.mjs'

const tau = 2*Math.PI
const inks = [[29,141,255],[255,133,33],[6,230,146]]
const mix = (a,b,t) => a + (b-a)*t
const sat = t => Math.max(0,Math.min(1,t))

// The oblique view uses perspective. The two projections are orthographic.
// Each tube follows the measured rotation, with a fixed stroke in screen space.
export function draw(canvas, {view='helix', step=null, roll=0} = {}) {
  const W = canvas.width, H = canvas.height
  const ctx = canvas.getContext('2d', {alpha:false})
  const side = view==='side', end = view==='end'
  const beta = side ? 0 : end ? Math.PI/2 : 1.06
  const angle = side || end ? 0 : Math.min(.132,.41*H/W)
  const c = Math.cos(beta), s = Math.sin(beta)
  const u = Math.cos(angle), v = Math.sin(angle)
  const length = 12.45
  const scale = .897*Math.min(W/(length*c*u+2*Math.hypot(s*u,v)+.42),
                             H/(length*c*v+2*Math.hypot(s*v,u)+.36))
  const unit = Math.min(H/720,W/1728)
  const phase = (side || end ? 0 : -.315) + roll
  function project(t, pair, rad=1) {
    const x = (t/6-.5)*length, [a,b] = pair
    const y = rad*(b*Math.cos(phase)+a*Math.sin(phase))
    const z = rad*(a*Math.cos(phase)-b*Math.sin(phase))
    const X = c*x+s*z
    const Z = c*z-s*x
    const rho = scale/(1-(side || end ? 0 : Z/39))
    return [W*((side || end) ? .5 : .559) + rho*(u*X-v*y), H*((side || end) ? .5 : .463)-rho*(v*X+u*y), scale*Z]
  }
  const rail = (t,j,r=1) => project(t,turn(t,j),r)
  const ring = (t,a,r=1) => project(t,[Math.cos(a),Math.sin(a)],r)
  const stroke = (f,N,color,width=1) => {
    ctx.beginPath()
    for(let i=0;i<=N;i++) {
      const [x,y] = f(i/N)
      if(i) ctx.lineTo(x,y)
      else ctx.moveTo(x,y)
    }
    ctx.strokeStyle=color
    ctx.lineWidth=width
    ctx.stroke()
  }
  function halo(x,y,r,rgb,k) {
    const g=ctx.createRadialGradient(x,y,0,x,y,r)
    for(const [at,f] of [[0,1],[.24,.65],[.58,.21],[1,0]])
      g.addColorStop(at,'rgba('+rgb+','+k*f+')')
    ctx.fillStyle=g
    ctx.fillRect(x-r,y-r,2*r,2*r)
  }
  ctx.fillStyle='#030b18'
  ctx.fillRect(0,0,W,H)
  ctx.globalCompositeOperation='lighter'
  halo(.37*W,.64*H,W*.42,[6,39,84],.72)
  halo(.71*W,.21*H,W*.35,[6,33,70],.57)
  let seed=451
  function rand(){ seed=(Math.imul(1664525,seed)+1013904223)>>>0; return seed/4294967296 }
  for(let i=0;i<760;i++) {
    const x=rand()*W,y=rand()*H,r=(.18+rand()**6*1.25)*unit
    ctx.fillStyle='rgba(159,202,251,'+(.09+rand()**6*.53)+')'
    ctx.beginPath();ctx.arc(x,y,r,0,tau);ctx.fill()
    if(r>1.38*unit)halo(x,y,r*5,[94,161,235],.14)
  }
  if (!end) {
    stroke(r=>project(6.8*r-.4,[0,0]),1,'#9ad7ff55',unit*1.25)
    for(let i=0;i<18;i++)stroke(r=>ring(r*6,i*tau/18),1,'#8dc6fc20',unit*.85)
  }
  for(let k=0;k<=(end?0:6);k++) {
    const t = end ? (step??0) : k
    const active = t===step || (step===null && k===3)
    const rim = active ? '#c2eeffae' : k%3 ? '#90c7f049' : '#9cdfff88'
    if(!side)stroke(r=>ring(t,r*tau),240,rim,(active?1.8:1.1)*unit)
    if(!side && k%3===0) {
      stroke(r=>ring(t,r*tau,1.06),240,'#71bee635',unit)
      for(let i=0;i<96;i++) {
        const a=i/96*tau
        stroke(r=>ring(t,a,mix(1.035,i%8?1.066:1.10,r)),1,
          i%8?'#b2e5ff64':'#e8f6ffbc',unit)
      }
    }
    if(active || end || (!side && k%3===0)) {
      const ends=[0,1,2].map(j=>rail(t,j))
      ctx.beginPath()
      ends.forEach(([x,y])=>ctx.lineTo(x,y))
      ctx.closePath()
      ctx.fillStyle=active?'#86dbff26':'#88bfff06'
      ctx.fill()
      ctx.strokeStyle=active?'#d7f8ffef':'#b7deff63'
      ctx.lineWidth=(active?2.2:1)*unit
      ctx.stroke()
      const [x,y]=project(t,[0,0])
      halo(x,y,19*unit,[110,216,255],.5)
      ctx.fillStyle='#d0efff';ctx.beginPath();ctx.arc(x,y,2.7*unit,0,tau);ctx.fill()
    }
  }
  if(step!==null && !end) {
    stroke(r=>ring(step,tau*r,1.12),200,'#fff7dacc',2.3*unit)
    if(side)stroke(r=>project(step,[0,2.35*r-1.175]),1,'#fff7daaa',unit*2)
  }
  if(!end)for (let j=0;j<3;j++){
    for(let i=0;i<42;i++) {
      const [x,y]=rail(6*i/41,j)
      halo(x,y,scale*.50,inks[j],.059)
    }
    for(let k=-2;k<=2;k++)if(k)
      stroke(t=>rail(6*t,j,1+k*.062),480,
        'rgba('+inks[j]+','+(Math.abs(k)===1 ? .38 : .18)+')',unit*1.35)
  }
  ctx.globalCompositeOperation='source-over'

  // Project a union of closely spaced spheres per curve. Keep the nearest
  // surface in a depth buffer, including the pins at actual integer levels.
  const image = ctx.getImageData(0,0,W,H), pixels = image.data
  const depth = new Float32Array(W*H).fill(-Infinity)
  const owner = new Int32Array(W*H).fill(-1), samples = []
  function ball(P, radius, j, t, isPin, bright) {
    const [cx,cy,cz]=P
    const r2=radius*radius
    const id=samples.length
    samples.push({cx,cy,cz,radius,j,t,isPin,bright})
    const y0=Math.max(0,Math.ceil(cy-radius)), y1=Math.min(H-1,Math.floor(cy+radius))
    for(let y=y0;y<=y1;y++) {
      const rr=r2-(y-cy)**2, dx=Math.sqrt(rr)
      const x0=Math.max(0,Math.ceil(cx-dx)),x1=Math.min(W-1,Math.floor(cx+dx))
      for(let x=x0,p=y*W+x0;x<=x1;x++,p++){
        const z=cz+Math.sqrt(Math.max(0,rr-(x-cx)**2))
        if(z>depth[p]) { depth[p]=z;owner[p]=id }
      }
    }
  }
  const pinPos=[]
  for(let j=0;j<3;j++) {
    const N=Math.ceil(scale*35)
    if(!end)for(let i=0;i<=N;i++){
      const t=6*i/N
      ball(rail(t,j),scale*(side ? .038 : .057),j,t,false,false)
    }
    for(let i=0;i<=(end?0:6);i++){
      const t=end?(step??0):i,bright=t===step || (step===null && t===3)
      const pt=rail(t,j)
      const r=scale*(bright ? .119 : .081)
      ball(pt,r,j,t,true,bright)
      pinPos.push([pt,r,j,bright])
    }
  }
  for(let p=0;p<owner.length;p++){
    const id=owner[p]
    if(id<0) continue
    const {cx,cy,cz,radius,j,t,isPin,bright}=samples[id]
    const nx=(p%W-cx)/radius,ny=(Math.floor(p/W)-cy)/radius,nz=(depth[p]-cz)/radius
    const col=inks[j], front=end ? 1 : .788+.212*Math.sin((t+j)*tau/3-phase)
    const key=sat(nx*-.32-ny*.76+nz*.56)
    const rim=(1-nz)**2
    let value,spec
    if(isPin) {
      const gleam=sat(-nx*.36-ny*.52+nz*.775)
      value=.26+.90*key+rim*.85
      spec=.9*gleam**34+.4*gleam**8+.70*rim
      if(bright){value+=.20;spec+=.65*nz**4}
    } else {
      const gloss = sat(-.19*nx-.53*ny+.827*nz)
      const edge=sat(.21*nx+.53*ny+.821*nz)
      const thread=Math.cos(48*nz+2.2*t)
      value=.39+key*.81+.79*rim+.120*thread
      spec=gloss**31*.67+edge**34*.31+rim*.70+sat(nz)**28*.49
    }
    for(let i=0;i<3;i++){
      const out=col[i]*value+(i===2?19:6)+spec*(i===2?260:230)
      pixels[4*p+i]=out*(.09+.91*front)
    }
  }
  ctx.putImageData(image,0,0)
  ctx.globalCompositeOperation='lighter'
  for(const [[x,y,z],r,j,bright] of pinPos){
    const ix=Math.round(y)*W+Math.round(x)
    if(depth[ix]>z+r+1)continue
    halo(x,y,r*(bright?4.1:3.4),inks[j],bright ? .32 : .19)
    if(bright)halo(x-.26*r,y-.31*r,r*1.4,[234,249,255],.37)
  }
  ctx.globalCompositeOperation='source-over'
}
