# Two illustrations built from Nick's Lean definitions (no new mathematics):
#  height: Dottie.lean centerline height, DottieModulusStrip / DottieHeightTransport height rule
#  rings : ArchivedDottieRing.lean geometry, ArchivedQuarticZeroTransport.lean sign test + mirror
import numpy as np, mpmath as mp, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.patches import Circle, Wedge
d=float(mp.findroot(lambda u: mp.cos(u)-u,0.7))
# ---------- height theorem ----------
fig,ax=plt.subplots(1,2,figsize=(13,5.2),dpi=150)
u=np.linspace(1e-3,1.45,800); h=u/np.cos(u)*np.exp(-u*np.tan(u))
a=ax[0]; a.plot(u,h,'k'); hd=np.exp(-np.sin(d))
a.plot([d],[hd],'o',color='crimson'); a.axhline(hd,ls='--',lw=.7,color='crimson')
a.annotate(f'Dottie fold: u=d={d:.6f} (cos d=d)\nheight = e^(-sin d) = {hd:.9f}',(d,hd),(0.05,0.2),arrowprops=dict(arrowstyle='->'),fontsize=9)
a.set_xlabel('u'); a.set_ylabel('Im L on the centerline')
a.set_title('Centerline L = i·(u/cos u)·e^(−u tan u)\nfixed phase pair for every u; height stationary only at Dottie (stationary_iff_dottie)',fontsize=9)
y0=0.509892982511772; b=0.00000004749479070945369
def T(x,p=320,k=1): return 2*np.pi*k/(p*0.5*np.log1p((x/y0)**2))
x=np.logspace(-9,-5,400); a=ax[1]
for k,c in [(1,'k'),(2,'gray'),(3,'silver')]: a.loglog(x,T(x,k=k),color=c,label=f'winding k={k}')
Tb=T(b); a.plot([b],[Tb],'o',color='crimson')
a.annotate(f'archived witness x=b={b:.4e}\nT = 2π/(160·log(1+(b/y₀)²)) ≈ {Tb:.6e}\nLean: 4526119322477.94539331… < T < …32980',(b,Tb),(1.5e-9,3e9),arrowprops=dict(arrowstyle='->'),fontsize=8)
a.axvspan(b-1e-12,b+1e-12,color='crimson',alpha=.3)
a.set_xlabel('horizontal offset x of the arrow (y = y₀ fixed)'); a.set_ylabel('height T')
a.set_title('Height rule (height_from_marked_arrow), p=320, two returns → 640-clock\nT = 2πk / (p·½·log(1+(x/y)²));  unique inverse on the ±10⁻¹² flank band',fontsize=9)
a.legend(fontsize=8); fig.tight_layout(); fig.savefig('dottie_height.png'); plt.close(fig)
print('fold',d,hd,'T',Tb)
# ---------- Gaussian rings ----------
fig,ax=plt.subplots(1,2,figsize=(13,5.6),dpi=150)
a=ax[0]; R=31/2048; r=15/1024
for cx,lab in [(33/64,'right ring'),(31/64,'mirror ring  w ↦ 1 − w̄')]:
    a.add_patch(Wedge((cx,0),R,0,360,width=R-r,color='tab:blue' if cx>.5 else 'tab:orange',alpha=.45))
    a.add_patch(Circle((cx,0),R,fill=False,lw=1)); a.text(cx,R+.002,lab,ha='center',fontsize=8)
a.axvline(.5,color='k',lw=1); a.text(.5005,-.03,'Re w = 1/2',fontsize=8)
a.axvline(.5+1/2048,color='tab:blue',lw=.5,ls=':'); a.axvline(.5+63/2048,color='tab:blue',lw=.5,ls=':')
a.set_xlim(.46,.54); a.set_ylim(-.035,.035); a.set_aspect('equal')
a.set_xlabel('Re w'); a.set_ylabel('Im w − (T − 1/512),  T = Dottie height ≈ 4.526×10¹²')
a.set_title('ArchivedDottieRing (annulus width 1/2048):\n15/1024 < |w − (33/64 + i(T−1/512))| < 31/2048\ndisk covers 1/2+1/2048 ≤ Re w ≤ 1/2+63/2048; mirror gives the left ring free',fontsize=9)
# sign test demo on beta(s)=L(s,chi_-4) at low height (method only, not the archived Mellin)
chi=[0,1,0,-1]; beta=lambda s: mp.dirichlet(s,chi)
z0=mp.findroot(beta,mp.mpc(.5,6.02)); a=ax[1]; th=np.linspace(0,2*np.pi,361)
for c,lab,col in [(mp.mpc(.56,float(z0.imag)),'disk beside the line (no zero)','tab:blue'),(mp.mpc(.5,float(z0.imag)),'disk around first zero of β','tab:red')]:
    rad=.04; ph=-mp.arg(beta(c))-mp.pi/2
    vals=[float(mp.im(mp.exp(1j*ph)*beta(c+rad*mp.exp(1j*t)))) for t in th]
    a.plot(th,vals,color=col,label=f'{lab}: max Im = {max(vals):+.4f}')
a.axhline(0,color='k',lw=.7); a.legend(fontsize=8)
a.set_xlabel('angle on the boundary circle'); a.set_ylabel('Im(e^{iφ}·β(w)),  φ chosen at the center')
a.set_title(f'Sign test (archivedMellin_im_le_on_disk), on β(s)=L(s,χ₋₄),\nfirst zero {complex(z0):.4f} (method demo, not the archived Mellin)\nIm ≤ −m on the circle ⇒ |exp(−iM)| ≤ e^(−m) inside ⇒ no zero; around a zero the sign must flip',fontsize=9)
fig.tight_layout(); fig.savefig('gaussian_rings.png'); print('beta zero',z0)
