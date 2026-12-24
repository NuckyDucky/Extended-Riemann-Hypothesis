# Dottie spire, rendered from Nick's ordered map: step L (P,Q) = (exp(L Q), exp(-L P)), start (1,1).
# Window as in renderer/render_spire.py: x in [-0.14,0.14], y in [0.505,0.745]; mirror via -conj(L).
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
nx,ny=351,601; x=np.linspace(0,.14,nx); y=np.linspace(.745,.505,ny)
L=(x[None,:]+1j*y[:,None]).ravel()
p=np.zeros_like(L); q=np.zeros_like(L)   # exponents: P=exp(p), Q=exp(q)
def ex(e):
    big=e.real>700
    out=np.exp(np.where(big,0,e)); 
    return out,big
def step(p,q):
    with np.errstate(all='ignore'):
        Q,bq=ex(q); P,bp=ex(p)
        np_=L*Q; nq=-L*P
        dp=L*np.exp(1j*q.imag); dq=-L*np.exp(1j*p.imag)
        np_=np.where(bq,np.where(dp.real<0,-1e300+0j,np.nan),np_)
        nq=np.where(bp,np.where(dq.real<0,-1e300+0j,np.nan),nq)
    return np_,nq
for _ in range(3000): p,q=step(p,q)
with np.errstate(all='ignore'):
    S0=np.stack([np.exp(p),np.exp(q)]); per=np.zeros(L.size,int)
    for k in range(1,257):
        p,q=step(p,q); S=np.stack([np.exp(p),np.exp(q)])
        hit=(per==0)&(np.abs(S-S0).max(0)<1e-8); per[hit]=k
per=per.reshape(ny,nx); full=np.concatenate([per[:,1:][:,::-1],per],1)
img=np.zeros(full.shape+(3,))
cm=plt.get_cmap('turbo'); m=full>0
img[m]=cm((np.log2(full[m])%8)/8)[:,:3]
fig,ax=plt.subplots(figsize=(9,8.6),dpi=150)
ax.imshow(img,extent=[-.14,.14,.505,.745],aspect='auto')
Y=0.509863605523; ax.axhline(Y,color='w',lw=.6,ls='--'); ax.text(-.135,Y+.003,'Dottie fold  Y≈0.509864  (cos d = d)',color='w',fontsize=8)
ax.axvline(0,color='w',lw=.4,alpha=.5); ax.text(.003,.735,'centerline L = i·(u/cos u)e^{-u tan u}',color='w',fontsize=8)
ax.set_xlabel('Re L'); ax.set_ylabel('Im L')
ax.set_title('Dottie spire: period of (P,Q) ↦ (e^{LQ}, e^{-LP}) from (1,1)\ncolor = log₂(period) mod 8; black = no period ≤256 found (not an escape certificate)',fontsize=9)
fig.tight_layout(); fig.savefig('dottie_spire.png')
u,c=np.unique(full[full>0],return_counts=True); print('resolved',m.mean(),'top periods',sorted(zip(c,u))[-6:])
