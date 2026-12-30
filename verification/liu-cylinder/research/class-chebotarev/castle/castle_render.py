import numpy as np, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
d=np.load('castle_map.npz'); per=d['period']; lp=d['lpar']; lq=d['lperp']; nn=d['nneg']; x0,x1,y0,y1=d['extent']
ok=per>0
fig,ax=plt.subplots(1,3,figsize=(21,6.4),constrained_layout=True)
pc=np.where(ok,np.log2(np.maximum(per,1)),np.nan)
im=ax[0].imshow(pc,extent=[x0,x1,y0,y1],cmap='turbo',aspect='auto'); ax[0].set_title('Spire: paired period (log2), gray = unresolved')
ax[0].set_facecolor('0.6'); plt.colorbar(im,ax=ax[0],fraction=0.04)
eps=np.where(ok,np.where(nn%2==1,1.0,0.0),np.nan)
base=np.where(ok,(np.log2(np.maximum(per,1))%1.0+0.0),np.nan)
rgb=np.zeros(per.shape+(3,)); rgb[...]=0.6
c=plt.cm.turbo(np.nan_to_num(pc)/8.0)[...,:3]
rgb[ok]=0.35*c[ok]+0.65*np.array([1,1,1])
rgb[ok&(nn%2==1)]=np.array([0.75,0.08,0.10])
ax[1].imshow(rgb,extent=[x0,x1,y0,y1],aspect='auto'); ax[1].set_title('Castle label: transverse sign eps = (-1)^N_neg (red = -1)')
dep=np.where(ok,(lp-lq)/np.log(10),np.nan)
im=ax[2].imshow(np.log10(np.maximum(dep,1e-6)),extent=[x0,x1,y0,y1],cmap='magma',aspect='auto',vmin=-4,vmax=3)
ax[2].set_title('Transverse depth log10( log10|lam_par| - log10|lam_perp| )'); ax[2].set_facecolor('0.6'); plt.colorbar(im,ax=ax[2],fraction=0.04)
ys=np.exp(-np.sin(0.7390851332151607))
for a in ax: a.set_xlabel('Re L'); a.set_ylabel('Im L'); a.plot([0],[ys],marker='*',color='white',mec='k',ms=12)
fig.suptitle('Quaternion extension of the Dottie spire: the slice C_i is invariant; perpendicular directions carry a third label',fontsize=13)
plt.savefig('castle_labels.png',dpi=110)
