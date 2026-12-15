"""Blind fit from cylinder moves, the degree-two completion, and zero-free bookkeeping at p=23.
Uses no zero table, line evaluator, test scores or primes past 2^25.
"""
from pathlib import Path
import math, numpy as np, hashlib
M=8192
h=math.log(2)/M
T=25*math.log(2)
def inputs():
    word=np.concatenate([np.fromfile(f'word{k}.bin','<u4') for k in range(1,25)])
    p=(word>>3).astype(np.int64)
    assert len(p)==2063689 and np.all(np.diff(p)>0) and p[-1]<2**25
    return p,(word&7).astype(int)
def extra():
    # Missing Euler impulses. A turn cubed is fixed and a swap squared is fixed.
    primes,moves=inputs()
    pairs=[]
    for p,c in zip(primes,moves):
        if p>2**19:break
        p=int(p)
        m=p
        for r in range(1,39):
            if m>=2**38:break
            if r>=2 or c==4:
                tr=[2*int(r%2==0),2,2 if r%3==0 else -1,2 if r%3==0 else -1,1][c]
                if tr:pairs.append((m,tr*math.log(p)))
            m*=p
    return np.array(sorted(pairs)).T
def curve():
    p,c=inputs()
    m,b=extra()
    mask=m<2**25
    n=np.r_[p,m[mask]]
    v=np.r_[-np.array([0,2,-1,-1,0])[c]*np.log(p),-b[mask]]/np.sqrt(n)
    j,f=np.divmod(np.log(n)/h,1)
    events=np.zeros(25*M+3)
    for i,w in enumerate([-f*(1-f)*(2-f)/6,(1+f)*(1-f)*(2-f)/2,(1+f)*f*(2-f)/2,-(1+f)*f*(1-f)/6]):
        events+=np.bincount(j.astype(int)+i-1,v*w,minlength=len(events))
    u=np.arange(1,25*M+1)*h
    window=(1+np.cos(np.pi*u/T))/2
    # gamma finite part, normalized by the transform's central height T
    a=-np.expm1(-u)
    const=np.log(np.sqrt(23)/(2*np.pi))-np.euler_gamma+h*(np.sum(np.exp(-u)/a)-.25)+np.exp(-T)
    x=np.r_[const,window*(events[1:len(u)+1]-h/(2*np.sinh(u/2)))]
    x[-1]=0
    count=2**22
    dt=2*np.pi/(h*count)
    y=np.fft.rfft(x,n=count).real[:int(58/dt)]*(2/T)
    t=np.arange(len(y))*dt
    np.savetxt('spectrum.tsv',np.c_[t,y],delimiter='\t',header='t\tresponse')
    return t,y
def K(x):
    z=T/np.pi*x
    return np.sinc(z)+.5*(np.sinc(z+1)+np.sinc(z-1))
def residual(t,y,g):
    return y-K(t[:,None]-g).sum(1)-K(t[:,None]+g).sum(1)
def optimize(t,y,g,rep):
    # Fixed amplitude, symmetric frequencies, center taper to keep the top edge local
    w=np.clip((t[-1]-t)/2,0,1)
    for _ in range(rep):
        z=t[:,None]-g
        eps=1.e-6
        J=(K(z-eps)-K(z+eps))/(2*eps)
        j=J*w[:,None]
        step=np.linalg.solve(j.T@J+np.eye(len(g))*.001,j.T@residual(t,y,g))
        g=np.sort(g+np.clip(step,-.08,.08))
        if max(abs(step))<1.e-10:break
    return g
def fit():
    t,y=curve()
    g=[]
    r=y.copy()
    for i in range(190):
        j=r.argmax()
        if r[j]<.52:break
        offset=(r[j-1]-r[j+1])/(2*(r[j-1]+r[j+1]-2*r[j])) if 0<j<len(r)-1 else 0
        x=t[j]+offset*t[1]
        g.append(x)
        r-=K(t-x)+K(t+x)
    np.savetxt('initial.txt',g)
    g=np.sort(g)
    g=optimize(t,y,g,24)
    r=residual(t,y,g)
    for _ in range(8):
        j=r.argmax()
        if r[j]<.59 or t[j]>54:break
        g=optimize(t,y,np.r_[g,t[j]],20)
        r=residual(t,y,g)
    np.savetxt('all.txt',g)
    g=g[g<50]
    np.savetxt('frequencies.txt',g,fmt='%.12f')
    print('Peaks below 50:',len(g),'max absolute residual below 50:',max(abs(r[t<50])))
    print(g[:10],g[(g>=34)&(g<39)])
    print('FROZEN',hashlib.sha256(Path('frequencies.txt').read_bytes()).hexdigest())
if __name__=='__main__':fit()
