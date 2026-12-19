"""S3 cylinder, finite displayed data. Numerical checks, with no zero inputs.
Run in any folder using Python 3 and NumPy. Writes paint-data.json beside this file.
"""
from pathlib import Path
from math import exp, log
import json
import numpy as np
from numpy.fft import fft, ifft
from check_filter import density_grid, primes, classes, traces

BETA=.1
B=BETA*(1-exp(-BETA))
LIMIT=2_000_000
XMAX=5.
CHANGE=np.array([[1,1,2],[1,-1,0],[1,1,-1]]).T/6

def powers():
    p=primes(LIMIT)
    c=np.array([classes(int(q)) for q in p])
    out=[]
    for j in range(1,1+int(log(LIMIT)/log(2))):
        use=j*np.log(p)<=log(LIMIT)+1e-12
        a=p[use]
        w=traces(a,c[use],j)@CHANGE
        assert np.all(w>=-1.e-15)
        w=np.where(abs(w)<1.e-15,0.,w)
        assert np.max(abs(w@[1,3,2]-1))<1.e-12
        out.append(np.column_stack((a,np.full(len(a),j),j*np.log(a),w)))
    return np.concatenate(out)

def spread(u,w,n):
    # Deposit each arithmetic impulse on a six-point interpolation stencil.
    k=np.floor(u).astype(int)
    t=u-k
    grid=np.zeros((3,n))
    for a in range(-2,4):
        weight=np.ones(len(k))
        for b in range(-2,4):
            if a!=b: weight*=((t-b)/(a-b))
        for d in range(3):
            grid[d]+=np.bincount((k+a)%n,weight*w[:,d],minlength=n)
    return grid+grid[:,(-np.arange(n))%n]

def samples(rows,n,limit):
    x,t,ghat,m=density_grid(n,32)
    dx=x[1]
    g=ifft(ghat).real
    g[abs(x)>8.]=0.
    assert np.min(g)>-1.e-14
    g=np.maximum(g,0)
    g/=g.sum()
    a=g*(2*np.sinh(x/4)**2)
    assert abs(a.sum()-(m-1))<1.e-12
    a/=a.sum()
    r=exp(-BETA/2)
    Hhat=(1+r*r-2*r*np.cos(t*BETA))/(.25+t*t)
    pick=np.rint(np.linspace(0,XMAX,321)/dx).astype(int)
    assert abs(x[pick]-np.linspace(0,XMAX,321)).max()<1.e-10
    data=[]
    for low in (0,23):
        re=rows[(rows[:,0]>low)&(rows[:,2]<=log(limit)+1.e-12)]
        p,j,y=re[:,:3].T
        w=(np.log(p)*np.exp(-y/2))[:,None]*re[:,3:]
        arr=fft(spread(y/dx,w,n))
        for kernel in (g,a):
            h=fft(kernel).real*Hhat
            mass=(kernel*np.cosh(x/2)).sum()
            pred=ifft(arr*h).real[:,pick].T/dx
            pred-=B*mass*np.cosh(x[pick]/2)[:,None]/3
            data.append(pred)
    return np.array(data)

def main(output=None):
    rows=powers()
    A=samples(rows,16384,600_000)
    D=samples(rows,32768,LIMIT)
    print('Grid/truncation comparison',np.max(abs(A-D)))
    print('All-prime average, largest absolute turn excess',np.max(abs(D[0,:,2])))
    print('min/max for each [identity, swap, turn]')
    for s,y in zip(('g','square paint','g above 23','square paint above 23'),D):
        print(s, y.min(0), y.max(0))
    assert np.max(abs(A-D))<1.e-8 and np.max(abs(D[0,:,2]))<1.e-11
    assert np.max(D[0,:,:2])<0 and np.max(D[2])<0
    assert D[1,:,2].min()<0<D[1,:,2].max()
    marks=[]
    for p,j,y,e,s,t in sorted(rows[rows[:,2]<=XMAX+BETA],key=lambda r:r[2]):
        marks.append([int(p),int(j),round(e*6),round(s*6),round(t*6)])
    data=dict(beta=BETA,xmax=XMAX,marks=marks,values=np.round(D,13).tolist())
    if output is not None:
        with Path(output).open('x', encoding='utf-8') as stream:
            json.dump(data, stream, separators=(',',':'))
    for z in (0,1,2,3,4,5):
        print('x',z,'painted turn',D[1,z*64,2])

if not __debug__:
    raise RuntimeError('Enable assertions to run this check.')

if __name__=='__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, help='Create a new JSON file of plot samples')
    main(parser.parse_args().output)
