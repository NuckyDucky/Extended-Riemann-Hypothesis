"""Post-fit diagnostic on the continuous Gaussian convolution. Floating data are not interval bounds."""
import math,json
from pathlib import Path
import numpy as np
from fit import M,inputs,h
L=math.log(2)
def corrections():
    p,c=inputs()
    a=[]
    for prime,mv in zip(p,c):
        prime=int(prime)
        if prime>2**21:break
        v=prime
        for k in range(1,43):
            if v>=2**42:break
            if k>1 or mv==4:
                tr=[2*int(k%2==0),2,2 if k%3==0 else -1,2 if k%3==0 else -1,1][mv]
                if tr:a.append((math.log(v),tr*math.log(prime)/math.sqrt(v)))
            v*=prime
    return np.array(a).T
def grid():
    truth=np.zeros(42*M+4)
    through=0
    for k in range(1,38):
        path=Path(f'word{k}.txt')
        if not path.exists():break
        lines=path.read_text().splitlines()
        if len(lines)!=3 or len(lines[2].split())!=M+4:break
        truth[k*M-1:(k+1)*M+3]+=np.fromstring(lines[2],sep=' ')
        through=k+1
    t,v=corrections()
    j,f=np.divmod(t/h,1)
    power=np.zeros_like(truth)
    for i,w in enumerate([-f*(1-f)*(2-f)/6,(1+f)*(1-f)*(2-f)/2,(1+f)*f*(2-f)/2,-(1+f)*f*(1-f)/6]):
        power+=np.bincount(j.astype(int)+i-1,v*w,minlength=len(power))
    return truth,power,through
def kernel(sigma):
    # h_u(t) for s=u-t, integrated over the original half-window.
    def F(s):return .5*math.erfc(s/(sigma*math.sqrt(2)))
    def H(s):
        t=s-sigma*sigma/2
        z=F(t-L)-F(t) if t>0 else F(-t)-F(L-t)
        return math.exp(-s/2+sigma*sigma/8)*z
    return np.array([H(j*h) for j in range(-6*M,6*M+1)])
def convolution(a,w):
    n=2**19
    assert len(a)+len(w)<n
    return np.fft.irfft(np.fft.rfft(a,n)*np.fft.rfft(w,n),n)[6*M:][:len(a)]
def run():
    truth,power,through=grid()
    b=json.loads(Path('refined.json').read_text())
    g0=np.array([a['numerator']/b['denominator'] for a in b['rows']])
    g1=np.loadtxt('frequencies.txt')
    info={}
    for sigma,guard in [(.1,2),(.2,4)]:
        w=kernel(sigma)
        # Leave >13 standard deviations on the right, with no future-prime leakage.
        idx=np.arange(26*M,(through-guard)*M,M//128)
        if not len(idx):continue
        u=h*idx
        y=convolution(truth,w)[idx]
        base=convolution(power,w)[idx]+L*np.exp(-u/2+sigma**2/8)+np.exp(-1.5*u+9*sigma**2/8)
        def forecast(g):
            rho=.5+1j*g
            return base+2*(np.exp(1j*np.outer(u,g))@(-np.expm1(-L*rho)/rho*np.exp(-.5*(sigma*g)**2))).real
        z=forecast(g0)
        f=forecast(g1)
        info[str(sigma)]=dict(points=len(idx),through_exclusive=through-guard,
            refined_max_abs=float(max(abs(z-y))),refined_rms=float(np.mean((z-y)**2)**.5),
            frozen_frequencies_max_abs=float(max(abs(f-y))),correlation=float(np.corrcoef(y,z)[0,1]))
        np.savetxt(f'continuous-{sigma}.tsv',np.c_[u/L,y,f,z,base,y-z],delimiter='\t',
              header='log2x\tprime_grid\toriginal_frequencies\trefined\tpower_and_gamma\trefined_residual')
    Path('continuous.json').write_text(json.dumps(info,indent=2))
    print(info)
if __name__=='__main__':run()
