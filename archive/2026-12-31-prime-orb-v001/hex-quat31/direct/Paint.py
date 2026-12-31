"""Dottie normalized axes and ordered path only, on frozen Mellin data.
Re-extract a complex window up to one common factor. No spectral inputs.
"""
from Measured import A,arb,acb,I,bar,mul,load,obs,recover,lift,unpack
import json

def record(channels):
    Q=channels[0][0]
    assert abs(Q)>0
    current=(acb(1),acb(0))
    path=[current]
    root2=arb(2).sqrt()
    for channel in channels:
        for P in channel:
            cross=P*Q.conjugate()
            p,q=abs(P)**2,abs(Q)**2
            D=p+q
            X,Y,Z=2*cross.real/D,(p-q)/D,-2*cross.imag/D
            assert (X**2+Y**2+Z**2).contains(1)
            step=(acb(1,X)/root2,acb(Y,Z)/root2)
            current=mul(current,step)
            path.append(current)
    return path

def replay(path):
    recovered=[]
    for a,b in zip(path,path[1:]):
        w,v=mul(bar(a),b)
        assert (w.real*arb(2).sqrt()).contains(1)
        X,Y,Z=[arb(2).sqrt()*f for f in (w.imag,v.real,v.imag)]
        assert 1-Y>0
        recovered.append(acb(X,-Z)/(1-Y))
    size=len(recovered)//3
    return [recovered[j*size:(j+1)*size] for j in range(3)]

tests=[]
for batch in load('Measured.json'):
    N=batch['N']
    paths=obs(load(f'Repeat{N}.json'))
    trace=record(paths)
    recovered=replay(trace)
    for orig,new in zip(paths,recovered):
        for x,y in zip(orig,new):
            assert (x/paths[0][0]).overlaps(y)
    for row in batch['estimates']:
        n=row['n']
        for j,tag in enumerate(('pi','e')):
            s=list(zip(recovered[0],recovered[1+j]))[:2*n+2]
            z,w=recover(s,n)
            result=lift(z,w,A[j],N)
            assert result['k']==row[tag]['k']
            assert unpack(result['u']).overlaps(unpack(row[tag]['u']))
            tests.append((N,n,tag))
print(json.dumps(dict(windows=5,ordered_steps=150,quaternion_comparisons=len(tests),
                      checks='same lift and overlapping root enclosure',status='PASS')))

