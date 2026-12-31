"""Finite chart, lift and decoding test. Run with assertions enabled."""
from fractions import Fraction as F

def quartic(x, v=1):
    return 961000*x**4-1039740*x**3*v-1810543*x*x*v*v+644010*x*v**3+1813853*v**4

def roots(p,r):
    assert (r*r+1)%p==0
    return [x for x in range(p) if ((310+930*r)*x*x-(579+366*r)*x+277-1318*r)%p==0]

def lifts(p,x):
    return [y for y in range(x,p*p,p) if quartic(y)%(p*p)==0]

assert quartic(51,26)==7414**2*5*41*101
assert quartic(2,3)==5**2*41*101*1033
assert quartic(9,5)==370**2*5165
assert 2*2**2+2*3+3*3**2==41 and 3*pow(2,-1,9)%9==6
for p in (41,101):
    for h,d in ((51,26),(2,3)):
        x=h*pow(d,-1,p)%p
        assert quartic(h,d)%p==0 and quartic(h,d)%(p*p)
        print(p,(h,d),x,lifts(p,x))
assert roots(41,32)==[13] and roots(41,9)==[8,28]
assert not lifts(41,13) and len(lifts(41,28))==len(lifts(41,8))==1
assert (quartic(13)//41)%41!=0
print('41 repeated residual', (quartic(13)//41)%41)
assert roots(457,109)==[40] and not roots(457,348) and not lifts(457,40)
assert len(lifts(23,4))==23 and all(quartic(4+23*t)%23**3 for t in range(23**2))
for a,b in ((1,0),(0,1),(-1,0),(0,-1)):
    g,d=F(a+b,2),F(a-b,2)
    assert g*g+d*d==F(1,2)
    for c in (-7,0,5):
        y,z=c*g,c*d
        assert 2*(g*y+d*z)==c
        assert y*y+z*z==F(c*c,2)
print('PASS')
