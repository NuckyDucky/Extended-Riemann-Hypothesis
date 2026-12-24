import mpmath as mp
mp.mp.dps=40
d=mp.findroot(lambda x: mp.cos(x)-x, 0.74)
L=1j*mp.e**(-mp.sin(d))
# fixed points of F: P=exp(LQ), Q=exp(-LP); for L=iy try the symmetric ansatz Q=conj(P)
f=lambda P,Q: [P-mp.e**(L*Q), Q-mp.e**(-L*P)]
P,Q=mp.findroot(f,(mp.mpc(0.9,0.4),mp.mpc(0.9,-0.4)),tol=1e-24,maxsteps=400)
z1,z2=L*Q,-L*P
par=L*mp.e**z1*(-L)*mp.e**z2           # in-slice: product over the two half-steps (P-chain of F^2)
s=lambda z: mp.e**z.real*mp.sin(z.imag)/z.imag
perp=L*s(z1)*(-L)*s(z2)
print("Dottie d =",mp.nstr(d,15)," L* =",mp.nstr(L,15))
print("fixed point P =",mp.nstr(P,15)," Q =",mp.nstr(Q,15))
print("in-slice multiplier of F^2 =",mp.nstr(par,15),"  |.| =",mp.nstr(abs(par),15))
print("transverse multiplier of F^2 =",mp.nstr(perp,15),"  |.| =",mp.nstr(abs(perp),15))
print("Im z1, Im z2 =",mp.nstr(z1.imag,15),mp.nstr(z2.imag,15))
