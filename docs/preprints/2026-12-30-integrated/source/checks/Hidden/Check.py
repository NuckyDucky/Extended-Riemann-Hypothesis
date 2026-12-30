"""Rigorous finite bounds for the two towers. Run with python-flint 0.9.0."""
from decimal import Decimal
from flint import arb, acb, ctx, fmpq

if not __debug__:
    raise RuntimeError("Assertions are required")
ctx.prec = 4096
pi = arb.pi()
log10 = arb(10).log()
count = 0


def check(label, value, digits):
    """Contain the entire ball in an open rounding interval."""
    global count
    x = Decimal(digits)
    radius = Decimal(5).scaleb(x.as_tuple().exponent - 1)
    lo = fmpq(*(x - radius).as_integer_ratio())
    hi = fmpq(*(x + radius).as_integer_ratio())
    assert value > arb(lo) and value < arb(hi), (label, value.str(18))
    print(label, value.str(18), "rounded", digits)
    count += 1


def nearest(x):
    k = (x + arb(1)/2).floor().unique_fmpz()
    assert k is not None and abs(x - k) < arb(1)/2
    return k


def theta(n):
    return (2*n-1)*pi/2


t = [acb(1), acb(0, 1)]
for n in range(2, 7):
    t.append((acb(0, theta(n)) * t[-1]).exp())
p = [acb(1), acb(0, 1)]
for n in range(2, 16):
    p.append((acb(0, (-1)**(n+1)*pi/2) * p[-1]).exp())

check("T2", t[2].real, "0.00898329")
for n, real, imag in [(3,"0.997512","0.0704961"), (4,"-0.0125998","-0.460465"),
                      (5,"660.976","-118.998"), (6,"-3.77381e892","-8.46506e892")]:
    check("Re T"+str(n), t[n].real, real)
    check("Im T"+str(n), t[n].imag, imag)
check("abs T6", abs(t[6]), "9.26817e892")

for n in range(3, 8):
    d = -theta(n)*t[n-1].imag/log10
    turns = (2*n-1)*t[n-1].real/4
    q = nearest(turns)
    phi = (turns - q)*(2*pi)
    print("level", n, "digits in |q|",len(str(abs(q))), "phi",phi.str(18), "d", d.str(18))
    if n in (4,5,6,7):
        check("d"+str(n), d, {4:"-0.336641",5:"2.82711",6:"892.967",7:"7.50719e893"}[n])
    if n in (3,4,5,7):
        check("phi"+str(n), phi, {3:"0.0705546",4:"-1.59815",5:"-0.178125",7:"-2.84955031505"}[n])
assert q < 0 and len(str(abs(q))) == 894
check("abs Phi7", -turns*(2*pi), "7.70625e893")
check("cos phi7", phi.cos(), "-0.957658")
check("sin phi7", phi.sin(), "-0.287909")
check("d8 scaled", -theta(8)*phi.sin()/log10, "2.94612")
check("Phi8 scaled", theta(8)*phi.cos(), "-22.5643")
check("log offset", (-theta(8)*phi.cos()).log()/log10, "1.35342")

# Obtain the length of the turn count at level eight without materializing it.
j = d.floor().unique_fmpz()
assert j is not None
fraction = d - j
u = (fraction*log10).exp()*(-15*phi.cos()/4)
assert fraction > arb(fmpq(24051,100000)) and fraction < arb(fmpq(24052,100000))
assert u > arb(fmpq(6248,1000)) and u < arb(fmpq(6249,1000))
print("d7 fractional part", fraction.str(18), "normalized absolute turns at 8", u.str(18))
b = (u.log()/log10).floor().unique_fmpz()
assert b is not None and u > arb(10)**int(b)+arb(1)/1000
assert u < arb(10)**(int(b)+1)-arb(1)/1000 and j > 4
print("digits in |q8| minus floor(d7)", b+1)
print("bits for phi7",phi.rel_accuracy_bits())

for n, real, imag in [(7,"0.00536824","-0.000671834"),(8,"0.998910","-0.00842342")]:
    check("Re P"+str(n),p[n].real,real)
    check("Im P"+str(n),p[n].imag,imag)
check("abs P7",abs(p[7]),"0.00541012")
check("linear term",pi*abs(p[7])/2,"0.00849819")
for n, digits in enumerate(["0.00849369","0.0134305","0.102554","0.162624",
                            "1.19543","21.5912","2870.02","4.23289e525"]):
    check("gap "+str(n), abs(p[n+8]-p[n]),digits)
print(count,"strict rounding intervals verified")

