# Two intersecting strips for signed integer tests

**Derivation for independent checking.** The prompt for this argument is §11.1 of [Bulgaru, Rank Costs of the Tensor Swap and Its Secant Loci](https://hexagonmath.org/pdf/2612.00814v3#page=46). In that work two successive flags yield a residual rank estimate over a field. The question here is whether two strips can carry bounded integer annihilators at the same time. This version uses counting in two integer boxes.

Let \(N=2^w\). Collect all ordinary factors \(U_i(a,b)V_i(c,d)\) of one class into a list of length \(q\), and all reflected factors \(A_i(a,d)B_i(b,c)\) of the other into a list of length \(p\). Every integer factor has absolute value at most \(N\) for signed legal columns by the two adjacent table contractions.

Choose \(m\) different letters \(d_k\). Take integer vectors \(x_l(a)\), in decreasing index order. All must vanish against every \(A_i(\cdot,d_k)\). The next vector must also vanish at the already selected pivots \(c_j\), \(l<j\). Choose any nonzero coordinate \(c_l\) of the new vector. These are at most \(pm+m\) equations in \(N\) variables with row one-norm at most \(N^2\). For \(H_x=N^b\) it suffices that
\[
 (b+2)(pm+m)\le bN.
\]
The selected coordinates are distinct. No inverse matrix is used.

Introduce vectors \(Y_k(a)\) and \(G_l(b)\) of coefficients, with each \(G_l(d_k)=0\). Define
\[
 F(a,b)=\sum_kY_k(a)[b=d_k]+\sum_lx_l(a)G_l(b).
\]
Impose the following homogeneous equations.

* Pair \(F\) with each \(U_i\), giving \(q\) equations.
* For \(j\le k\), pair \(Y_j\) with every \(A_i(\cdot,d_k)\).
* For \(j\le l\), pair \(G_j\) with every \(B_i(\cdot,c_l)\).
* Impose the \(m^2\) zero entries of \(G\) explicitly if all \(2Nm\) coefficients are kept.

The total number is \(q+p\,m(m+1)+m^2\). The ordinary coefficients cost at most \(N^{b+2}\) each. The row one-norm is at most \(N^{b+5}\) since \(2Nm\le N^3\). Hence it suffices to have
\[
 (h+b+5)(q+p\,m(m+1)+m^2)\le 2hNm.
\]

A nonzero solution of height \(N^h\) chooses its own output column. If some \(Y_k\) survives, use the last such \(k\) and a letter \(c\) with \(Y_k(c)\ne0\). At \((c,d_k)\) all reflected factors pair to zero by the triangular constraints and by the common kernel for \(x_l\). The identity reads \(Y_k(c)\). Otherwise take the last surviving \(G_l\) and any \(d\) with \(G_l(d)\ne0\). At \((c_l,d)\), the triangular constraints on \(G\) kill every reflected reading. The identity reads \(x_l(c_l)G_l(d)\) because all earlier vectors vanish at that pivot. The resulting singleton-column test has height at most \(N^{h+b+2}\).

## Five quarters and beyond

The checked [one-strip result](PrimeOrbFifths29.lean) has limiting slope \(5/4\) by [the profile comparison](review/Ordered.md). Two strips change the aspect-ratio sum. At gap \(i\), let \(q=\sum_{v_j\le i}4^{v_j}\), \(p\le\sum_{v_j>i}4^{w-v_j}\). Write \(L=q/4^i,\ R=p/4^{w-i-1}\). The previous continuous obstruction was \(LR\ge2\). Two strips need \(LR<4\) with margin away from small dimensions.

For a trial \(3/2\) slope, maximize \(2|S|^2+c|S|-6\sum_{j\in S}v_j\), \(c\) odd. Write \(4|S|+c=6i+a\) with \(a=1,3,5\). The two sides satisfy \(2n^2\le 6\sum d+an\) with \(d=i-v_j\) on the left, \(d=v_j-i-1\) and \(6-a\) on the right. Thus the tent bound is \(\lfloor(6h+a)^2/48\rfloor\), with additional rounding of the integer occupancy available. Choosing \(c=6k+1\) or \(6k+1+6s\) moves the optimum by at least \(s\) positions, so trimming the ends and middle costs only a bounded number of widths. For \(\lambda=4^i/N\), the ratio \(m/\lambda\) controls \(q/(mN)\le L\lambda/m\) and \(pm/N\le Rm/(4\lambda)\). These constants and all integrality thresholds require verification.
