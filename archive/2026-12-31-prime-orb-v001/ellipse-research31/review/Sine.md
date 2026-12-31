# Independent check of the sine expansion and its bias

I find no error affecting (1) or (2) of [Fold](../exclusive/Fold.md). The double contour is valid with the stated order of the paths. I obtain the same first correction and give a second one below. This is a written review. Its analytic input is the last part of [FixedK](../long/FixedK.md), its arithmetic input the [prime-power table](../../ellipse-inverse30/README.md) and the local population normalizations of [Long](../../ellipse30/Long.md). The provenance for the starting Boolean lemma is [FoldDiscover](../exclusive/FoldDiscover.json) and [FoldBridge](../exclusive/FoldBridge.json). The inert prime rule used there supplies the nonsplit mass entry. It gives no contour or bias theorem.

## Finite reductions

* At prime powers, \(m(p^j)=j+1\) for split p, the even indicator for inert p, and one at 23. Thus the geometric detector forces exactly one split factor to exponent one and permits only ramified and inert extras. Excluding 23 and taking a primitive representation by the second form eliminates those extras. Indeed any inert odd prime makes the form anisotropic modulo that prime by the discriminant, and 2 splits. Then \(a=-1\) identifies the turn. The \(n>1\) convention is appropriate.
* For \(k>0\) even, complementing unitary divisors proves \(2H=0\). The argument would give \(2H(1)=1\) at the empty product, whose log weight is zero anyway. For a dominant block q, its presence forces a zero cutoff and its absence a unit cutoff. The latter subset sum vanishes exactly when there is another block. This is why one-block prime powers have to be priced separately. The prime terms agree, squares cost \(O(\sqrt Z L)\) by integer counting and the remaining powers cost \(O(Z^{1/3}L^3)\).
* In the smallest-block difference a nonzero term implies \(qr/d>e^{-\eta}\) and \(r/(qd)<e^\eta\). Thus \(d^2,r^2<e^\eta n<Z\), and \(q^3\le n\) for at least three blocks. For three ordered blocks \(q<u<v\), the singleton q has cutoff one for large n since \(n/q^2\ge n^{1/3}\). The arguments of the other two singleton cutoffs sum to \(2\log q>0\). Their weights therefore sum to at least one. This proves the nonpositive sign with no lower growth hypothesis on q.
* For the unrestricted sum the cutoff alone forces \(d^2<Z\). Coprimality deletes the Euler factors only on the inner row. The dilation after deletion is \(Z/(de)\), and the main term sums \(P_{0p}(1/p)\), including \(1-1/23\) if applicable. The planar Poisson error for \(t\ge1\) is \(O(L/t)\) with four derivatives, and \(O(L)\) suffices also for \(t<1\). The bound \(4^{\omega(d)}\tau(d)\le\tau_8(d)\) follows at \(p^j\) by equality for \(j=1\) and monotone ratio thereafter. The elementary divisor bound \(\sum_{d<X}\tau_8(d)\ll X(1+\log X)^7\) gives exactly the claimed eighth power. This checks the sign of \(M-\sum_{j\ge1} C_{2j+1}\) by isolating \(C_1\) in the unrestricted sum.
* For \(K=\lceil(1/2-\theta+\delta)L/\log L\rceil\), the factorial majorant has ratio \(O((\log L)/K)=o(1)\) beyond K. Its log including the \(Z L\) prefactor is at most \((1/2+\theta-\delta+o(1))L\). The shell gives \(Z^\theta\le b^{49}\). This is an absolute truncation estimate. The fixed-order asymptotic does not control signs at this growing K.

## The diagonal and the tilted contours

Each local unitary factor is \(1+z(F_p(1+\beta)-F_p(1+\alpha))\). The ordinary Euler factorization leaves a product whose deviations from one are \(O_B(p^{-3/2})\) on \(\Re\alpha,\Re\beta\ge-1/4\), by local power expansion. Its zeros require no logarithm in that region. Near zero it is one on the diagonal, and one can take a local logarithm uniformly for bounded z.

In the inversion, \(W(x)\log(Zx)\) has transform \(L\widehat W+\widehat W'\). The Laplace factor of w is \(J(v)/v\) on the right. As an integral in the two real heights the absolute Jacobian of \((h,v)\) with respect to \((\alpha,\beta)\) is \(1/2\), giving \(J(v)/(\alpha-\beta)\). In particular there is no minus sign from reversing the order of heights. The contours start with the d variable farther right.

The pole is **removable in the difference** wherever both rows have coherent local branches, since \(D_0(\alpha,\alpha)=D_1(\alpha,\alpha)=1\). It is a real issue in either row taken separately. On a single row, crossing it without the residue cannot be justified by claiming \(E_i(\alpha,\alpha)=1\). The prescribed paths keep the gap. During the first move the other line is fixed to the right. During the second the equal-height real gap is at least \(2/L\), including at the closing edges. If the heights differ by less than \(1/(2L)\), the slope bound two still leaves at least \(1/L\) in real separation. Otherwise the imaginary separation suffices. The kink at zero is to the right of each branch point. No branch winds onto another sheet.

The pole-free disk and zero count in FixedK give the claimed log derivative bound after narrowing the zero-free region, with the simple pole removed at bounded height. Integrating horizontally costs \(O(\log L)\) in the Euler logarithm through height \(T=L\), away from the fixed disk at zero. Within it one uses the slit power explicitly. The resulting polynomial loss is harmless since a large height in either original variable forces a large height in at least one of h or v. Beyond the kink scale \(c_1/(4\log(3+L))\) the exponential gains \(\exp(-c L/\log L)\) up to constants. In scaled coordinates the local paths stay a fixed distance from zero and one another. Hence fixed-order Taylor expansion, extension of the rays, differentiation and integration by parts all have exponentially integrable majorants, uniform on compact z disks.

## The core and an independent second coefficient

Write \(A=L\alpha,\ B=L\beta,\ S=(A+B)/2,\ V=(A-B)/2\). For the tilted core \(K_z(u,v)\), adding the two integrand derivatives removes the differentiated denominator. The powers contribute
\[
 z(A^{-1}-B^{-1})A^z B^{-z}/(A-B)=-z A^{z-1} B^{-z-1}.
\]
The integrated derivatives vanish because the pieces match at each vertex and decay at the remote ends. Separate the last two reciprocal-gamma integrals, both oriented from the lower left to the upper left. This gives
\[
 (u+v)K_z(u,v)=\frac{z u^{-z}v^z}{\Gamma(1-z)\Gamma(1+z)}
 =\frac{\sin\pi z}{\pi}(v/u)^z.
\]
No factor of 2 remains at \(u=v=1/2\). The regular row has core exponent zero so **all** polynomial insertions vanish there. For the singular row the values of insertions \(1,S,V,S^2,SV,V^2\) at that point are respectively
\[
 1,\quad -1,\quad -2z,\quad 2,\quad 4z,\quad 4z^2
\]
times \(\sin(\pi z)/\pi\), by applying \((\partial_u\pm\partial_v)/2\). These identities include integral z by continuity.

Define \(f_p(h)=F_{0p}(1+h),\ g(h)=hF_0(1+h)/R\), and
\[
 D(h)=\sum_p -f'_p(h)(1-1/f_p(h))-g'(h)/g(h),\qquad
 D=D(0),\qquad B_2=\sum_p f'_p(0)^2 .
\]
The differentiated sums converge absolutely near zero. Set \(m_2=\int t^2 w'(t)\,dt\), \(w_1=\widehat W'(1)\), \(w_2=\widehat W''(1)\). With \(h=S/L,\ v=V/L\), the logarithm of the arithmetic regular factor is
\[
 2zD v+2z D'(0)hv-2z^2 B_2 v^2+O_B((|h|+|v|)^3).
\]
Indeed the log of the local bracket begins with \(-2zf'_p(h)v-2z^2 f'_p(h)^2v^2\), while the Euler correction contributes \(2zf'_p(h)v/f_p(h)\) and no quadratic in v. The g ratio gives \(-2zg'(h)v/g(h)\). Exponentiating adds \(2z^2D^2 v^2\). The other factors give
\[
 1+w_1(S+1)/L+w_2(S^2/2+S)/L^2,\qquad
 1+m_2 V^2/(2L^2)
\]
through this order. Using the insertion list gives
\[
 Q_1=-4Dz^2,\qquad
 Q_2=(4D w_1+8D'(0)+2m_2)z^2+8(D^2-B_2)z^4 .
\]
In particular the apparent pure second moment of W cancels. For fixed odd \(k\ge3\), the first **relative** bias of \(C_k\) is positive, \(4D k(k-1)/(\pi^2 L)\). The signed \(C_3/Z\) starts at \(-\pi^2/6-4D/L\). For fixed truncation r the first omitted sign is \((-1)^{r+1}\) by decreasing magnitudes beyond the first omitted index. Thus odd r gives an eventual upper bound. This concerns the signed force before subtracting Z, or equivalently both sides after subtracting Z.

## Short rational checks on the bias

Using [Moment.json](../obstruction/Moment.json), \(0.155<C_0^*/R<0.156\) and \(-(\log g)''(0)<0.049\). I obtained
\[
 5.526<D<5.765,\qquad D'(0)<-18.38,\qquad B_2>36.85 .
\]
Here are reproduction details of the exact rational bounds. For primes up to 97 take \((e,k)=(1,2),(2,1),(1,1)\) according as \(p^{11}\bmod23\) is \(1,-1,0\). Set \(t=p^{-e}, f=(1-t)^{-k}, l=\log p,\ a=kel\,tf/(1-t),\, b=ael(1+kt)/(1-t)\). Then \(-f'_p(0)=a,\ f''_p(0)=b\). Bound each log by writing \(p=2^j r,\ 1\le r<2\), substituting
\[
 \ell(r)=2\sum_{i=0}^{13}\frac{((r-1)/(r+1))^{2i+1}}{2i+1}
\]
for both logs in \(j\log2+\log r\), and adding \(10^{-12}\) for the upper endpoint by the geometric remainder. The bounds from summing \(a(1-1/f)\) through 97 and subtracting the Laurent interval are \(5.526066\) and \(5.527067\) rounded outward. All remaining terms are nonnegative and at most \(4.13\log p/p^2\) by the local factors. The sum over integers above 97 costs at most \(4.13(1+\log97)/97\). Just p equal to 2 and 3 give \(\sum a^2>36.85917\) and \(0.049-\sum[b(1-1/f)+a^2/f^2]<-18.38234\). The omitted terms strengthen both inequalities. Hence the quartic coefficient in \(Q_2\) is below \(-28\). The quadratic coefficient is negative if \(\eta\le8\), since \(w_1<0\) and \(m_2\le\eta^2\).

The rational arithmetic used integer fractions. No contour quadrature, independent build or growing-order estimate is claimed in this review.
