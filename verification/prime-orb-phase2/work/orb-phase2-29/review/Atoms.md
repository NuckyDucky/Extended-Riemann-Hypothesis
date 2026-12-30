# Atom bounds for random ternary square contractions

Private written proof. Use virtual dimensions \(1\le a\le b\), \(n=ab\). Indices \(i,j\) have \(a\) choices and \(s,t\) have \(b\). Use independent tables \(A,B,C,D\) with all entries independent uniform on \(\{-1,0,1\}\). Use arbitrary finite physical label sets and fixed integer vector marks \(f_{pqrz}\in\mathbb Z^d\). Put
\[
 S=\sum_{p,q,r,z}\sum_{i,j,s,t}
 f_{pqrz} A_{pit} B_{qis} C_{rjs} D_{zjt}.
\]
Write \(\|x\|\) for distance to \(\mathbb Z\). Constants below are absolute.

**Scalar theorem.** For any nonzero scalar mark the maximum atom is \(O(1/n)\) for \(a\ge2\) and \(O(1/\sqrt b)\) for \(a=1\). Both orders are best possible, including for one coordinate.

**Vector theorem.** Set \(F_{\alpha\beta}=\langle\theta,f_{pqrz}\rangle\), with \(\alpha=(p,z),\ \beta=(q,r)\), and \(T(\theta)=\sum_{\alpha,\beta}\|F_{\alpha\beta}\|^2\). If the marks have rank \(h>0\), then
\[
 |\mathbb E e^{2\pi i\langle\theta,S\rangle}|
 \le 2 e^{-cb}+e^{-ca^2}+\exp(-cn^2 T(\theta)).
\]
With \(a^2\ge4h\), the maximum atom is at most
\[
 2e^{-cb} + e^{-c(a^2-4h)}(C/b)^h
 +\int_{\mathbb T^d}\exp(-cn^2 T(\theta))\,d\theta.
\]
The integral is at most \((C/n)^h\), or \((C/(n\sqrt m))^h\) for \(m\) disjoint bases among the mark vectors. For a scalar take \(m\) equal to the number of nonzero coordinates.

## Two elementary estimates

A ternary variable has characteristic function \(g(x)=(1+2\cos(2\pi x))/3\), with \(|g(x)|\le e^{-c\|x\|^2}\) by Taylor expansion at integers and compactness elsewhere. For any real matrix \(L\) and vector \(\xi\) of independent ternary entries,
\[
 \mathbb E\min(1,\sum_i\|(L\xi)_i\|^2)\ge c\min(1,\sum_{ij}\|L_{ij}\|^2).
\]
Put \(t_i=\sum_j\|L_{ij}\|^2\), \(Y_i=\|(L\xi)_i\|^2\), \(Y=\sum_iY_i\), \(T_0=\sum_i\min(1,t_i)\). Then
\[
 \mathbb E Y_i\ge (1-\prod_j g(L_{ij}))/(2\pi^2)\ge c\min(1,t_i).
\]
Lifting entries to \([-1/2,1/2]\) and expanding second and fourth moments gives \(\mathbb E Y_i\le C\min(1,t_i)\) and \(\mathbb E Y_i^2\le C\min(1,t_i^2)\). Terms with an odd multiplicity vanish. Thus \(\mathbb E Y^2\le C T_0^2\) by Cauchy–Schwarz. When \(T_0>0\),
\[
 \mathbb E\min(1,Y)\ge\mathbb E\frac{Y}{1+Y}
 \ge\frac{(\mathbb E Y)^2}{\mathbb E Y+\mathbb E Y^2}\ge c\min(1,T_0).
\]
The zero case is immediate. This proof allows arbitrary row repetitions. It also works for any fixed symmetric lazy step with probabilities \(\epsilon/2,1-\epsilon,\epsilon/2\) for \(0<\epsilon<1/2\), changing only constants.

For independent ternary vectors \(\xi,\eta\), conditioning on \(\xi\) gives
\[
 |\mathbb E e^{2\pi i \xi^t L\eta}|
 \le \mathbb E e^{-c\sum_j\|(L^t\xi)_j\|^2}
 \le e^{-c'\min(1,\sum_{ij}\|L_{ij}\|^2)}.
\]
Use \(1-e^{-cy}\ge c'\min(1,y)\) and the preceding estimate.

## Review of the matching proof

Averaging all \(A\) bounds the modulus by the expectation of \(\exp(-c\sum_{p,i,t}\|M_{pit}\|^2)\), where \(M\) is the coefficient of \(A\) in the phase. Given \(C\), partition the \((i,t)\) cells into \(b\) matchings of size \(a\), using cyclic shifts. The arithmetic-geometric mean inequality on the \(b\)-th powers of the matching factors bounds this by
\[
 \mathbb E_C \left(\mathbb E_{B,D}\exp(-cb\sum_p\|M_{pit}\|^2)\right)^a .
\]
Cells of each matching use independent \(B,D\) entries given \(C\), with identical distribution. Apply the linear estimate first to \(D\) and then to \(B\), with \(b\) repeated rows in both steps. This gives
\[
 \mathbb E_C\exp\left(-ca\min(1,b\sum_{p,q,z,j,s}
  \|\sum_r F_{(p,z),(q,r)} C_{rjs}\|^2)\right).
\]
Use \(e^{-y\min(1,x)}\le e^{-y}+e^{-yx}\). Independence over \(j,s\) and the linear estimate with \(n\) repeated rows yield \(e^{-ca}+e^{-c'n}+\exp(-c'n^2 T(\theta))\). This already suffices at balance.

## Independent route using the long pair of edges

Condition on \(A,D\). The \(b\) independent \(B,C\) slices in \(s\) give identical bilinear characteristic functions with coefficients
\[
 V_{ij\beta}=\sum_{t,\alpha=(p,z)} F_{\alpha\beta} A_{pit}D_{zjt}.
\]
By the bilinear estimate and splitting the minimum, the modulus is bounded by
\[
 e^{-cb}+\mathbb E_{A,D}\exp(-cb\sum_{ij\beta}\|V_{ij\beta}\|^2).
\]
For a sufficiently small fixed \(\epsilon>0\), put \(\psi(x)=1-\epsilon+\epsilon\cos(2\pi x)\). Then
\[
 e^{-c\|x\|^2}\le\psi(x)\le e^{-c_1\|x\|^2}
\]
since \(-\log(1-y)\le2y\) for \(0\le y\le1/2\). Write \(P_b\) for the law of the sum of \(b\) independent lazy steps with characteristic function \(\psi\). Majorize the exponential by \(\prod_{ij\beta}\psi(V_{ij\beta})^b\), the expected phase with independent integer multipliers \(k_{ij\beta}\sim P_b\). Condition on these multipliers. The \(b\) independent \(A,D\) slices in \(t\) give identical bilinear characteristic functions, with coefficients \(\sum_\beta F_{\alpha\beta} k_{ij\beta}\). Apply the bilinear estimate and split its minimum. Independence over \(i,j\) gives
\[
 |\mathbb E e^{2\pi i\langle\theta,S\rangle}|
 \le 2e^{-cb}+H(\theta)^{a^2},\qquad
 H(\theta)=\mathbb E_{k_\beta\sim P_b}
  \exp(-cb\sum_\alpha\|\sum_\beta F_{\alpha\beta} k_\beta\|^2).
\]
Constants can decrease at each step. Apply the linear estimate to the underlying walk steps with \(b\) copies of every row and \(b\) copies of every column. This gives \(H(\theta)\le e^{-c\min(1,b^2 T(\theta))}\), proving the stated characteristic bound.

For **each** entry \(x=F_{\alpha\beta}\) one also has
\[
 H(\theta)\le K(x),\qquad K(x)=\mathbb E_{l\sim P'_b}e^{-c'b\|lx\|^2},
\]
where \(P'_b\) uses a possibly smaller fixed parameter. Retain just the indicated row in \(H\). Majorize its exponential by \(\psi'(\sum_\gamma F_{\alpha\gamma}k_\gamma)^b\), with \(\psi'\) chosen to dominate the new exponent. Expanding with \(l\sim P'_b\) and taking expectation in \(k\) gives \(\mathbb E_l\prod_\gamma\psi(lF_{\alpha\gamma})^b\). The factors are nonnegative and at most one, so retain just the indicated column.

## Two moments of the one-dimensional kernel

We claim
\[
 \int_0^1 K(x)\,dx\le C/\sqrt b,\qquad
 \int_0^1 K(x)^4\,dx\le C/b .
\]
The walk probabilities satisfy \(P'_b(l)\le C b^{-1/2}e^{-c l^2/b}\). Indeed Fourier inversion and the characteristic bound give the uniform \(C/\sqrt b\) bound. The moment generating function of a step is at most \(\cosh t\le e^{t^2/2}\), so the walk has two-sided tails \(2e^{-L^2/(2b)}\). Split into two independent halves. At least one half has magnitude at least \(|l|/2\), allowing the tail estimate on that half and the uniform bound on the other. Enlarge constants for \(b=1\). The first integral follows by separating \(l=0\) and using invariance of Haar measure under multiplication by each nonzero integer.

For the fourth moment use the covolume-one lattice
\[
 \Lambda_x=\{(l/\sqrt b,\sqrt b(lx-m)):l,m\in\mathbb Z\}.
\]
Let \(\rho\) be the length of its shortest nonzero vector. Pigeonholing \(0,x,\ldots,\lfloor\sqrt b\rfloor x\) modulo one gives \(\rho\le\sqrt5\). The shortest vector is primitive and extends to an integral lattice basis. Parallel lines along it are spaced \(1/\rho\) apart, with points spaced \(\rho\) along each. Summing Gaussian weights first along each line then over lines bounds the Gaussian sum by \(C(1+1/\rho)(1+\rho)\le C'/\rho\). Here a translated one-dimensional Gaussian sum at spacing \(h>0\) is at most \(C(1+1/h)\) by monotone comparison to the integral on each side of its peak. Therefore
\[
 K(x)\le \frac C{\sqrt b}\sum_{y\in\Lambda_x}e^{-c|y|^2}
 \le \frac C{\min_{(l,m)\ne(0,0)}\sqrt{l^2+b^2(lx-m)^2}}.
\]
After raising to the fourth power replace the maximum by a sum. The terms \(l=0\) contribute \(O(b^{-4})\). For each \(l\ne0\), summing over \(m\) and integrating over the unit interval gives
\[
 \int_\mathbb R\frac{dt}{(l^2+b^2t^2)^2}=\frac{C}{b|l|^3}.
\]
Summing proves the claim.

## Integration, vector ranks and sharpness

Fourier inversion bounds any atom by the integral of the characteristic modulus. For \(a=1\) and a nonzero coefficient use the first kernel moment. Otherwise on \(b^2 T\le1\) use \(H^{a^2}\le\exp(-cn^2T)\). Outside that region reserve \(4h\) powers, four for each of \(h\) independent mark vectors, and use \(H\le e^{-c}\) on all others. The corresponding \(h\) scalar phases are uniform jointly under Haar measure on \(\mathbb T^d\). Indeed a real matrix of \(h\) independent integral rows maps the torus onto \(\mathbb T^h\), hence sends Haar measure to Haar measure. The fourth moment bound now gives the claimed outer contribution. The inner integral uses the same projection and a one-dimensional Gaussian bound. With \(m\) disjoint bases, drop all other terms and apply Hölder with exponent \(m\) on each basis factor. This gives the improved integral. In the scalar case \(a\ge2\), the outer term is \(O(1/(ab))\) because \(a e^{-c(a^2-4)}\) is bounded and \(a\le b\).

For one coordinate, the distinct degree-four monomials are orthogonal and give variance \((2/3)^4 n^2\). Chebyshev and counting integers in an interval of length \(O(n)\) give an atom of size \(\gg1/n\). At \(a=1\) the coordinate is the product of two independent sums of \(b\) products of two ternary entries. A summand has characteristic function \(5/9+(4/9)\cos(2\pi x)\ge0\). Integrating its \(b\)-th power on \(|x|\le c/\sqrt b\) gives probability \(\gg1/\sqrt b\) of a zero factor. This proves both sharpness statements.
