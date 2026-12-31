# Fixed compact smoothing, bandwidth and a real theta algorithm

This concerns exactly [Long (1)](../../ellipse30/Long.md) and [Receiver](../long/Receiver.md). Put \(L=\log Z\), \(s=2+it\), \(\kappa=2\pi/\sqrt{23}\), and set
\[
 D(t)=F_1'(s)/F_1(s)-F_0'(s)/F_0(s),\qquad
 B(t)=\int\rho(u)e^{-u-itu}\,du.
\]
Then
\[
 T_0-T_1=\frac{Z^2}{2\pi}\int_{\mathbb R}e^{itL}B(t)D(t)\,dt-Z. \tag{1}
\]
The minus Z is outside the integral. The positive Dirichlet coefficients of D on this line at the turn powers are \(3\log p/p^{2j}\) for \(3\nmid j\), with zero elsewhere by [the local table](../../ellipse-inverse30/README.md). In particular all fixed t derivatives are bounded, D is a uniformly convergent exponential series, and \(D(0)>0\).

**Conclusions.** For one explicit fixed Gevrey-2 probability bump the hard cutoff \(|t|\le C L\) fails for every fixed C, even after cancellation between opposite tails for the actual D. In fact every \(C L^r\), \(0<r<2\), fails. For another fixed compact bump one can get arbitrarily close to linear height, \(T=C_A L(\log L)^{1+\epsilon}\). There is also an algorithm requiring only real theta evaluations, with \(\widetilde O(TL)\) arithmetic operations at \(O(T)\) bits for either bump. Its Fourier bandwidth is still T. Here and below A is fixed positive, the requested absolute accuracy is \(O_A(Z^{-A})\), constants depend on the fixed smoothing, and the tilde suppresses logarithmic factors in L. No smallness estimate for the value of (1) follows from its computation.

## A hard lower bound for a particular fixed window

Take \(0<h<h+d<c,\ 0<a<b\) and on \(0<v<d\) let
\[
 \rho(h+v)=K\exp(-a/v-b/(d-v)),
\]
zero elsewhere, K normalizing mass. For instance take \(h=d=c/3,\ a=1,\ b=4\). These windows have Gevrey order at most two. Cauchy on radius a sufficiently small fixed fraction of the distance w to the nearer endpoint bounds the j-th derivative by \(C j!(C/w)^j e^{-c_1/w}\le C^{j+1}(j!)^2\). All endpoint derivatives vanish.

Here is the required lower estimate, since a lower bound on absolute Fourier tails alone would not settle the signed problem. As \(t\to+\infty\), with \(E(t)=t^{-3/4}\exp(-\sqrt{2at})\),
\[
 B(t)=C_* E(t)e^{-i(ht+\sqrt{2at})}(1+o(1)),\quad
 C_*=K e^{-h-b/d}\sqrt\pi\,a^{1/4}e^{-3\pi i/8}\ne0,\quad
 B^{(j)}(t)=O_j(E(t))\quad(0\le j\le3). \tag{2}
\]
To prove this, deform the v segment to two short rays \(v=e^{-i\pi/4}w\) and \(d-v=e^{i\pi/4}w\) joined by a horizontal line in the lower half-plane. Small closing arcs vanish since the real part of each reciprocal stays positive and grows as the inverse radius. The horizontal part is exponentially small. On the first ray put \(w=\sqrt{a/t}\,x\). The exponential from the singularity and the Fourier factor becomes
\(\exp[-e^{i\pi/4}\sqrt{at}(x+1/x)]\).
The remaining analytic factor tends at the saddle to \(K e^{-h-b/d}\) after extracting \(e^{-iht}\). Off \([1/2,2]\) the exponent has a fixed extra loss times \(\sqrt t\) and the integration length grows only polynomially. On that interval use \(x+1/x-2=(x-1)^2/x\), scale \(y=(at)^{1/4}(x-1)\), and apply dominated convergence with a real Gaussian majorant. The limiting integral is \(\sqrt\pi e^{-i\pi/8}\), giving (2) with the ray Jacobian. The second ray has b in place of a and conjugate direction, so is negligible. The same bounds apply with the factor \((-i(h+v))^j\) under the integral.

For \(H=C L^r\) the positive omitted integral, by three integrations by parts in \(e^{itL}\), equals
\[
 \frac{i}{L}e^{iHL} B(H)D(H)
 +O(E(H)L^{-2}+E(H)\sqrt H L^{-3}).
\]
Indeed \(\int_H^\infty E(t)\,dt\ll\sqrt H E(H)\). The other tail is its conjugate. There exist arbitrarily large H-intervals of a fixed positive length on which D stays in the disc of radius \(D(0)/4\) about \(D(0)\). Truncate its absolutely convergent series, use simultaneous approximation of finitely many frequencies by integer multiples of \(2\pi\) for arbitrarily large times (or exact periods), then use bounded derivative. On those intervals the phase
\[
 H(H/C)^{1/r}-hH-\sqrt{2aH}+\arg(iC_*)
\]
has derivative tending to positive infinity. Select H making it zero modulo \(2\pi\). Thus along a sequence the absolute error in (1) from hard truncation is \(\gg Z^2 E(H)/L\). This is \(Z^{2-o(1)}\) for \(r<2\). Rounding Z to a nearest integer preserves the conclusion since the induced changes in H and phase are exponentially small. This argument concerns all large real Z or integers, without asserting failure along an arbitrary prescribed sparse subsequence.

It does not rule out a different weighted cutoff, a tail correction or implicit analytic continuation. There is a separate universal obstruction to a simple absolute envelope. Exponential decay of the L¹ Fourier tail of any fixed compact window would give an exponential moment by summing unit bands, making its inverse Fourier transform analytic in a strip and identically zero. This obstruction by itself says nothing about cancellation of signed tails.

## How close to analytic one can get with a single compact window

For any fixed positive integer p use instead
\[
 \rho(h+v)=K\exp[-\exp(v^{-p})-\exp((d-v)^{-p})]\qquad(0<v<d).
\]
The support and probability convention are unchanged. With \(w=\min(v,d-v)\), choose a Cauchy radius \(\delta w^{p+1}\). Both inverse p-th powers vary by at most \(1/4\) for sufficiently small fixed \(\delta\). Thus the modulus on the circle, also after multiplying by \(e^{-u}\), is at most \(C\exp(-c_1 e^{w^{-p}})\). Consequently the j-th derivative has sup norm at most
\[
 C^{j+1}j!\,(\log(j+2))^{(1+1/p)j}.
\]
Indeed maximize \(y^{(1+1/p)j}e^{-c_1e^y}\) for \(y=w^{-p}\), where the maximum has \(y\ll\log(j+2)\). This also proves flatness at the endpoints. Integration by parts with \(j=\lfloor c_2 |t|/\log^{1+1/p}(2+|t|)\rfloor\) for small \(c_2\) gives
\[
 |B(t)|\ll \exp(-c_3 |t|/\log^{1+1/p}(2+|t|)).
\]
Dyadic tail summation therefore gives the requested accuracy with \(T=C_A L\log^{1+1/p} L\). Choose \(1/p\le\epsilon\). This window is in every Gevrey class \(q>1\), with constants depending on q. Choosing it initially is permitted when the density is free. Replacing a previously specified density changes the receiver. For the first density take \(T=C_A L^2\), or in general \(T=C_A L^q\) under the Gevrey-q derivative bound by the same argument with \(j\asymp |t|^{1/q}\).

## Removing the polar terms before sampling

Write \(\Theta_i(u)=c_i+\sum_{n\ge1}a_i(n)e^{-\kappa nu}\), with \(c_0=3/2,\ c_1=0\) from the two origins. Both forms are self-dual in this normalization. Indeed their symmetric matrices have determinant \(23/4\), and each adjugate is the original matrix conjugated by the integral quarter-turn. Gaussian Poisson summation gives \(\Theta_i(u)=u^{-1}\Theta_i(1/u)\). This is the normalized version of [Principal, common kernels](../long/Principal.md).

Put \(P=\partial_x(\partial_x+1)\), \(G_i(x)=P\Theta_i(e^x)\). It kills the constant and the \(e^{-x}\) term and commutes with \(f(x)\mapsto e^{-x}f(-x)\), so
\[
 G_i(x)=e^{-x}G_i(-x),\qquad
 G_i(x)=\sum_{n\ge1}a_i(n)y_n(y_n-2)e^{-y_n},\qquad y_n=\kappa ne^x .
\]
This gives doubly exponential decay at both ends of any closed substrip of \(|\Im x|<\pi/2\), even after multiplying by \(e^{2x}\) and x. Integration by parts on \(\Theta_i(e^x)-c_i\) at \(\Re s=2\) gives
\[
 J_i(s)=\int_{\mathbb R}G_i(x)e^{sx}\,dx=s(s-1)\kappa^{-s}\Gamma(s) F_i(s).
\]
The derivative \(J'_i\) inserts x in the integral. Therefore \(D(t)=J'_1/J_1-J'_0/J_0\). This removes the common logarithmic derivative, but precision still matters. The Euler factors with roots of modulus at most one give \(|F_i|\ge\zeta(2)^{-2}\), and
\(|\Gamma(2+it)|^2=(1+t^2)\pi t/\sinh(\pi t)\)
by continuity at 0. Thus \(|J_i|\gg e^{-\pi T/2}\) on the truncated line. Both numerators are uniformly bounded using the real integrals. Approximating the four transforms with absolute error \(e^{-K_1 T}\) for sufficiently large fixed \(K_1\) makes the quotient error \(O(e^{-(K_1-\pi)T})\). Cancelling the common gamma factor does not justify machine precision.

## Uniform meshes and operation count

1. For (1) use frequency step \(\delta=2\pi/P_0\), \(P_0=(A+6)L+2c+1\). The infinite trapezoidal sum divided by \(2\pi\) with its mesh factor is precisely the periodization at L of
\[
 f(v)=\sum_n(\Lambda_0(n)-\Lambda_1(n))n^{-2}g(v-\log n),\qquad g(u)=\rho(u)e^{-u}.
\]
This follows from absolute convergence and Fourier series of the periodized g. The negative translates vanish. Since \(f(v)\ll (1+v)e^{-v}\) for \(v\ge0\) by counting all integers in the support interval, the positive translates cost \(O(Z^{-A})\) even after multiplication by \(Z^2\). Truncation to \(|k\delta|\le T\) has the same error by the Fourier bounds above with a sufficiently large constant. There are \(O(TL)\) samples.

2. For \(B(k\delta)\) use a real u mesh of spacing \(\pi/(2T)\) on the compact support. Poisson summation aliases frequencies by multiples of \(4T\), so the nonzero translates contribute \(O(e^{-(A+5)L})\) uniformly after increasing \(C_A\). Compute the normalizing integral the same way without the tilt, with positive constant denominator. The same bound then holds after normalization. In a numerical implementation with a doubly exponential bump one can set values below \(e^{-K_1 T}\) to zero before evaluating the outer exponential. No large argument beyond \(O(T)\) is needed there.

3. For \(J_i,J'_i\) use step \(\Delta=c_4/T\) in x. The Fourier transforms of \(e^{2x}G_i(x)\) and \(xe^{2x}G_i(x)\) are \(O(e^{-|\tau|\pi/4})\) by translating x to imaginary part \(\pm\pi/4\). Thus Poisson aliases at \(\tau=t+2\pi j/\Delta,\ j\ne0\) have total size \(O(e^{-K_1 T})\) by choosing \(c_4\) small. Restrict to \(|x|\le\log(C_5 T)\) and compute using \(|x|\) and reflection with \(n\le C_6T\). Doubly exponential spatial tails and ordinary exponential n tails give the same error for sufficiently large constants. Indeed \(|a_i(n)|\ll n\) suffices, and polynomial factors in \(n,e^{|x|},T\) are absorbed by decreasing the exponential rate. There are \(O(T\log T)\) real theta sites. All needed form counts follow from enumerating lattice points in two boxes of side \(O(\sqrt T)\).

4. The x-to-t and u-to-t transforms are rectangular sums with matrix \(\exp(i\alpha kj)\). The identity \(2kj=k^2+j^2-(k-j)^2\) reduces each to one ordinary zero-padded convolution and two diagonal phases. Hence they cost \(O(TL\log(TL))\) arithmetic operations by FFT. The final quadrature and divisions cost \(O(TL)\). In particular no evaluations of special functions on the high complex line are required. One still synthesizes the Fourier data on that line.

5. A direct implementation of the theta stage costs \(O(T^2\log T)\) operations. For the faster bound, evaluate the four polynomials with coefficients \(n^j a_i(n)\), \(j=1,2\), at \(z_x=\exp(-\kappa e^{|x|})\) in batches of size at most \(M=\lceil C_6 T\rceil+1\). All nodes have absolute value \(\le r=e^{-\kappa}<1\). The following gives a precision justification for fast multipoint evaluation. It avoids any division by a small difference of nearby nodes.

For a batch and formal weights \(b_j\), form
\[
 \sum_j \frac{b_j}{1-z_j X}=\frac{N(X)}{Q(X)}
\]
by a balanced binary tree with FFT polynomial products. The coefficients through degree \(M-1\) are the moments \(\sum_j b_j z_j^n\). The denominator inverse to this order can be formed without Newton iteration by writing \(Q_\ell(X)=\prod_j(1-z_j^{2^\ell}X)\). Then
\[
 Q_0(X)^{-1}\equiv\prod_{2^\ell<M} Q_\ell(-X^{2^\ell})\pmod {X^M}
\]
by pairing opposite signs. Form each \(Q_\ell\) by its own product tree. This algorithm costs \(\widetilde O(M)\) operations. With all denominators precomputed the map from b to moments is linear. Reverse its additions and multiplications by constants, adding contributions at a shared input, to apply its transpose to the coefficient vector. The result is the full batch of polynomial values with the same order of work. Transposing convolution by a fixed polynomial is a convolution with reversed coefficients and cropping, so the FFT cost is preserved.

For clarity, the possible exponential loss in precision here is only \(e^{O(M)}\). In the coefficient 1-norm each subtree product with m leaves is bounded by \((1+r^{2^\ell})^m\). In a tree path the sizes of successive sibling subtrees sum to at most M. For the product of inverse factors the norms multiply to at most \(\exp(M\sum_{\ell\ge0}r^{2^\ell})\). These estimates control both forward errors and reversed linear operations. More explicitly, an additive coefficient error at a product-tree node acquires at most the product of sibling norms up to the root, then the product of the other inverse factors and at most one further tree path for the numerator. The transpose computes first one convolution against the truncated inverse, then distributes down the numerator tree with a sibling denominator at each step. In sup norm each transposed convolution has operator bound the coefficient 1-norm of its factor. There are polynomially many error sites. Node powering by repeated squaring has only \(O(\log M)\) stages with bounded inputs. FFT convolution with local absolute rounding error \(\eta\) contributes at most \(\eta\,\mathrm{poly}(M)\) times the product of one plus the input norms, by the logarithmic number of butterfly stages and unit twiddles. With errors kept below one, replacing any intermediate norm bound B above by \(1+B\) adds at most polynomial factors along these logarithmic paths. Induction from the inputs therefore keeps all accumulated errors below \(\eta e^{O(M)}\) for \(\eta\) sufficiently small. Taking \(O(T)\) working bits with a sufficiently large constant covers this loss and the earlier quotient accuracy. Use the same allowance for phases and input data, including L. This operation count allows elementary real exponentials, logarithms and phases as precision-T primitives. It is not a unit-cost bit bound.

In particular the near-analytic fixed window permits \(\widetilde O(L^2)\) arithmetic work at \(\widetilde O(L)\) bits even by direct theta summation. For the explicit asymmetric Gevrey-2 window the fast version gives \(\widetilde O(L^3)\) operations at \(O(L^2)\) bits. The lower bound above is on simply discarding the tails of (1), not a lower bound on all algorithms, input size or the number of theta coefficients after a different transformation.

## Evidence and scope

[CompactCheck.py](CompactCheck.py) computes the differentiated theta transform using just real positive arguments and compares the coupled derivative against 3,239 turn powers up to 100,000. The [double-precision output](CompactCheck.json) at heights 0, 1, 3, 6, 10 has maximum discrepancy below \(10^{-5}\), consistent with the elementary direct-tail bound \(3(\log 100000+1)/100000\). This checks normalization and sign numerically. It does not test asymptotic precision, the fast polynomial algorithm or the lower-bound sequence.

The local prior query on Mellin theta Gevrey returned no preview. The loaded Product.inverse history and the first recorded bridge in [Bridge.json](../Bridge.json) concern finite arithmetic. The other_balance supplier gives Balance to the rule constructor, which still needs its other premises. That bridge supplies no analytic estimate in this note. This is written mathematics and a numerical cross-check, without a Lean build or an independence claim.
