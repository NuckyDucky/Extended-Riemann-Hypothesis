# Limits of a single squarefree exterior

Written result complementing [Tower](Tower.md) and [Balanced](../long/Balanced.md). All statements concern finite local projections satisfying the explicit character hypotheses below. They impose no lower bound on the cost of a proof by a different analytic method.

## What a finite projection can force

Fix a finite group \(\Gamma\) of order D and a complex representation with trace v and dimension \(m>0\). Take a common local geometric factor \(1/(1-v(g)t)\), and consider an exterior on squarefree labelled products. The full inverse has coefficient \(\prod_i(-v(g_i))\) on a list of labels \(g_1,\ldots,g_h\). Add finitely many exterior products with complex constants:
\[
 A(g_1,\ldots,g_h)=
 \prod_i(-v(g_i))+\sum_\nu c_\nu\prod_i j_\nu(g_i).
\]
The local auxiliary product at \(\nu\) is
\[
                  {1+j_\nu(g)t\over 1-v(g)t}.
\]
Suppose its linear coefficient \(v+j_\nu\) is always the trace of a **nonzero** actual representation. This is a necessary condition for the positive-character factorization used above when the first-order denominators of B must be present. Combine identical functions \(j_\nu\) and omit zero coefficients.

Three statements follow.

1. The projection cannot force a label in a color C excluding the identity. Indeed \(A(1,\ldots,1)\) cannot vanish identically in h. Its first exponential has base \(-m\), whereas \(j_\nu(1)\) is an integer strictly greater than \(-m\). Vandermonde independence gives the assertion. This also applies if only all sufficiently large h are required, dropping zero bases. In particular one cannot force a singleton in **each** of two disjoint colors by this scheme.

2. If A vanishes for every list containing any label different from the identity, v and all remaining \(j_\nu\) must vanish off the identity separately. To see this, index labels by the finite set of conjugacy classes and put \(x_0=-v,\ x_\nu=j_\nu\) as vectors of all their values. For each fixed nonidentity label g, adjoining g to an arbitrary list gives \(\sum_i c_i x_i(g)P(x_i)=0\) for every monomial P, where \(c_0=1\). The vectors are distinct since the first differs at the identity. For any one of them choose a polynomial equal to 1 there and zero at every other vector, multiplying affine factors that separate the chosen vector from each competitor. This isolates each coefficient. The assertion follows. Consequently \(v=N\,{\rm Reg}\) and \(j_\nu=q_\nu\,{\rm Reg}\) as traces, with \(N\ge1,\ q_\nu\in\mathbb Z,\ q_\nu>-N\), by taking trivial multiplicities. The same conclusion holds if one demands vanishing only above a fixed list length. Multiply the separating polynomial by a sufficiently high power of a coordinate nonzero at the chosen vector, then normalize. A zero vector already has the desired support.

3. Under the support hypothesis of 2, suppose A also vanishes for every odd h and every \(h<R\). Pairing positive with negative bases by the Vandermonde matrix on their squares forces \(q_\nu\le N\) and a node \(+N\) with coefficient one. Then \(2N\ge R\) by the second Vandermonde argument of Tower. Thus the lower bound there holds even without assuming that the auxiliary labels themselves are supported on the identity, integral or bounded in advance.

## Realization of every label by the two ellipses

Use \(\Gamma=S_3\times(\mathbb Z/M)^\times\) if \(23\nmid M\) and the smaller group in Tower if \(23\mid M\). For \(p\nmid23M\) take the label \(g_p\) of its ellipse type and residue. In the subgroup case each nonempty restriction of a product conjugacy class is still one class, since the projection to \(S_3\) is surjective and the residue coordinate is central. Write D for the actual group order. For every conjugacy class C we have, as \(t\downarrow0\),
\[
 \sum_{p>z,\ g_p\in C}p^{-1-t}=
        \frac{|C|}{D}\log(1/t)+H_C(t),                              \tag{2}
\]
where \(H_C\) extends analytically to a neighborhood of zero. Here and below z is fixed and covers all primes dividing \(23M\). In particular every formal list above is realized by distinct actual primes. The proof uses elementary continuations for this group and does not assume independence of residues and splitting types.

First, the two forms have identical residue distributions over every full square of residues modulo M. At odd moduli apply the invertible change \(((x-3y)/2,(x+y)/2)\) from the determinant-four identity. At powers of two, \(Q_0\) factors as \((x+\alpha y)(x+\beta y)\), with \(\alpha,\beta\) the two roots of \(T^2-T+6\). They lift uniquely from the two residues modulo two by the odd derivative, and their difference is a unit. Similarly \(Q_1=3(y+\alpha' x)(y+\beta' x)\) using the two roots of \(3T^2-T+2\). The two linear factors give an invertible coordinate pair in each case. Absorb 3 into one coordinate. The Chinese remainder theorem completes the equivalence. Consequently every twisted signed ellipse series has zero residue at 1 by the coset Poisson argument of [Identity](Identity.md), and is entire.

Remove the local factors at \(p\le z\). The regular product H from Identity or Tower now has each irreducible factor to its dimension. The one-dimensional factors are periodic Dirichlet series. Exactly the trivial one can have a pole at 1, and it has a simple pole there. Indeed for \(23\nmid M\) the characters \(\chi,\chi\varepsilon\) are distinct as characters on units modulo \(23M\), by the Chinese remainder theorem. For \(23\mid M\) take one representative from each pair as in Tower. Every other irreducible factor is a twisted signed ellipse series. Thus H is meromorphic on the whole plane with at most one possible simple pole. Finite deletions are entire inverse Euler polynomials, nonzero at 1.

A cancellation of the pole would make H entire. But H has nonnegative coefficients, with local factors \((1-p^{-fs})^{-D/f}\) for \(f=\operatorname{ord}(g_p)\). Taylor-expand H at 2 toward zero. Writing \(h_n\) for its coefficients, the entire-function hypothesis and nonnegative summation give
\[
 H(0)=\sum_{k\ge0}\frac{2^k}{k!}
    \sum_{n\ge1}\frac{h_n(\log n)^k}{n^2}
     =\sum_{n\ge1}h_n.
\]
This is impossible since each \(p>z\) contributes a positive integer coefficient at \(p^f\). Therefore the simple pole survives, and **every nontrivial irreducible factor is nonzero at 1**.

Take logarithms of each irreducible Euler product at \(s=1+t\). Higher prime powers give a holomorphic remainder in \(\Re s>1/2\), by absolute convergence of the logarithmic expansion there starting at degree two. At every nontrivial factor, choose the local branch of log matching the Euler sum just to the right of 1. Its logarithm is holomorphic near 1. At the trivial one subtract \(\log(1/t)\) first. Expanding the class indicator in the orthonormal basis of irreducible characters now gives (2), with the trivial coefficient exactly \(|C|/D\).

Here is a real-variable consequence sufficient for counting feasible populations:
\[
 \sum_{\substack{z<p\le X\\ g_p\in C}}\frac{\log p}{p}
          \sim \frac{|C|}{D}\log X.                                \tag{3}
\]
Put \(T=\log X\). On \([0,1]\) give each \(y=p^{-1/T}\) in the class the mass \(y\log(p)/(pT)\). By differentiating (2), the \(k\)-th moment tends to \(|C|/(D(k+1))\) for every integer \(k\ge0\). These are the moments of constant density \(|C|/D\). The total masses stay bounded, so uniform polynomial approximation gives convergence on every continuous test. Sandwich \(1_{[e^{-1},1]}(y)/y\) from above and below by continuous tests with integrals differing arbitrarily little to obtain (3).

In particular if \(p_k\) denotes the kth marked prime then \(\log p_k\sim\log k\). For any fixed \(0<\beta<1\), (3) in the identity class gives at least \(c_\beta X^\beta\) marked primes in \((X^\beta,X]\) for large X by comparison with \(\log X/X^\beta\). Invert this lower count and use \(p_k\ge k+1\), then let \(\beta\uparrow1\). It follows by summing logarithms that
\[
 K(Y)=\max\{k:p_1\cdots p_k<Y\}
       \sim \frac{\log Y}{\log\log Y}.                               \tag{4}
\]
This argument gives a concrete use of full residue equality in the selection problem, independent of a no-pole theorem in the critical strip.

## A sharp finite cost

Now add the requirement that the degree-two determinant factor in every auxiliary product also come from an actual representation. At the identity its dimension is
\[
        \frac{m^2-j_\nu(1)^2-m-j_\nu(1)}2
        =\frac{(m+j_\nu(1))(m-j_\nu(1)-1)}2.
\]
Indeed subtract the symmetric square of the degree-one representation from the degree-two coefficient \(m(m+j_\nu(1))\). Nonnegativity gives \(-m<j_\nu(1)\le m-1\). For odd h, nonnegativity of \(A(1,\ldots,1)\) therefore forces
\[
              \sum_\nu |c_\nu|\ \ge\
                     (m/(m-1))^h .
\]
If \(m=1\), nonnegativity is impossible at any odd h. In particular a fixed finite sum of such auxiliary products cannot provide an everywhere nonnegative exterior, even just on the actual all-identity lists. This uses no sign assumptions on \(c_\nu\).

Under the identity support hypothesis of 2 the lower bound improves to \((N/(N-1))^h\), with the same impossibility when \(N=1\). Conversely fix \(N\ge R+1\), and require nonnegative weights only for \(h\le K\), retaining zero below R. The sharp order of the minimum coefficient sum as \(K\to\infty\) is
\[
            \boxed{\Theta_{N,R}((N/(N-1))^K)} .
\]
The lower bound uses the largest odd h at most K. For the upper bound choose \(q_i=i\) for \(0\le i<R\), \(q_R=N-1\), put \(x_i=q_i/(N-1)\), and \(a=N/(N-1)\). Define \(b_i\) by the same divided differences as in Tower and use the Lagrange basis \(\ell_i\) at the first R points. Put
\[
 u_i=-\ell_i(-a)\ (i<R),\qquad u_R=0,\qquad
 C_K=2a^K+\sum_i|u_i|,\qquad c_i=u_i+C_K b_i .
\]
The normalized coefficient is
\[
 \frac{A(1,\ldots,1)}{(D(N-1))^h}
      =(-a)^h+\sum_{i<R}u_i x_i^h+C_K\sum_i b_i x_i^h .
\]
Below R it vanishes. For \(R\le h\le K\) it is at least \(a^K\), since the last sum without \(C_K\) is at least 1. Meanwhile \(\sum_i|c_i|=O_{N,R}(a^K)\). All chosen lower nodes are admissible to every fixed order by [AllOrders](AllOrders.md) with the extended range \(j<N\). For the inequality above when \(N=R+1\), the last node is exactly R and is still distinct.

Thus the final cost \((N/R)^K\) in Balanced can be reduced to the sharp \((N/(N-1))^K\) in this single-kernel method at its original \(N=16R\), retaining the same K. It is a subpower price for \(K=O(\log Z/\log\log Z)\). Tower avoids that price by carrying higher square dilations as additional signed discrepancies instead of discarding them by a first-order and second-order shift.

## Exact cost on the arithmetic input

For fixed \(\Gamma,v\), the degree-two condition bounds \(\dim(v+j_\nu)\le2m-1\). There are only finitely many actual complex representation characters of bounded dimension for this fixed finite group, since the finitely many irreducible multiplicities are bounded. Thus there is a **fixed** bound T on the number of distinct vectors in the proof of 2, independent of the projection or Y. The separating polynomial there needs degree at most \(T-1\). By (2) choose T different primes once in every class, all above z. For large enough Y every list of length at most T is realized with product below Y using those primes. The same separation proof therefore applies to projections that depend on Y and require vanishing on nonidentity products **only below Y**.

Consequently for \(v=N\,{\rm Reg},\ N\ge R+1\), the minimum cost on actual squarefree products \(d<Y\), with the stated two character conditions, vanishing on nonidentity support, zero below R and nonnegativity elsewhere, is
\[
 \Theta_{N,R}\!\left(\left(\frac N{N-1}\right)^{K(Y)}\right)
 =\exp\!\left((\log(N/(N-1))+o(1))
                  \frac{\log Y}{\log\log Y}\right).
\]
The lower bound uses the explicit all-identity product of the first odd number of marked primes just below or at \(K(Y)\). The upper bound uses the finite construction at that K. This sharp estimate is for the sum of the absolute interpolation constants, and does not turn a triangle-inequality expense into a lower bound on the signed contour error.

[VerifyCost.py](VerifyCost.py) checks the explicit upper construction by rational arithmetic for [140 parameter choices and 7,594 coefficients](Cost.json). These checks address the interpolation algebra only.

## Sharp feasibility and the harmonic cost

Allow **both** signs of the auxiliary nodes. Under the same two character conditions and identity support, the exact range permitting a nonnegative exterior with no populations \(h<R\) for all sufficiently large Y is
\[
                     N\ge2,\qquad 1\le R\le 2N-3 .                 \tag{5}
\]
The coefficient-cost order just proved holds over this entire range. More importantly, in this range the minimum of the *actual harmonic mass* of that exterior on \(d<Y\) satisfies
\[
 \boxed{\displaystyle
 \min \sum_{d<Y}\frac{A(d)}d
   \asymp_{M,z,N,R}
    \left(\frac{N}{N-1}\right)^{K(Y)}(\log Y)^{N-1}.}               \tag{6}
\]
Here A is zero on nonsquarefree integers and on products with any unmarked factor. Nonnegativity is required only below Y. The original inverse node has coefficient one. Auxiliary nodes may depend on Y. This statement concerns a single common geometric kernel and the specified character hypotheses. It does not bound the signed integral produced by these weights.

**Feasibility.** Write \(k=\omega(d)\). By the separation argument above the allowed nodes have integer indices \(j\) with \(|j|<N\). Write their constants as \(c_j\), including zeros if needed. On the marked support
\[
 A(d)/D^k=(-N)^k+\sum_{|j|<N}c_j j^k .
\]
Let \(e=\lceil R/2\rceil,\ o=\lfloor R/2\rfloor\). In the even equations the unknowns are \(c_0\) and \(c_j+c_{-j}\) for \(1\le j<N\), with \(0^0=1\). In the odd equations the unknowns are \(j(c_j-c_{-j})\).

If \(R\ge 2N-2\) and \(N\ge2\), vanishing at \(k=1,3,\ldots,2N-3\) forces
\[
 \sum_{1\le j<N}j(c_j-c_{-j})P(j^2)=N P(N^2)
                       \quad(\deg P\le N-2).
\]
Take \(P(t)=t^{N-1}-\prod_{1\le j<N}(t-j^2)\). Substitution gives a strictly negative normalized coefficient at \(k=2N-1\), equal to \(-N\prod_{1\le j<N}(N^2-j^2)\). This contradicts nonnegativity as soon as these populations occur. The case \(N=1\) was excluded earlier.

Conversely, in (5) let \(L_j\) be the Lagrange basis at \(j^2,\ 0\le j<e\). Set the even unknowns on those nodes to \(-L_j(N^2)\), the rest to 0. At \(k=2r\) this gives the interpolation remainder of \(t^r\) evaluated at \(N^2\). It is zero for \(r<e\), positive for \(r\ge e\) by Rolle's interpolation formula on \([0,N^2]\), since the derivative of order e is positive in the open interval. These even unknowns stay bounded independently of Y.

For the odd equations put \(a=N/(N-1)\), \(I=\{1,\ldots,o\}\cup\{N-1\}\), \(x_j=(j/(N-1))^2\). These \(o+1\) positive nodes are distinct. Put
\[
 b_j=\prod_{i\in I\setminus\{j\}}(x_j-x_i)^{-1},
 \quad u_j=a\,L_j^*(a^2)\ (1\le j\le o),\qquad u_{N-1}=0 ,
\]
where \(L_j^*\) is the Lagrange basis of the first o nodes only. Empty lists and empty sums are allowed. Prescribe
\[
 \frac{j}{N-1}(c_j-c_{-j})
   =u_j+\left(2a^{K(Y)}+\sum_{i\in I}|u_i|\right)b_j
\]
on I and set all other odd unknowns to zero. At \(k=2r+1\), divide by \((D(N-1))^k\). The original node gives \(-a^{2r+1}\), canceled for \(r<o\) by the interpolant. The divided difference \(\sum b_jx_j^r\) vanishes there and is at least 1 for \(r\ge o\), by the generating identity of Tower. Thus the whole weight is positive for \(R\le k\le K(Y)\) odd. Solving for \(c_j,c_{-j}\) gives coefficients \(O_{N,R}(a^{K(Y)})\). All these signed lower nodes satisfy the continuation conditions by the signed-node argument in Tower. This proves (5) and the coefficient-cost claim.

**Harmonic populations.** For every fixed integer \(q\ge1\) define
\[
 F_q(s)=\prod_{p\ {\rm marked}}(1+qD p^{-s}),\qquad
 A_q=\lim_{t\downarrow0}t^q F_q(1+t).
\]
By (2), \(0<A_q<\infty\). Indeed after removing finitely many primes, the log expansion beyond the first term is holomorphic near 1, and the finitely many omitted factors are positive at 1. Similarly the product with minus in place of plus is \(O(t^q)\), even if an exceptional finite factor vanishes. Averaging and differencing gives, for either parity b,
\[
 \sum_{\substack{d<X,\ d\ {\rm squarefree\ marked}\\
                         \omega(d)\equiv b\bmod2}}
             \frac{(qD)^{\omega(d)}}d
       \sim \frac{A_q}{2q!}(\log X)^q.                              \tag{7}
\]
For detail put \(T=\log X,\ y=d^{-1/T}\). Give y the mass \(y(qD)^{\omega(d)}/(d T^q)\) in that parity. Its kth moment tends to \(A_q/(2(k+1)^q)\), the moment of density \(A_q(-\log y)^{q-1}/(2(q-1)!)\) on \([0,1]\). Uniform polynomial approximation and the cutoff test of (3) give (7) with either convention at X.

**Lower bound in (6).** Denote the mass by \(M'\) and put \(U=\log Y\). Choose \(N-1\) fixed distinct numbers \(\theta_i\in(0,1]\). For each, sum the odd part of A up to \(Y^{\theta_i}\) with weight \(1/d\). This sum is between 0 and \(M'\). Restoring the original odd term gives a linear system for
\[
             u_j'=(c_j-c_{-j})U^j,\qquad 1\le j<N.
\]
Its entries are the odd harmonic sums in (7) with \(q=j,\ X=Y^{\theta_i}\), divided by \(U^j\). They converge to \(A_j\theta_i^j/(2j!)\), an invertible matrix by Vandermonde. The right sides are \(O(M'+U^N)\) by (7) at \(q=N\). Thus \(|c_j-c_{-j}|\ll (M'+U^N)/U^j\), uniformly in every allowed choice of projection. At the largest odd k at most \(K(Y)\) we conclude
\[
 N^k \le \sum_{j=1}^{N-1}|c_j-c_{-j}|j^k
        \ll (M'+U^N)\frac{(N-1)^k}{U^{N-1}} .
\]
In the last step the terms with \(j<N-1\) are negligible by (4), as \(k/\log U\to\infty\). Also \(a^k/U\to\infty\), so the \(U^N\) term is absorbed. This proves the lower bound. For the upper bound apply (7) directly to the constructed coefficients by the triangle inequality, obtaining \(O(U^N+a^{K(Y)}U^{N-1})\). This proves (6). A minimum exists since at each fixed sufficiently large Y this is a feasible finite linear program with objective bounded below, taking real parts if necessary.

By contrast the first positive term of Tower alone has harmonic mass \(\sim A_N(\log Y)^N/N!\). Indeed its even weight tends to 2 and its difference from 2 is a finite combination of lower nodes, each costing \(O(1+(\log Y)^{N-1})\) by (7). Each square-dilated term has bounded exterior harmonic mass with weight \(1/d^{a_t}\) by absolute convergence. The companion signed kernels are the additional input to this reduction.

[VerifySignedCost.py](VerifySignedCost.py) verifies [507 signed projections and 35,711 exact population coefficients](SignedCost.json) in the full range (5) through \(N=14\). The first impossible threshold is also checked at every \(2\le N\le40\). The asymptotic harmonic estimate uses the separate written argument above.

