# Quaternion streams on one grid

Written argument and rational checks, 31 December 2026. This is a conditional model for four real channels. [The earlier result](../../hex-final31/Report.md) uses a specific complex sequence. A new observation law needs its own expansion and error bound.

## Grouping and order

Let \(Y_k\in\mathbb H\), observed in a fixed frame, be a sum of finitely many terms
\[
 \rho^k(C\cos k\theta+S\sin k\theta),\qquad
 \rho>0,\quad 0\le\theta\le\pi,\qquad C,S\in\mathbb H .
\]
Use one pair of coefficients per **class** \((\rho,\theta)\) after adding ties. At endpoints put \(S=0\). Drop zero classes. Distinct angles at the same modulus are allowed. The convention \(\theta\in[0,\pi]\) orients the sine coefficient and does not determine a continuous logarithm.

Assign one unit of order to each real class and each circular nonreal class, two to every remaining class. Circular means
\[
 |C|=|S|>0,\qquad \langle C,S\rangle_{\mathbb R^4}=0.
\]
Let \(m\) be total order. For \(m>0\), **\(2m\) consecutive exact readings determine the complete grouped expansion** when order is known or bounded by \(m\). No gaps between moduli are needed. The first \(m-1\) leading square block matrices may be singular. The proof below also gives recovery of a fixed leading group of classes in a decaying relative tail.

First write the grouped expansion as \(\sum_{j=1}^m q_j^k a_j\) with \(a_j\ne0\). A real class uses its real node and \(a=C\). A circular class uses \(U=S C^{-1}\), a pure unit, and \(q=\rho(\cos\theta+U\sin\theta)\), \(a=C\). Conversely \(q^k a\) has \(S=Ua\) and must be circular for nonreal \(q\). For any remaining class choose an arbitrary pure unit \(I\) and take
\[
 q_\pm=\rho(\cos\theta\pm I\sin\theta),\qquad
 a_\pm=(C\mp I S)/2.
\]
Their sum is the stated term. Neither amplitude can vanish since that would give \(S=\pm I C\). The nodes within this class are distinct. The **right** nodes \(p_j=a_j^{-1}q_j a_j\) are also distinct within it. Indeed coincidence with a common \(p\) would give \(\sum q_j^k a_j=C p^k\), circular or zero. This proves minimality of the one- or two-term count within each class. Grouped expansions are unique over infinite data by coordinatewise complex Vandermonde independence of the distinct scalar roots \(\rho e^{\pm i\theta}\), taking real roots once.

## Real block pencil

Use \(L(q)\in\mathbb R^{4\times4}\), the matrix of \(x\mapsto qx\). Thus \(L(qr)=L(q)L(r)\). For any start \(N\) form
\[
 H_N=[L(Y_{N+i+j})]_{0\le i,j<m},\quad
 V_{ij}=L(q_j^i),\quad W_{ji}=L(p_j^i),\quad
 D_N=\operatorname{diag}_j L(q_j^N a_j).
\]
Then \(H_N=V D_N W\). This identity uses \(q_j^i a_j=a_j p_j^i\) and never commutes amplitudes through a node without twisting it.

**Invertibility.** First view \(V\) as a quaternion matrix. If a row in its left kernel has coefficients \(b_i\), the polynomial \(P(X)=\sum_{i<m} b_i X^i\) in a central formal variable satisfies \(\sum b_i q^i=0\) at each node. For a real node the central factor \(X-q\) divides \(P\). For a nonreal class put \(\Delta=X^2-2\rho\cos\theta X+\rho^2\). The remainder of \(P\) modulo \(\Delta\) is \(b+cX\). At two distinct nodes of that class it must be zero identically, so \(\Delta\) divides \(P\). At one node it has \(b=-cq\), hence \(\overline{(b+cX)}(b+cX)=|c|^2\Delta\). Consequently the real polynomial \(\bar P P\) contains a double linear factor per real node and one copy of \(\Delta\) per nonreal node, counting the double classes twice. These coprime class requirements total degree \(2m\). The leading coefficient of \(\bar P P\) is a positive norm square for \(P\ne0\), contradicting degree \(\le 2m-2\). Thus \(V\) is invertible by row reduction over the division ring and so is its real representation. The quaternion adjoint of \(W\) has the same form with nodes \(\bar p_j\). The preceding argument applies. All diagonal blocks in \(D_N\) are invertible.

It follows that the data determine
\[
 T=H_{N+1}H_N^{-1}=V\,\operatorname{diag}_j L(q_j)\,V^{-1},
 \qquad
 U=H_N^{-1}H_{N+1}=W^{-1}\operatorname{diag}_j L(p_j)W .
\]
Both are independent of \(N\). Each nonreal \(L(q_j)\) has eigenvalues \(\rho e^{\pm i\theta}\) each twice, since the quadratic has distinct roots and the matrix is real. A real block is scalar. Thus \(T\) is diagonalizable over \(\mathbb C\) and yields every class. A conjugate pair of algebraic multiplicities \(2,2\) is circular, one of \(4,4\) is noncircular. A real root has multiplicity four. For class \(g\), let \(P_g\) be the real spectral projection obtained by polynomial interpolation with value one on its roots and zero on the others. Then the top-left block of \(P_g H_N\) equals \(L(Y_{g,N})\), and \(P_g H_{N+1}\) gives the next value. Apply both to the real unit. For nonreal classes set
\[
 A_N=Y_{g,N},\qquad B_N=(Y_{g,N+1}/\rho-\cos\theta\,A_N)/\sin\theta .
\]
Then
\[
 \binom C S=\rho^{-N}
 \begin{pmatrix}\cos N\theta&-\sin N\theta\\
                 \sin N\theta& \cos N\theta\end{pmatrix}
 \binom{A_N}{B_N}.
\]
For a real root \(\lambda\), use \(C=\lambda^{-N}Y_{g,N}\). A circular class also gives its oriented left node \(q=Y_{g,N+1}Y_{g,N}^{-1}\) and its right node \(p=Y_{g,N}^{-1}Y_{g,N+1}\) directly.

If a bound \(M\ge m\) is known, the size-\(M\) block Hankel matrix has rank \(4m\), by the same rectangular factorization and the invertible leading size-\(m\) matrix. Use that rank to select the smaller pencil, including the zero case. A finite prefix alone does not certify any bound on the future. To test consistency with a proposed finite model, check its reconstructed readings on **all** supplied tags. For a noise-free class count at most \(r\), the worst case needs \(4r\) readings if unrestricted paired coefficients are allowed. Indeed choose \(2r\) distinct nonreal classes and let \(Q\) be the monic polynomial on their \(4r\) complex roots. Lagrange interpolation gives \(\sum_{\lambda} \lambda^k/Q'(\lambda)=0\) for \(0\le k<4r-1\) and one at \(4r-1\). Conjugate coefficients give real readings. Split into two sets of \(r\) classes with the sign negated on the second side. Each has collinear cosine and sine coefficients. Likewise \(2m\) distinct positive real nodes split into two order-\(m\) lists show sharpness of \(2m\) in the unrestricted order model. These examples do not impose the Mellin priors.

## Stability with a smaller tail

Fix all retained classes and their total order \(m\). Let \(\rho_*\) be the smallest retained modulus. Suppose each of the \(2m\) observed tags differs from the retained model by at most \(\epsilon_N\) in norm and \(\eta_N=\epsilon_N/\rho_*^N\to0\). Constants below may depend on the fixed classes, geometry and nonzero amplitudes. They are not uniform near a collision. Tied moduli at the cutoff generally require retaining the entire tie.

Use hats for observed matrices and \(E_i=\widehat H_{N+i}-H_{N+i}=O(\epsilon_N)\), \(i=0,1\). Since \(D_N^{-1}\) has norm \(O(\rho_*^{-N})\), the inverse of \(\widehat H_N\) eventually exists and has the same bound. Thus
\[
 \widehat T-T=(E_1-T E_0)\widehat H_N^{-1}=O(\eta_N),\qquad
 (\widehat T-T)H_N=E_1-\widehat T E_0=O(\epsilon_N).
\]
The second estimate prevents errors from being multiplied by the largest component. On a fixed contour enclosing just the desired class, or a union of small circles around its roots, the resolvents of \(T,\widehat T,U\) are uniformly bounded for late \(N\). Since \(TH_N=H_N U\), the resolvent identity gives
\[
 \big((z-\widehat T)^{-1}-(z-T)^{-1}\big)H_N
 =(z-\widehat T)^{-1}(\widehat T-T)H_N(z-U)^{-1}=O(\epsilon_N).
\]
Integrate around the contour to get \((\widehat P_g-P_g)H_N=O(\epsilon_N)\). Multiplication by \(U\) proves the same with \(H_{N+1}\). Therefore both recovered **window** amplitudes have absolute errors \(O(\epsilon_N)\). This proof still works when the first sample or the entire cosine coefficient of one component vanishes.

For each individual complex root \(\lambda\) of modulus \(\rho\), write \(P_\lambda\) for its spectral projector. Then \(H_N^{-1}P_\lambda=O(\rho^{-N})\) by the factorization. For any perturbed eigenvalue \(\widehat\lambda\to\lambda\) take a unit left eigenvector \(v\). For \(\mu\ne\lambda\), \((\widehat\lambda-\mu)vP_\mu=v(\widehat T-T)P_\mu=O(\eta_N)\), so \(\|vP_\lambda\|\) is bounded below. Applying the same equation at \(\lambda\), with \((\widehat T-T)H_N=O(\epsilon_N)\), gives
\[
 |\widehat\lambda-\lambda|=O(\epsilon_N/\rho^N).
\]
Eigenvalues converge as multisets by characteristic polynomial continuity. Cluster near each root and average within the cluster. For exponentially decaying \(\eta_N\), joining distances \(\le N^{-2}\) eventually implements the clustering without prior gap data. For a general unknown \(o(1)\) rate this numerical rule is not justified. Use the conjugate pair or real center to estimate \(\rho,\theta\). The inverse rotation above then gives origin coefficients to \(O((N+1)\epsilon_N/\rho^N)\). Thus a quantitative tail such as \(\epsilon_N=O((N+1)^A \tau^N)\), \(\tau<\rho_*\), permits full recovery at the origin. Bare \(\eta_N\to0\) already suffices for the node limits and the two normalized window values. Back-extrapolation can amplify phase error by \(N\).

## What is observable

* **A failed small pivot.** \(Y_k=i^k-j^k\) starts at zero. Its only class has \(C=0,\ S=i-j,\ \theta=\pi/2\), order two. The leading size-one inverse fails but the size-two real block matrix is invertible. Replacing \(i,j\) by \(k,-k\) using the split formula gives identical data forever. A recovered pair of poles is no certificate of the original axes. In contrast \(i^t+j^t(i+j)=(1+i+j)i^t\) has only order one, since both right nodes are \(i\). The apparent size-two inverse must fail.
* **Physical order and gauges.** For \(Lq^kR\) with nonzero unknown factors, left and right recovered nodes are \(LqL^{-1}\) and \(R^{-1}qR\). The transformation \((L,q,R)\mapsto(Lh^{-1},hqh^{-1},hR)\) for \(h\ne0\) preserves every reading. A calibrated left or right factor fixes \(q\). A known one-sided model fixes the ratio order. For two prescribed distinct left nodes in one class, solve \(C=a_1+a_2,\ S=U_1 a_1+U_2 a_2\) by \(a_1=(U_1-U_2)^{-1}(S-U_2 C)\). With three arbitrary amplitudes in that class the extra coefficient can vary freely. Real nodes alone encode no imaginary axis.
* **Mellin orientation.** For a putative shift \(q=\exp(2\alpha-2I\log R)\) and unknown pure unit \(I\), \(|q|\) fixes \(\alpha\). Even the radius strip of [UnitGrid31](../../hex-final31/grid/UnitGrid31.lean) may allow both signs. At index one \(R_\pm=\exp(\pi/2\pm0.01)\) lie between \(3\pi/2\) and \(2\pi+1\). Opposite choices of \(I\) yield exactly the same \(q\). This is a counterexample for the strip alone, with unconstrained amplitudes. It does not assert that both radii are cosine roots. A calibrated common slice with known orientation restores the signed complex shift. Alternatively for a pure unit-coupling coefficient \(C=\exp(-(\log R+I\alpha)/2)\), \(|C|=R^{-1/2}\) directly fixes \(R\), and \(\operatorname{Im} C\) fixes the axis when \(\sin(\alpha/2)\ne0\). A known norm of a multiplicative calibration suffices for the radius. Unknown arbitrary calibration destroys that inference.
* **Ordinary four-channel recurrence.** Without using \(L\), let \(d\) count distinct complex scalar roots, taking a conjugate pair twice. Stack \((Y_{N+i+j})_{0\le i<s,\ 0\le j<d}\) as a \(4s\times d\) real matrix. Full column rank is the exact test for uniqueness of the monic degree-\(d\) recurrence fitted on these shifts, provided it is consistent. At \(s=d\), complexification factors this matrix into columns \((\lambda^i c_\lambda)_{i<d}\), diagonal \(\lambda^N\) and a Vandermonde matrix. Each \(c_\lambda\ne0\), and applying the inverse scalar Vandermonde along the shift index separates the columns. Thus \(2d\) samples suffice. The real block pencil improves this to \(2m\) when circular nonreal classes occur. Neither recurrence resolves hidden decompositions sharing the same grouped coefficients.

## Checks and scope

[Check.py](Check.py) uses exact fractions. It checks a mixed order-five stream with four classes of modulus five, including a zero first reading. At starts zero and three the size-five and size-six matrices both have rank 20. It checks the entire characteristic polynomial by interpolation and 17 propagated values at each start. It also checks the two collapsed-class examples and the real lower bound through order five. These are finite checks of the algebra, separate from the written asymptotic proof.

The local catalogue loaded SuperZeta.UnitGrid31.integer_grid from grid-bd0ceccb84 at d1566c89a6c6363dc2eff27cafe47bbb4092e3656cc5405cefdafb9d1ce5c31b. Its first discovery bridge [RawHankel31.node_inj](../../hex-final31/hankel/RawHankel31.lean#L89) uses [MellinFilter31.node_norm](../../hex-final31/MellinFilter31.lean) together with angular ordering and positive spacing to separate complex nodes. The full direct graph audit at 86f4cb0c5e7f09f423b3b7fa9f840274d3cb6e3e1dfeb10b6c38b6abc45e5ba9 found that edge with zero missing names, standard axioms and a graph back-edge flag. That result does not supply the quaternion expansion. The earlier [two-mode calculation](../../delta-cylinder/Stitch.md) treats a scalar recurrence. No new Lean jobs or replay were performed.
