# Quaternion recovery from one Hankel window

Written proof and [exact rational tests](Check.py). No Lean replay is claimed.
Compare [the scalar construction, part 2](../../hex-final31/Report.md).

**Two outputs from the same \(2n+2\) readings.** The bottom-right Schur pivot gives the ordered replacement for the scalar determinant ratio. Its limit is a conjugate of the requested multiplier, and the smaller pivots undo that conjugation. A second construction, the companion matrix, gives exact recovery for a finite model and a better error estimate with a tail. It also allows equal moduli in distinct quaternion conjugacy classes.

## Signals and what can be observed

Fix \(r=n+1\). Use only \(F(N),\ldots,F(N+2r-1)\) in Hamilton's real quaternions. Suppose on this window
\[
 F(k)=\sum_{j<r} a_jq_j^k b_j+e_k,\qquad
 \epsilon_N=\max_{0\le t<2r}|e_{N+t}|=o(\rho_*^N),\quad
 \rho_*=\min_j \rho_j,\quad \rho_j=|q_j|>0.
\]
The nonzero \(a_j,b_j,q_j\) are fixed. Errors may include both the tail and measurement errors. For instance, an absolutely convergent tail at a fixed \(N_0\) with all remaining moduli \(\le \sigma<\rho_*\) contributes \(O(\sigma^N)\), since each term at \(N+t\) is bounded by its norm at \(N_0\) times \(\sigma^{N+t-N_0}\) for \(N\ge N_0\). A polynomial times that geometric rate also suffices. For the two outputs define
\[
 x_j=a_jq_j a_j^{-1},\qquad y_j=b_j^{-1}q_j b_j,\qquad c_j=a_j b_j.
\]
The \(j\)th reading is \(x_j^k c_j=c_j y_j^k\). Any change
\((a,q,b)\mapsto (a g,g^{-1}qg,g^{-1}b)\) with \(g\ne0\) preserves every reading. Thus one can recover the full axes of \(x_j,y_j\), but the original axis of \(q_j\) requires a known frame. In the simple model \(q_j^k b_j\), \(x_j=q_j\). A conjugacy class is specified by real part and norm, with defining real polynomial
\(\Delta_x(X)=X^2-2\operatorname{Re}(x)X+|x|^2\).

Write \(H_N=[F(N+i+j)]_{i,j<r}\) and \(H_N^0\) for its error-free version. A left and a right Vandermonde give
\[
 H_N^0=V D_N W,\quad
 V_{ij}=x_j^i,\quad (D_N)_{jj}=x_j^N c_j,\quad W_{ji}=y_j^i .
\]
The order of all products below matters.

## The ordered pivot

Assume \(\rho_0>\cdots>\rho_n>0\) in this section. For each \(0\le j\le n\) partition the leading \((j+1)\)-block as
\(\left[\begin{smallmatrix} A&b\\c&d\end{smallmatrix}\right]\).
Set
\[
 S_j(N)=d-c A^{-1}b,\quad S_0(N)=F(N),\qquad
 Z_j(N)=S_j(N+1)S_j(N)^{-1}.
\]
All indicated inverses exist eventually. On a commutative slice \(S_j=\det H_{j+1}/\det H_j\), so this is exactly the original ratio. In general the order on the right of \(S_j(N+1)\) selects the left frame.

Use a **central** indeterminate \(X\), left coefficients and evaluation \(p(x)=\sum_i p_i x^i\). Define theoretical quantities only for the proof,
\[
 p_0=1,\qquad z_j=p_j(x_j)x_jp_j(x_j)^{-1},\qquad
 p_{j+1}=(X-z_j)p_j.
\]
Then \(Z_j(N)\to z_j\). To recover the left node from these same readings, start with \(Y=Z_j(N)\) and for \(i=j-1,\ldots,0\) perform
\[
 \boxed{\displaystyle
 Y\ \leftarrow\ (Z_i(N)-\overline Y)^{-1}Y(Z_i(N)-\overline Y).}
\]
The result tends to \(x_j\). Run the same algorithm on the entrywise conjugated sequence and conjugate its answer to obtain \(y_j\). Indeed the conjugated terms are \(\bar b_j\bar q_j^k\bar a_j\), with left nodes \(\overline{y_j}\). Their pivots are \(\overline{S_j(N)}\) by adjoint symmetry of the Hankel indexing. Thus the opposite ratio \(S_j(N)^{-1}S_j(N+1)\) carries the right-frame information.

### Triangular elimination

Direct expansion gives
\[
 p_{i+1}(x)=p_i(x)x-z_i p_i(x).
\]
Every old zero stays zero. At an unused node this factors as
\((p_i(x)x p_i(x)^{-1}-z_i)p_i(x)\), which is nonzero because the classes differ. The argument only needs distinct classes. Applying the monic rows \(p_i\) to \(V\) produces an upper triangular matrix with diagonal \(p_i(x_i)\ne0\). This proves invertibility, and the same proof on the adjoint of \(W\) proves its invertibility. It also proves uniqueness of the monic polynomial of degree \(r\) vanishing at all \(x_j\), by subtracting any two and using \(V\).

Each step conjugates the current node \(x\) to \(y=(x-z)x(x-z)^{-1}\). From \(y(x-z)=(x-z)x\) and \(x^2=2\operatorname{Re}(y)x-|y|^2\) we get \((z-\bar y)x=y(z-\bar y)\). The denominator stays nonzero in distinct classes. Iterating the inverse in reverse order proves the decoder once the pivot limit is known. The extra rotations can be large. With \(x_0=2\mathbf i,\ x_1=\mathbf j\) the second limit is \((-4\mathbf i-3\mathbf j)/5\).

### Inverse corner and error bound

It suffices to work at \(j=n\). At any smaller \(j\) absorb the later terms into its error. Define \(A_i=(V^{-1})_{in}\), \(B_i=(W^{-1})_{ni}\). From the last transformed row,
\(A_n=p_n(x_n)^{-1}\), since the row of coefficients of \(p_n\) multiplied by \(V\) is zero except for its last entry \(p_n(x_n)\). The adjoint argument gives \(B_n\ne0\). Therefore
\[
 ((H_N^0)^{-1})_{nn}
 =\sum_{i\le n} B_i c_i^{-1}x_i^{-N}A_i,\qquad
 d_N=B_n c_n^{-1}x_n^{-N} A_n .
\]
In particular \(d_{N+1}^{-1}d_N=A_n^{-1}x_n A_n=z_n\).
Even for a finite model the earlier summands generally change the finite pivot ratio.

Use the maximum absolute row-sum matrix norm and
\(K=\|W^{-1}\|\|V^{-1}\|\max_i|c_i|^{-1}\).
Then \(\|(H_N^0)^{-1}\|\le K\rho_n^{-N}\). When \(h_N=r K\epsilon_N\rho_n^{-N}<1\), the Neumann series makes the observed matrix invertible with inverse perturbation bounded by \(K\rho_n^{-N}h_N/(1-h_N)\). The leading block is invertible eventually by the same argument at size \(n\). Block elimination gives \(t_N=S_n(N)^{-1}=(H_N^{-1})_{nn}\) and
\[
 \frac{|t_N-d_N|}{|d_N|}\le
 \eta_N:=
 \frac{\sum_{i<n} |B_i| |c_i|^{-1}|A_i|(\rho_n/\rho_i)^N
          + K h_N/(1-h_N)}
 {|B_n||c_n|^{-1}|A_n|}.
\]
Use the shifted window error at \(N+1\), or the same common upper bound for both blocks in a single window. If \(\eta_{N+1}<1\), subtract \(t_{N+1}z_n\) from \(t_N\) to get
\[
 |Z_n(N)-z_n|\le \rho_n\,\frac{\eta_N+\eta_{N+1}}{1-\eta_{N+1}}.
\]
For inverse twists there is a useful finite propagation bound. Let \(d=z-\bar y,\ \widehat d=\widehat z-\overline{\widehat y}\), and \(E=|\widehat y-y|+|\widehat z-z|<|d|\). The output error is at most
\[
 |\widehat y-y|+\frac{2|y|E}{|d|-E}.
\]
Indeed multiply the output difference by \(\widehat d\) on the left and separate the input difference from \(y(\widehat d-d)-(\widehat d-d)x\). This explains why the slowest preceding gap can govern accuracy after undoing the rotations.

## A companion matrix with no earlier-mode error

Now require only pairwise distinct conjugacy classes. Define
\[
 C_N=H_{N+1}H_N^{-1},\qquad
 C=V\operatorname{diag}(x_j)V^{-1}.
\]
For \(\epsilon_N=0\) these are equal for every \(N\). The first \(r-1\) rows of \(C_N\) shift to the next row because the data windows overlap. With \(\gamma_i=(C_N)_{r-1,i}\), form
\[
 P_N(X)=X^r-\sum_{i<r}\gamma_i X^i.
\]
In the exact case the last row of \(CV=V\operatorname{diag}(x_j)\) gives \(P_N(x_j)=0\), hence \(P_N=p_r\). No leading subblock inverse is required.

### Computing the nodes from the coefficients

Take the coefficientwise quaternion conjugate \(P_N^*\). The real polynomial \(P_N P_N^*\) is obtained by a sum of four squares of real component polynomials. In the exact case
\[
 p_r p_r^*=\prod_{j<r}\Delta_{x_j}
\]
by recursive multiplication, since conjugation reverses products, every \(\Delta\) is central and \(z_j\) is conjugate to \(x_j\). Factor the real polynomial into conjugate pairs, counting a double real root as one pair. For each quadratic factor \(\Delta\), reduce \(P_N\) modulo \(\Delta\) to \(A X+B\). Then
\[
 \boxed{x=-A^{-1}B.}
\]
In fact \((A X+B)(\bar A X+\bar B)\) is divisible by \(\Delta\). If \(A=0\), also \(B=0\) and \(\Delta^2\) divides the norm polynomial, impossible here, including for a double real root. Otherwise this product is \(|A|^2\Delta\), so \(-A^{-1}B\) has precisely this real part and norm and is a zero of \(P_N\). This factors the observable polynomial only. It does not prescribe a node list.

### With a tail

Write \(E_0=H_N-H_N^0,\ E_1=H_{N+1}-H_{N+1}^0\). Both satisfy \(\|E_i\|\le r\epsilon_N\). Since \(C_N-C=(E_1-CE_0)H_N^{-1}\), the preceding Neumann estimate with \(\rho_*\) gives \(C_N\to C\). More sharply,
\[
 (C_N-C)V=(E_1-C_N E_0)W^{-1}D_N^{-1}.
\]
Looking at the last entry of the \(j\)th column gives
\[
 |P_N(x_j)|\le
 r\epsilon_N(1+\|C_N\|)\|W^{-1}\|\,|c_j|^{-1}\rho_j^{-N}.
\]

Each true left root has an invertible real differential. To see this, reorder the theoretical construction with \(x_j\) first. Uniqueness of the monic annihilator gives \(p_r=U(X)(X-x_j)\). Every linear factor of \(U\) belongs to a different class from \(x_j\). Thus \(U\) never vanishes on the class of \(x_j\), by the same product evaluation rule as before. For \(h\ne0\),
\[
 Dp_r(x_j)[h]=\sum_i U_i h x_j^i
              =U(h x_j h^{-1})h\ne0,
\]
by differentiating \(\sum_i U_i(w-x_j)w^i\) at \(w=x_j\). The real inverse function theorem with the coefficients as parameters gives one nearby root \(\widehat x_j\) for each \(j\) when \(N\) is large. Their classes remain distinct, and the factorization algorithm applies to this nearby list by uniqueness. The inverse derivative is locally bounded. Equivalently integrate \(DP_N\) along the short segment and use closeness in operator norm to \(Dp_r(x_j)\). Consequently
\[
 |\widehat x_j-x_j|=O(\epsilon_N/\rho_j^N)
\]
for a matching by the disjoint class neighborhoods. This works also at real nodes without assuming a simple real zero of the degree-\(2r\) polynomial.

With \(\widehat V_{ij}=\widehat x_j^i\), solve
\(\widehat V\widehat m=(F(N),\ldots,F(N+r-1))^t\).
For \(m_j=x_j^N c_j\), each column error in \(\widehat V\) is \(O(\epsilon_N/\rho_j^N)\) and hence contributes \(O(\epsilon_N)\) after multiplication by \(m_j\). The inverse remains bounded, giving \(\widehat m_j-m_j=O(\epsilon_N)\) for every mode. For \(N\epsilon_N/\rho_j^N\to0\), also \(\widehat x_j^{-N}\widehat m_j\to c_j\), by telescoping powers and bounding \((1+O(\epsilon_N/\rho_j^N))^N\). In the exact finite case every \(c_j\) is recovered exactly. To recover \(y_j\) without this stronger tail condition, apply the same companion computation to \(\bar F\) and pair the conjugate outputs by class.

## Limits of the conclusions

* Three modes from one class all obey the same real order-two recurrence \(\Delta\), so the three-column Hankel block is singular. Even two distinct nodes in one class make the inverse twist singular and are outside the theorem. No universal mode recovery exists for a completely arbitrary quaternion sequence without a signal hypothesis.
* In a continuous-time model \(a_j\exp(k\lambda_j)b_j\) the grid resolves the multiplier, with the usual logarithm aliases. At any fixed real increment \(s\), replacing \(H_{N+1}\) by \(H_{N+s}\) with the same error hypothesis gives the conjugate of \(\exp(s\lambda_j)\) in the pivot frame and diagonal entries \(\exp(s a_j\lambda_j a_j^{-1})\) in the limiting factorization by \(V\). The pivot frame can be undone by the **fixed** conjugator \(p_j(x_j)\) computed from the unit nodes. A unit-grid logarithm alone cannot distinguish generators with identical exponentials. A known slice, orientation and a strip as in the scalar proof can resolve this. Arbitrary-frame recovery does not automatically supply them.
* A fixed relative tolerance on the largest reading need not satisfy the absolute window hypothesis for weaker modes. The bounds depend on the Vandermonde conditioning and can diverge as classes approach collision.

## Reproduction and local context

Run `python -B work/hex-quat31/hankel/Check.py` from ERH-Local. It uses only the Python standard library. The finite tests recover all nodes and all mode values from two windows using a bounded integer search for the real quadratics in the test family. General real polynomial factorization is outside the script. It checks gauge invariance, exact inverse-corner formulas, both ordered limits on four modes sampled through size three, and a rank failure on one sphere. The squared inequalities use rational arithmetic. Only decimal displays use square roots and rounding.

In the four-mode run the squared moduli are \(17,10,4,1\). At \(N=48\) the left third pivot error is \(7.48\cdot10^{-10}\), its untwisted node error is \(1.12\cdot10^{-5}\), and the companion polynomial residual at the true third node is \(3.41\cdot10^{-14}\). A residual is not a root error. The exact cases include equal modulus with distinct real parts and a real node.

The loaded complex baseline [RawHankel31.raw_limit](../../hex-final31/hankel/RawHankel31.lean#L157) supplies the shift limit under its Mellin tail and \(h>0\). Its [integer-grid caller](../../hex-final31/grid/UnitGrid31.lean#L103) additionally uses a phase strip. The [existing audit](../../hex-final31/hankel/RawAudit.json) pins the scalar proof. Earlier quaternion [GapHankel](../../liu-research/gap-paint/GapHankel.lean) reads a real square sum, and [OrientedCutoff](../../grand-rh-publish/verification/liu-cylinder/research/hankel/OrientedCutoff.lean) reads a marked mixed coefficient. Neither application supplies the noncommutative inference above. This comparison makes no novelty claim.
