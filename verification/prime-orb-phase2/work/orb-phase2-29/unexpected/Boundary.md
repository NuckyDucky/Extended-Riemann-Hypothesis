# What if cuts are allowed only between complete rectangles?

**Written results.** Use [the same products](Cyclic.md) and observe every labeled cyclic cut between rectangles. Keep all coefficients through the stated degree, with no inserted probe. Assume the horizontal lengths \(x_i>0\) are known. The signed ordinates \(y_i\) are unknown. Repeated cyclic readings need additional data beyond one original scan.

| Horizontal lengths and ordinates | Enough degrees |
|---|---|
| Both signs among the nonzero ordinates | 4 |
| Pairwise distinct horizontal lengths, arbitrary ordinates | 5 |
| Constant horizontal length, arbitrary ordinates | 7 except for the exact ambiguity below |

All three degree bounds are sharp for these classes. The second row applies to the supplement's scaled samples, including the raw one-sign case. For \(w_m=1/m,\ x_m=m^{k/2}\), the actual horizontal length is \(m^{(k-1)/2}\). For distinct positive \(m\) and \(k>1\) these are distinct. The statements concern recoverability from these observations and supply no estimate for their values.

## Two scalar differences

Write \(s=\sqrt3\), \(L_i=x_i|y_i|\), \(F_i=x_i y_i\), \(v_i=(L_i,sF_i)\), \(m=\sum v_i=(L,sF)\) and \(a=\sum x_i v_i=(A,sD)\). Here \(m\) denotes a vector. Let \(P\) start at rectangle \(i\), \(P'\) at the following rectangle. Let \(H_j=[T^j]P\). The quadratic and cubic coefficients determine \(m,a\), since their \((\mathbf j,\mathbf k)\) coordinates are \((-L,sF),(-sD,-A)\). Writing \(\Delta_j=[T^j]\,(P-P')\) gives
\[
d_i=(\Delta_4)_{\mathbf i}/2=\det(m,v_i),\qquad
e_i=(\Delta_5)_{\mathbf i}/2=\langle a-x_i m,v_i\rangle .
\]
Indeed \(P=R_iB,\ P'=BR_i\). Both factors have constant one and linear zero. The differences come from \([R_{i,2},H_2]\) and \([R_{i,2},H_3]+[R_{i,3},H_2]\) because the two self terms cancel. Hamilton multiplication gives the displayed identities. See the original fourth swap and [checked calibration and difference](../../../../orb-cylinder/proofs/PrimeOrbQuaternionProduct29.lean#L90).

If both signs occur, \(L>|F|\). Then \(d_i=s(L F_i-F|F_i|)\) has the sign of \(F_i\) and
\[
F_i=\frac{d_i}{s(L-\mathop{\mathrm{sgn}}\nolimits(d_i)F)} .
\]
At the least-squares residual the total \(F=0\), making this a simple division by \(sL\) unless all residuals vanish.

For general ordinates, \(m=0\) means every ordinate is zero. Otherwise the two rows determining \(v_i\) have determinant \(x_i\|m\|^2-\langle a,m\rangle\). Thus **only one horizontal length** can be exceptional. With distinct lengths, solve at the others and use \(m\) to recover the omitted vector. The two scalar identities and the last inversion work also for known nonzero signed \(x_i\) if \(m\ne0\).

## Stability for positive distinct lengths

Assume \(n\ge2,\ 0<x_i\le B\), and pairwise gaps \(\ge\delta>0\). Compare two true data sets at these same lengths. Suppose \(m,a\) change by at most \(\epsilon\) in Euclidean norm and each \(d_i,e_i\) changes by at most \(\epsilon\), where \(0<\epsilon\le1\). The bounds involve only individual measured coefficients and fixed factors. Two fits within a given tolerance can be compared at twice that tolerance.

Set \(K=\max(4,3+2(3+8B)/\delta)\). Then
\[
\max_i|y_i-y_i'|\ \le\ \frac{1+(n-1)K}{s\min_i x_i}\sqrt{\epsilon}.
\]
To prove this, take \(R=\|m\|\ge\|m'\|\) by reversing the two data sets if needed. Each vector has norm \(2L_i\le2R\), and \(\|a\|\le2BR\). If \(R\le\sqrt{\epsilon}\), the triangle inequality suffices. Otherwise omit the index nearest to \(\langle a,m\rangle/R^2\) in horizontal length. All other lengths are at least \(\delta/2\) from this number. Resolve \(z_i=v_i-v_i'\) along the unit direction \(m/R\) and its perpendicular, with components \(\alpha,\beta\). Subtraction gives
\[
R|\beta|\le\epsilon(1+2R),\qquad
|\langle a-x_i m,z_i\rangle|\le\epsilon(1+2(1+B)R).
\]
Hence \(|\beta|\le3\sqrt\epsilon\), and \((\delta/2)|\alpha|\le(3+2B)\sqrt\epsilon+2B|\beta|\). Summing the resulting norm bounds and using the total \(m\) controls the omitted index. Finally the second component gives \(\|z_i\|\ge s x_i|y_i-y_i'|\). For one fixed common sign the stronger denominator \(2\min_i x_i\) applies.

The exponent \(1/2\) is optimal even with the full degree-five products and positive ordinates. Let \(x_i=i\) for \(1\le i\le5\). Compare \(y_i=11\lambda\) with \(y_i'=(11+h_i)\lambda\), \(h=(5,-10,10,-5,1)\), as \(\lambda\downarrow0\). The four moments \(\sum i^k h_i\) vanish for \(k=1,\ldots,4\). At zero the rectangle is scalar \(1+x_i^2T^2\). Its term linear in the positive ordinate is \(2x_iT^2 N-2x_i^2T^3 u\), with \(u=(s\mathbf j+\mathbf k)/2,\ N=\mathbf i u\). Multiplying by the other scalar factors through degree five uses only those four moments. All cyclic coefficients therefore differ by \(O(\lambda^2)\), whereas ordinates differ by order \(\lambda\).

For \(k=4,6\) on \(1\le m\le M\), one may take \(\delta=1,\ B=M^{(k-1)/2}\). The inverse error bound grows at most polynomially in \(M\), even after restoring the ordinate normalization by \(m^{(k+1)/2}\). This concerns absolute coefficient errors. The cost of obtaining the products is separate.

## Why a constant horizontal length needs degree seven

Let \(x_i=x>0\). We have handled both signs together. If \(L>0,\ |F|=L\), the common nonzero sign \(\sigma\) is known. Put \(t_i=|y_i|\), \(u=(\sigma s\mathbf j+\mathbf k)/2\), \(N=\mathbf i u\). In the orthonormal basis \(\mathbf i,u,N\),
\[
R_t=1+(x^2+t^2)T^2-x^2t^2T^4
       +2xtT^2\big(N+T(t\mathbf i-xu)\big).
\]
For any product \(P\) starting at a complete rectangle let \(n_j,i_j\) be the coefficients along \(N,\mathbf i\) at power \(j\). With \(w_i=xt_i,\ E_i=x^2+t_i^2,\ E=\sum E_i\), direct multiplication gives
\[
n_2=2L,\quad i_3=2\sum w_i t_i,\quad
n_4=2\sum w_i(E-E_i),\quad
i_5=2\sum w_i t_i(E-E_i).
\]
Indeed \(n_3=i_2=i_4=0\). The two ordered mixed imaginary products in \(i_5\) cancel pairwise since both cubic \(u\) components have the same ratio \(-x\) to their quadratic \(N\) components. Set \(\mu=i_3/n_2\). Taking the distribution \(w_i/L\) gives
\[
(i_5-\mu n_4)/n_2=-\mathop{\mathrm{Cov}}\nolimits(t,t^2)\le0 .
\]
The covariance is half the average of \((t-t')^2(t+t')\) for two independent draws. It vanishes exactly when all positive magnitudes coincide.

Suppose two lists with the same measured cyclic products through degree seven have distinct magnitudes \(t,b\) at a common position. Denote the two shared consecutive products by \(P,P'\), working modulo \(T^8\). We have \(PR_t=R_tP'\) and \(PR_b=R_bP'\). The polynomial \(R_b\overline{R_b}\) is central with constant one, hence invertible modulo \(T^8\). Consequently \(P\) commutes with \(D=R_t\overline{R_b}\). Conjugation acts on quaternion coefficients and fixes \(T\).

For \(D\), use capital letters \(N_j,I_j\) for the same two components. Expanding the displayed \(R_t\) gives
\[
N_2=2x(t-b),\quad I_3/N_2=t+b,\quad
N_4/N_2=x^2-tb,\quad I_5/N_2=x^2(t+b),
\qquad N_3=I_2=I_4=0 .
\]
Commutation forces \(P_N D_{\mathbf i}=P_{\mathbf i}D_N\) by the \(u\) component of the commutator. Degree five first gives \(\mu=t+b\). Degree seven now gives
\[
-\mathop{\mathrm{Cov}}\nolimits(t,t^2)
=\frac{i_5-\mu n_4}{n_2}
=\frac{I_5-\mu N_4}{N_2}
=\mu tb .
\]
Thus one of \(t,b\) is zero and all positive magnitudes are the same. Conversely any list with one repeated positive magnitude and some zeros loses their positions at **all orders**, since \(R_0\) is scalar and every other factor is identical. The magnitude is \(\mu\), its count is \(L/(x\mu)\), and these determine the entire ambiguity. The all-zero case is unique. Outside this exception degree seven recovers every position. One can test at most two candidates at each step, since the \(u\) component of \(\Delta_5\) is \(8xt_i L(\mu-t_i)\). Check candidates by \(P R_t=R_tP'\) through degree seven.

## Sharp examples

* For both signs, use the first [corner example](Cyclic.md#sharpness-written).
* For distinct lengths, take the eight sorted lengths in \(A\cup B\), with \(A=\{1,8,10,17\}\) and \(B=\{2,5,13,16\}\). Give \(A\) ordinate 1 and \(B\) ordinate 2, then interchange 1 and 2. The power sums on the two sets agree through exponent 3. In degrees two and three all sums therefore agree. At degree four the self terms are \(-x_i^2t_i^2\). Pair products involve only \(E_i=x_i^2+t_i^2\) and \(w_i=x_it_i\), with common imaginary direction. Their sums follow from totals of \(E_i,w_i,E_i^2,w_i^2,E_iw_i\), unchanged by those same moments. Every complete cut agrees through four.
* For \(x=1\) compare \((1,2,2,1,4,4)\) and \((2,1,1,2,4,4)\). Their first four factors are respectively \(AB,BA\) with \(A=R_1R_2,\ B=R_2R_1\). Since \(A-B\) starts at degree five and \(A-1\) starts at two, these products agree through degree six. At any subsequent cyclic cut the degree-five difference across one rectangle is \(8t_i L(\mu-t_i)u\) and the degree-six difference is \(8t_i L(\mu-t_i)N\), obtained by commuting the cubic terms. Here \(\mu=3\), so both are unchanged by exchanging 1 and 2. Hence all cuts agree through six. The [exact multiplication](CheckWalk.py) checks each matched cut and records degree seven as the first discrepancy in the log.

These proofs use finite polynomials with their original edges. The square-root scaling limit in the supplement removes the local cubic term, so the same argument does not transfer directly to that limit.
