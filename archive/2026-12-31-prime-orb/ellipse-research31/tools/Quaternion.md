# What survives the ordered integral after grouping by product

Written proof using the actual coefficient table and [Fold31](../fold/Fold31.lean). The tests in [Quaternion.py](Quaternion.py) are separate finite checks. No new Lean build. The indicator of a **positive even count** selects a population. Its signed value can be negative.

## Three consequences

1. If \(t\) turn primes above \(z\) divide \(n\), of which \(d\) are repeated, then the signed log coefficient in any one singleton layer has absolute value at most \(2^{-t-d}\) times its mass coefficient after the common sign is removed. The same holds for the positive-even block, separately in each \(\log p\) coordinate. There is a positive integral three-class lift even after dividing off \(t\) turn operators.
2. For rough \(n\) with no inert factor, the quaternion exchange of two distinct layers is nonzero **exactly** when some turn prime repeats and at most one turn exponent is divisible by three. This detects a real difference between layers. The exchange vanishes on the squarefree part even when the signed term is maximal.
3. In harmonic absolute cost over rough products the entire correction to the simple radial term is \(O(z^{-1})\) times the truncated absolute product sum, uniformly in the final cutoff. A proof with explicit constants appears below.

## Local coordinates and the logarithmic mark

Use the mass and signed rows \(a_M,a_S\) in that order (Lean booleans false, true). For \(j\ge0\) set \(a_j=a(p^j)\), and for \(e\ge1\) put \(R_e=a_1a_{e-1}\) and \(\lambda_e=\Lambda_a(p^e)/\log p\). All row operations here are componentwise. The local inverse polynomial in [SexticBridge31](../gao-link/SexticBridge31.lean) gives this table by expansion and logarithmic differentiation. The vanishing away from powers also follows by differentiating the product formally or from the [dual-number argument](../../../L37/revision-work/verification/liu-cylinder/research/hankel/EllipseLogPaint.lean).

|prime|\(a_j\) as \((M,S)\)|\(R_e\)|\(\lambda_e\)|
|---|---|---|---|
|principal split|\((j+1,j+1)\)|\((2e,2e)\)|\((2,2)\)|
|turn|\((j+1,u_j)\)|\((2e,-u_{e-1})\)|\((2,3[3\mid e]-1)\)|
|inert|\(([2\mid j],[2\mid j])\)|\((0,0)\)|\((2[2\mid e],2[2\mid e])\)|
|23|\((1,1)\)|\((1,1)\)|\((1,1)\)|

Here \(u_j=1,-1,0\) periodically starting at zero. On unramified primes the signed mark is exactly \(2-N(g^e)\), with \(N\) the number of noncommuting swap tests in [Swap](../../swap29/Analysis.md). This uses the power **at the original prime**. The density or distribution of classes is not assumed. The winding projector \(P=(I+T+T^2)/3\) and \(Y_p=p^2P+p^{-2}(I-P)\) in [ClassWalk23](../../p2m/phase23/classwalk/README.md) supply the first signed coefficient from the Gram log determinant divided by \(4\log p\) for \(p>23\). The power table here uses the local recurrence, not powers of that determinant.

Write \(r=\omega(n)\), \(R=\prod_{p^e\parallel n}R_e\), \(R^{(p)}=\prod_{q\ne p}R_{v_q(n)}\). Let \(Q_k\) be \((-1)^k[x^k]\) of \(\mu_x*(a\log)\), and use the same layer convention without the log. For a nonnegative mix \(w_k\) put \(A_j=\sum_{k=0}^j w_k {j\choose k}\). For the block take \(w_k=2\) on positive even \(k\) and zero elsewhere. Then \(A_0=0\), \(A_j=2^j-2\) for \(j\ge1\).

For rough \(n>1\) the unlogged answer is \(A_r R\). The coefficient of \(\log p\) in the logged answer is
\[
 R^{(p)}\big[A_r(e-1)R_e+A_{r-1}\lambda_e\big]. \tag{1}
\]
Indeed for marks \(p^i\), \(1\le i<e\), the remaining support has size \(r\), while for \(i=e\) it has size \(r-1\). The partial sum equals \(a_1\sum_{i=1}^{e-1}a_{e-1-i}\lambda_i=(e-1)R_e\) from \(a*\Lambda_a=a\log\). This grouping before taking absolute values matters. If exactly one prime \(p\le z\) divides \(n\), only its full mark survives, giving \(A_{r-1}\lambda_e R^{(p)}\log p\). Two small primes kill the entire log answer. All log answers at 1 are zero.

## Positive class lift and sharp contraction

In the convolution ring of the cyclic group of order three use \(I=(1,0,0)\), \(T=(0,1,1)\), \(J=I+T\). A symmetric class vector \((x,y,y)\) has two multiplicative coordinates \(M=x+2y,\ S=x-y\). Thus \(T=(2,-1)\) in these coordinates and \(T^{-1}=J/2-I\) over the rationals. Positivity is \(-M/2\le S\le M\). The mass/trace receiver drops the orientation of the two inverse turns.

For turn \(p\), the lift of \(a_j\) is the sum of the \(j+1\) monomials \(g^{2i-j},0\le i\le j\), in a generator \(g\). Thus \(R_e=T a_{e-1}\). At a marked turn let \(A=A_r,\ B=A_{r-1}\), so \(0\le B\le A\). Strip one \(T\) from (1)'s bracket. If \(3\nmid e\) the result is \(A(e-1)a_{e-1}+BI\). Otherwise it is
\[
 A(e-1)(e/3)J+B(-1,1,1)\ge0.
\]
For integer layer weights the result has integer coordinates. All remaining nonturn factors are nonnegative multiples of \(I\). The lone small-prime mark also lifts positively, but no stripping is needed there. Hence for \(t=\#\{p>z:p\mid n,\ p\ \text{turn}\}\)
\[
 -M/2\ \le\ (-2)^t S\ \le\ M. \tag{2}
\]
The lift after stripping has coordinates \((M+2(-2)^t S,M-(-2)^t S,M-(-2)^t S)/3\). This holds in each formal log coordinate and without a log.

Each repeated turn gives a further absolute factor \(1/2\) after stripping. For an unmarked repeated turn this follows from \(|u_{e-1}|/e\le1/2\). For a marked one the stripped signed/mass ratio, when defined, is
\[
 \frac{A(e-1)u_{e-1}+B(1-3[3\mid e])}{Ae(e-1)+B}.
\]
For \(e=2\) its absolute value is \((A-B)/(2A+B)\). For \(e\ge3\) the numerator has modulus at most \(A(e-1)+2B\), and at \(e=3\) only \(2B\) remains. These give the asserted factor. Thus
\[
 |S|\le2^{-t-d}M,\qquad d=\#\{p>z:p^2\mid n,\ p\ \text{turn}\}. \tag{3}
\]
For squarefree rough products of split primes, \(S=(-1/2)^t M\) exactly. For all turn exponents two, the layer \(k=r\) attains (3) in the log row. One must distinguish absolute contraction from another positive division by \(T\). At \(e=4\) the stripped ratio \((3A+B)/(12A+B)\) exceeds \(1/4\) for \(B>0\), so a second positive stripping fails there. At other \(e\ge2\) it is at most \(1/4\) and at least \(-1/2\), which suffices for a second nonnegative lift over the rationals.

## Quaternion readout and exact exchange

On the symmetric lift the [Perrin frame](../../alpoge-local-437/plane23/QuaternionHistory.md) is \(U(x,y,y)=(x-y)(\mathbf i-\mathbf j)\). Two such inputs are parallel, so the ordered triple \(\operatorname{Re}(UV(\mathbf i+\mathbf j+\mathbf k))\) vanishes. The [triangle jet](../../lean-night/quaternion/QuaternionTriangle.lean) at reference \(\mathbf j\) still recovers \(x,y\) through imaginary coordinates \((2y,0,-2x)\) of its mixed reading. This distinction explains why a zero ordered triple alone cannot exclude the signed term.

Paint the two retained coordinates by \(q(M,S)=M\mathbf j+S\mathbf k\). For a list \(L\) of increments the [chronological integral](../../orb-phase2-29/area/PrimeOrbQuaternion29.lean) is \(\mathcal I(L)=\sum_{i<j}q_iq_j\). The [scan exchange](../../orb-det-quat29/PrimeOrbResponseScan29.lean) is
\[
 [\mathcal I(L L')-\mathcal I(L'L)]_{\mathbf i}
 =2\det\left(\sum L,\sum L'\right).
\]
This follows by cancelling both internal sums and using \(\mathbf j\mathbf k=-\mathbf k\mathbf j=\mathbf i\), so it works over real log increments even though the recorded Lean scan uses rational planes. The mixed jet exchange is twice this value. A swap of scan order changes its sign.

Assume \(n>1\) rough without inert factors. For layer \(k\) take the list of increments (1) times \(\log p\). Put
\[
 L_0=\log(n/\operatorname{rad}n),\quad V=R L_0,\quad
 W=\sum_{p^e\parallel n}R^{(p)}\lambda_e\log p .
\]
Then \(Q_k={r\choose k}(V+(1-k/r)W)\). For \(0\le k\ne l\le r\) the exchange equals
\[
 2{r\choose k}{r\choose l}\frac{k-l}{r}\,L_0
 \sum_{p^e\parallel n}\det(R,R^{(p)}\lambda_e)\log p. \tag{4}
\]
The same identity compares any two mixtures by replacing the binomial prefactor before \(L_0\) with \(2(A_r B_{r-1}-B_r A_{r-1})\) for their two weight sequences. In particular the unlogged block \(A_r R\) against its own log row has exchange \(2A_r A_{r-1}\det(R,W)\). For \(r\ge3\) this gives the same detection criterion below, with no need to store the separate singleton layers.

If two turn exponents are multiples of three, then \(R_S=W_S=0\). With exactly one such prime the determinant coefficient at that prime is \(2 R_M R_S^{(p)}\ne0\) and others vanish. With no such primes the determinant coefficient is
\[
 R_MR_S\left(\frac{\lambda_{e,S}}{R_{e,S}}-\frac{\lambda_{e,M}}{R_{e,M}}\right).
\]
It vanishes at 23 and principal primes. At turns the parentheses are \(1-1/e\) for \(e\equiv1\pmod3\) and \(-1-1/e\) for \(e\equiv2\pmod3\). Distinct prime logs are rationally independent by unique factorization after clearing denominators and exponentiating. Thus (4) is nonzero exactly when \(d>0\) and at most one turn exponent is divisible by three. In this case \(L_0>0\). No independence of products of logarithms is needed.

There is a sharp size constraint. For a fixed \(n\) all nonzero signed log readings of nonnegative mixtures have the same sign. When there is no defect this is the sign of \(R_S\), since at a turn with \(e\equiv2\) the bracket after dividing by \(R_{e,S}\) is \(A_r(e-1)-A_{r-1}\ge0\), and all other cases have nonnegative multipliers. A single defect leaves just its full mark, and two leave zero. Thus whenever (4) is nonzero, (3) puts both slopes on the same side of zero within distance \(1/4\) of it. Consequently
\[
 |\mathrm{exchange}_{k,l}|\le M_k M_l/2
\]
where \(M_i\) is the summed log mass of the layer. Equality holds for a turn square \(p^2\) at \(k=0,l=1\) with slopes \(0,1/4\). For examples of the determinant, take \(z=0\) and \(n=12,24,216\). The respective coefficients of \(\log2\) in \(\det(R,W)\) are \(12,-24,0\). At 216 every signed layer vanishes. At \(708=2^2\cdot3\cdot59\) one has \(R=(16,-2)\), \(\det(R,W)=48\log2\), so the exchange between the positive-even unlogged and logged blocks is \(1152\log2\). In contrast at a squarefree product of at least three principal primes the block log term has signed value equal to positive mass and every exchange in (4) is zero. At \(z=0\), for instance, take \(59\cdot101\cdot167\) from the principal form. This prevents deducing a signed saving solely from vanishing exchange.

## A uniform harmonic consequence

For integer \(z\ge1\), \(X\ge1\), either scalar row \(a\), and rough \(n>1\), write \(Q(n)\) for the positive-even log block and
\[
 F(n)=2^{\omega(n)}|R(n)|,\quad F(1)=1,\quad
 D(n)=Q(n)-A_{r-1}R(n)\log n,\qquad D(1)=0.
\]
Then
\[
 \sum_{\substack{n\le X\\ n\ \mathrm{rough}}}\frac{|D(n)|}{n}
 \le \frac{176\log4}{z}\sum_{\substack{m\le X\\m\ \mathrm{rough}}}\frac{F(m)}m. \tag{5}
\]
In fact the same bound works for any \(0\le w_k\le2\) with \(A_r\le2^r\) for all \(r\), including any one layer. By (1) the error in the \(\log p\) coefficient equals
\[
 R^{(p)}\{(A_r-A_{r-1})(e-1)R_e+A_{r-1}(\lambda_e-R_e)\}.
\]
It is zero at \(e=1\). At \(e\ge2\), both \((e-1)|R_e|\) and \(|\lambda_e-R_e|\) are at most \(2e^2\), even at a vanishing signed local factor or an inert prime. Hence the error coefficient is bounded by \(4e^2 F(n/p^e)\). Remove the exact power \(p^e\), enlarge the remaining sum to all rough \(m\le X\), and use \(\sum_{e\ge2}4e^2 p^{-e}\le88/p^2\) by evaluating at \(p=2\) after multiplication by \(p^2\). For integer \(y\ge1\), \(\prod_{y<p\le2y}p\le{2y\choose y}\le4^y\). Summing the dyadic bounds starting at \(z\) gives \(\sum_{p>z}(\log p)/p^2\le2\log4/z\), proving (5).

This bound survives any bounded product weight of modulus at most one. The comparison is to the **absolute** truncated sum for the same row. It does not supply cancellation in the main radial term or an estimate for a mask varying across different factorizations of a fixed product. Products involving a small prime have the separate full-mark formula above.

## Evidence

The research engine's first discovery bridge for PrimeOrb.QuaternionArea.integral (lib-area-cdecf52823, ID 3464558) links PrimeOrb.QuaternionArea.mixed to FieldTarget.Spire.Second.readings in PaintPath (erh437). The supplier reads a path at a given length and the caller identifies its mixed coordinate with the chord sum and twice rational area. Neither supplies the arithmetic log increments. The real exchange above is proved directly. Night prior, history and equivalent searches located related material, including the normalized unfolding of integral. No novelty or full dependency audit is claimed.

[Exact test output](Quaternion.json) uses direct form enumeration through 9,000, independent divisor inversion and marked logarithms as formal prime coordinates at cutoffs \(0,2,23,37\). It checks 123,048 unlogged layers, 322,464 log coordinates, 68,188 rough error coordinates, 12,086 layer pairs (4,293 detected) and 27,600 local cases. The detector's passage from the formal polynomial to the real value uses the factored argument in (4).

