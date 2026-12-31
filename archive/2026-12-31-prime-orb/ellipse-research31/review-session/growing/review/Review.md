# A cylinder growing from height zero

**Written result.** Keep every Mellin reading from 0 through \(N\) and let the number of equations increase. A fit with a scale learned from that whole prefix recovers each fixed number of upper roots. The proof allows uniformly bounded absolute errors at every height. Fixed independent relative disks allow a concrete failure, even though this fit improves the finite second-root guarantee in the tested data.

## What grows in the earlier theory

[OrbitDenseRates](../../../../../L37/revision-work/verification/cylinder-channels/comparison/source/OrbitDenseRates.lean#L171) takes \(m=b^J,\ X=m^2b^{100}\). It estimates sampling parameters on the prime range \([X/b^2,Xb^2]\), with \(m^2b^{60}\) cells and trim \(1/(m^{32}b^{66})\). In the centered coordinate \(y=\log(p/X)\) the cylinder spans \([-2\log b,2\log b]\), growing in both directions. In the original \(\log p\) coordinate, both endpoints move to the right. The theorem establishes parameter inequalities. It does not estimate noise in a Mellin sequence. The earlier arithmetic hypotheses about prime spacing and contacts do not carry over to these roots.

The first engine bridge to [OrbDenseSharp30](../../../../orb-lean30/Round/OrbDenseSharp30.lean#L170) produces a refined set of bounds for \(J\ge128\), \(q>1\), \(\xi>0\), with \(m^3\) cells, one contact and \(2\varepsilon\le b^{-J-49+\xi}\). Its use of the angle field merely extracts positivity of a real parameter. There is no supplied singular value or relative accuracy estimate for the cosine problem. The principle worth retaining is growth of both the domain and the amount of information resolved on it.

Here the natural angular coordinate is \(-2y\bmod 2\pi\) in the [real-axis integral](../../quadrature/Report.md). At integer height \(k\) its oscillatory factor is \(e^{-2iky}\). Use a fixed angular circle and nested heights \(0\le k\le N\), with no discarded prefix. The unit step fixes a physical frequency convention. Multiplying the drawing radius alone changes no characters or measurements. The following construction grows the data and refines the underlying integral instead.

## A scale from the entire cylinder

Let \(r\ge1\) be fixed. Write
\[
 z_j=\exp(-2i\operatorname{Log} u_j),\quad
 w_j=|z_j|=e^{2\arg u_j},\quad a_j=u_j^{-1/2}.
\]
Then \(w_0>w_1>\dots>1\). By [MellinRootPeeling.recover_each_root](../../../../../L37/revision-work/stable-ports/lean/SuperZeta/MellinRootPeeling.lean#L393) at the **next** index \(r\), the true measurements satisfy
\[
 F(k)=\operatorname{entireCorrection}(1,1/4+ik)
     =\sum_{j<r} a_j z_j^k+O_r(w_r^k).
\]
This is the bound on the remainder after removing \(r\) modes. It follows by multiplying the bounded normalized residual at index \(r\) by \(|a_r|w_r^k\) and enlarging the constant over all small \(k\).

Use observations \(f_k=F(k)+\eta_k\) with \(|\eta_k|\le C v^k\), \(1\le v<w=w_{r-1}\), uniformly over all prefixes. Write \(u=\max(v,w_r)\) and \(\lambda=\log(w/u)>0\). The case of bounded absolute error takes \(v=1\). These constants are needed only for the proof. For \(N\ge 2r-1\) form
\[
 X_N=(f_{k+i})_{0\le k\le N-r,\ 0\le i<r},\qquad
 q_N=\max(1,\sigma_{\min}(X_N))^{1/N}.
\]
For any fixed \(p>0\) take
\[
 d_k=q_N^{-k}\exp\!\left[-\left(\frac{N}{k+1}\right)^p\right].
\]
Fit a monic polynomial \(P_N(z)=z^r+\sum_{i<r}c_i z^i\) by minimizing
\[
 \sum_{k=0}^{N-r}d_k^2\left| f_{k+r}+\sum_{i<r}c_i f_{k+i}\right|^2.
\]
The degree is fixed and the number of equations grows. Every row has positive weight. The weakest mode has order-one weighted size on every fixed interval \(aN\le k\le bN\) with \(0<a<b<1\), with constants depending on that interval. It therefore contributes order \(N\) squared energy there. The construction is designed to spread that mode across growing stretches of the cylinder. Faster modes can still be large near the top.

### Proof

Let \(V_{ij}=z_j^i\), \(0\le i,j<r\). It is invertible since its nodes are distinct. For the leading design, a block of \(r\) rows starting at \(k\) is
\[
 V\,\operatorname{diag}(a_j z_j^k)\,V^{\mathsf T}.
\]
Its least singular value is at least \(c_r w^k\). Use the final such block at \(k=N-2r+1\) as a lower bound on the full unweighted design. For an upper bound apply that design to the unit coefficient vector of a degree-\((r-1)\) polynomial annihilating all nodes except \(z_{r-1}\). Its remaining geometric sequence has norm \(O_r(w^N)\). The perturbation in the whole matrix has norm \(O_{r,C}(u^N)\) by geometric summation since \(u>1\). Thus
\[
 \sigma_{\min}(X_N)\asymp w^N,\qquad q_N=w\exp(O(1/N)).
\]
In particular \((w/q_N)^k\) stays between fixed positive constants for every \(0\le k\le N\). This justifies the stated energy distribution.

In the weighted leading design every disjoint block of \(r\) rows in \([N/2,N-r]\) has least singular value bounded below uniformly. Multiply the preceding block bound by its smallest row weight. Summing squared norms on these blocks gives a lower bound \(c\sqrt N\) for the least singular value. This is only a lower bound on the full system, which uses every row.

The weighted data perturbation from noise and omitted modes in each row is at most a fixed multiple of
\[
 e^{-\lambda k-(N/(k+1))^p}\le e^\lambda e^{-c_p N^{p/(p+1)}},
 \qquad c_p=(p+1)(\lambda/p)^{p/(p+1)}.
\]
The inequality follows by minimizing \(\lambda x+(N/x)^p\) over positive \(x\). Hence the whole weighted perturbation in operator norm is \(O(\sqrt N e^{-c_p N^{p/(p+1)}})\). The weighted observed design retains its lower bound up to a constant. The true monic polynomial \(P(z)=\prod_{j<r}(z-z_j)\) has residual norm of the same small order, and the minimizer does at least as well. Subtract the two fits and use that singular-value lower bound to obtain
\[
 \boxed{\|P_N-P\|_{\text{coeff}}=O_{r,p,C,v}(e^{-c_p N^{p/(p+1)}}).}
\]
For \(p=1\) this gives \(O(e^{-2\sqrt{\lambda N}})\). For \(p=2\) it gives an exponential of minus a constant times \(N^{2/3}\). The constants need not be uniform as \(r\) or \(p\) grows.

Simple polynomial roots move locally at most a constant times the coefficient error. For example take small disjoint disks about the exact roots, factor out one linear term in each and use Rouché on circles of radius a sufficiently large constant times that error. Order the resulting roots by decreasing modulus. The [UnitGrid31 decoder](../../../../hex-final31/grid/UnitGrid31.lean) is
\[
 \exp\!\left(\frac{\operatorname{Log}(z\exp(2i\log(\pi(j+1))))-2i\log(\pi(j+1))}{-2i}\right).
\]
Its fixed branch margin makes it locally Lipschitz there. The same rate holds for the recovered upper roots. The fit needs neither previously recovered roots nor their amplitudes. The proof concerns exact processing of the perturbed data. In numerical work the conditioning of the faster columns requires adequate internal precision.

## Nested quadrature and the actual error model

For dyadic \(N\), in the notation of [the quadrature proof](../../quadrature/Report.md) set \(m=4N\), \(a=4N\), \(b=\lceil\log(4N)\rceil\). Include every node \(j/m\in[-a,b]\) and every height from zero to \(N\). Both the domain and these grids are nested. The old nodes remain available, with integration weights revised at the new resolution. The number of integration nodes is \(O(N^2)\). The three pre-factor error bounds uniformly at these heights are
\[
 \tfrac23 e^{-6N},\qquad (8N+1)e^{-8N},\qquad
 \frac{16e^{N/2}}{e^{2\pi N}-1}.
\]
The right-tail estimate uses monotonicity in \(e^b\ge4N\). The prefactor is \(O((N+1)e^{\pi N})\), so exact quadrature truncation and discretization together cost \(O((N+1)e^{-(\pi-1/2)N})\) in **absolute** value. Rounding remains separate. Interval arithmetic can refine its precision until every computed finite sum has a bounded absolute output radius. All operations at real nodes involve regular functions, so for any finite grid this can be achieved. These choices prove feasibility. The following samples instead reuse a previously calculated grid and its enclosures.

## The same relative uncertainty test

I evaluated the \(r=2\) estimator with [the saved real-axis balls](../../recheck/Direct.json), using consecutive heights beginning at zero. No reference root enters the fitting code. [Prefix.py](Prefix.py) compares its results with independent bisection intervals only after completing every reconstruction. [240 digits](Prefix.json) and [340 digits](Prefix340.json) give these outward upper bounds for the second root at \(p=2\).

| Top height | Number of readings | Original integration enclosures | Also allowing relative error \(10^{-40}\) at each reading |
|---:|---:|---:|---:|
| 80 | 81 | \(1.367\cdot10^{-7}\) | \(1.367\cdot10^{-7}\) |
| 100 | 101 | \(2.322\cdot10^{-9}\) | \(2.322\cdot10^{-9}\) |
| 120 | 121 | \(4.148\cdot10^{-11}\) | \(4.148\cdot10^{-11}\) |
| 135 | 136 | \(2.064\cdot10^{-12}\) | \(2.148\cdot10^{-12}\) |
| 140 | 141 | \(7.574\cdot10^{-13}\) | \(1.484\cdot10^{-12}\) |
| 145 | 146 | \(2.815\cdot10^{-13}\) | \(7.044\cdot10^{-12}\) |
| 153 | 154 | \(5.736\cdot10^{-14}\) | \(2.127\cdot10^{-10}\) |

At 140 the stressed upper bound is over five times smaller than the [previously established worst-case minimum](../../recheck/Precision.md) for the consecutive four-reading quotient. The data budget is larger. These are upper enclosures, so larger values later do not by themselves demonstrate a larger true worst case. No optimality is claimed. The power \(p=2\) was among the tested choices \(1,2,3,5,8\).

To reproduce the interval algebra, let \(x,y,z\) denote the three full columns of consecutive readings. Write \(A=\|x\|^2\) and \(v=y-dx\) for any convenient complex center \(d\). Then \(\det(X^*X)=A\|v-x\langle x,v\rangle/A\|^2\), with inner product conjugate-linear in its first argument. Compute the larger eigenvalue from trace and determinant and divide the determinant by it to enclose the smaller. This accounts for the inferred scale changing under perturbation.

After multiplying each row by its weight, fit \(t=z-S_0 y+Q_0 x\) against the orthogonal columns \(x,h=v-a x\) with \(a=\langle x,v\rangle/\|x\|^2\). Put \(C=\langle h,t\rangle/\|h\|^2\), \(D=\langle x,t\rangle/\|x\|^2\). The fitted polynomial is \(z^2-(S_0+C)z+Q_0+C(d+a)-D\), with \(z\) here the polynomial variable. Arbitrary reference coefficients \(S_0,Q_0\) cancel algebraically. Choosing them near the clean fit keeps the interval enclosure tight and imposes no extra measurement condition. The script encloses complex disks by squares and checks sign, denominator, ordering and log-branch conditions. It uses the saved integration proof, not a new integration run.

## Why the error hypothesis matters

Take any \(0<\epsilon<1\), a real \(\omega\notin2\pi\mathbb Z\), and the single coherent perturbation
\[
 \eta_k=\epsilon e^{i\omega k}F(k)\quad(k\ge0).
\]
It belongs to all the independent relative disks. The measured data have two distinct leading nodes \(z_0,e^{i\omega}z_0\) of the same modulus \(w_0\), with amplitudes \(a_0,\epsilon a_0\) and remainder \(O(w_1^k)\). The proof for the monic quadratic requires distinct nodes and a strict gap to the remaining terms. It permits tied moduli of the two leading nodes through the coefficient and unordered-root conclusions. Therefore the recovered pair converges to these two leading nodes. Neither has the modulus \(w_1\) of the actual second node. This is a counterexample for the specified growing fit under fixed relative perturbations. It makes no impossibility claim about methods imposing additional structure on the spectrum or errors.

## Evidence

The engine lists the dense sampling theorem at erh437, revision d5ae7949103f0147ef65308906aa8228525d6e9a524d36320c08011b0071d2fb, declaration 2574522. The current live437 profile lacked this module. History, equivalents, the Night index and the first bridge were checked. The full bridge audit of OrbDenseSharp30 at lib-round-3aeaaf6d44, revision 6640cfab1123a1f0fbf0b5cb80ede4fd8201b5e099ff31f72a0b549e0f38fdcf, reached 16,747 names with zero missing, standard axioms and a back-edge flag. This is a loaded graph check only. The growing-domain argument and numerical implementation here are independent written work, with no new Lean builds.
