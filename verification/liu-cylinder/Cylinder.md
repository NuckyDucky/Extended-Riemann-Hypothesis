# What the cylinder can already read

The two research notes suggest keeping one reference diagonal and testing the opposite residue. Here is what that gives when the coefficients come from the project's own Lean definitions. Throughout this note $L$ is the degree-24 field, $B$ is its degree-eight commutator field, and $w=2s$ is the analytic variable. The complex coordinate $s$ in the finite grid and the quadratic subfield of the sextic play different roles.

## 1 · The missing term has a name

Take any finite set of primes above 23 and any real weights $a_p$. Write $A=\sum a_p$, $S_E=\sum_{p\text{ split in }E}a_p$. The signed relative reading is

$$
R=\sum_p a_p Y(p)=8S_B-24S_L.
$$

The three possible values of $Y$ are $8$ for splitting below only, $-16$ for splitting above and $0$ otherwise. The important equation for the Liu weight is

$$
\boxed{(A-1)-\theta(S_L-1/24)
=(A-1)-\frac{\theta}{3}(S_B-1/8)+\frac{\theta}{24}R.}
$$

This equality holds **in the same window**. It identifies exactly what one must keep alongside the relative score. [LiuReturn.signed_sum and restore](LiuReturn.lean) use the project's [turn splitting theorem](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/source/RelativeTurnMass.lean#L28-L56), with no hypothesis about the sign of a zero. The theorem `dyadic` checks that multiplying the very same mark by $\log p$ gives the coefficient integrated in [LiuFrequency](LiuFrequency.lean). The old shell and the new Gaussian still have different weights.

For example, compare one unit of mass in each of the three positions of the identity fibre with one unit in each position of another fibre. Both have $A=3$ and $R=0$. Only the first has $S_L=1$. The two discrepancies differ by $-\theta$. This is an example on label vectors, without any assertion that such prime windows occur.

## 2 · The old quaternion decoder reads the missing term

The [original packet](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/source/ClassReadout.lean#L29-L91) has four coordinates. Its real coordinate sums all weights. Its residue-one projection is $q\mapsto(q_0+q_i+q_j-q_k)/4$. For each prime write $c_p$ for the project's signed coefficient, with values $-2,0,1$, and let $\epsilon_p$ be $-1$ at zero and $1$ otherwise. Use the three packets of $a_p$, $a_p\epsilon_p$ and $a_pc_p$. Call their residue-one projections $T,D,C$. Then

$$
A=\Re(\text{first packet}), \qquad S_L=(T+D-2C)/6.
$$

The three coefficients in the numerator are $6,0,0$ on the identity, swap and turn. This is exactly the multiplicity-corrected dual row of the [12 by 12 matrix](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/source/CylinderTwelve.lean). Its normalized row lengths squared are $1,1/3,1/2$. The [word reader](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/rooted/CylinderWire.lean) compensates by multiplying by $1,3,2$ respectively. The 12 rows represent classes. The translation matrix below acts on all 24 group elements.

[LiuMarks.label, split, quaternion_matrix and quaternion_eq](LiuMarks.lean) prove these facts for the actual upper field. [LiuReturn.transported](LiuReturn.lean) permits a different basepoint and imaginary axis at each prime. Apply $q\mapsto((b+qJ)-b)(-J)$ with the recorded $b,J$ and $J^2=-1$ **before summing**. Forgetting the axes can identify $(q,J)$ with $(-q,-J)$. The [earlier quaternion proof](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/validation/prime-cylinder/CylinderQuaternionCorners.lean#L60-L83) already gave this local inverse.

The two-order calculation in the first note is consistent with it. For $q=w+xi+yj+zk$, $(iqj-jqi)/2=z+wk$. Projecting on the transported $k$-axis returns $w$. Also $\|q+a\|^2-\|q-a\|^2=4aw$ for real $a$. These last two elementary checks are written here separately from the Lean packet theorem.

## 3 · Eight triangles, then the opposite residue

For $G=S_3\times(\mathbb Z/12)^\times$ the existing [powerMark and relative_trace](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-painting-research/CylinderWeilTrace.lean#L13-L31) give the entries of $K_1(g,h)=Y(g^{-1}h)$. Two labels lie in the same fibre when they have the same permutation sign and the same unit residue. Let $H$ average the three entries in each such fibre. Lean checks

$$
K_1=-24(I-H),\quad H^2=H,\quad \operatorname{rank}H=8,\quad
\operatorname{rank}K_1=16,\quad K_1^2=-24K_1.
$$

On $(a,b,c)$ this projection subtracts the mean. Its squared length is $((a-b)^2+(b-c)^2+(c-a)^2)/3$. The two triangles for each residue give eight in total. [LiuTriangles.signed_diagonal](LiuTriangles.lean) checks the ranks $8$ and $24$ of $I+K_1/24$ and $I-K_1/24$.

The second note uses the involution $r\mapsto-r$. In the common $-8$ normalization, flip one residue index to obtain $K_{11}$. The audit in [LiuOpposite](LiuOpposite.lean) gives

$$
 K_{11}^TK_{11}=K_1^TK_1,\qquad K_{11}^2=K_1^2,\qquad
 K_1K_{11}=K_{11}K_1=-24K_{11}.
$$

| On which subspace | Dimension | $K_1$ | $K_{11}$ |
|---|---:|---:|---:|
| Fibre means | 8 | 0 | 0 |
| Centred part even under the residue flip | 8 | $-24$ | $-24$ |
| Centred part odd under the residue flip | 8 | $-24$ | $+24$ |

Indeed $P_\pm=-(K_1\pm K_{11})/48$ are symmetric rank-eight projections with zero mutual products and $P_++P_-=I-H$. The cross product keeps the second sign. **Even both relative kernels together still lose every fibre mean.** The first section explains how the actual decoder restores the one we need. Liu's [§31 example](Applications-II.md) gives a separate test of the same information-loss issue, with the two conjugate three-dimensional representations of $A_5$.

The comparable translation matrix of the **unnormalized Liu weight** $1-\theta\mathbf1_{g=e}$ on a nonempty finite group of size $n$ is $J-\theta I$, where $J$ is all ones. [LiuDiagonal](LiuDiagonal.lean) checks

$$
(J-\theta I)(J-(n-\theta)I)=\theta(n-\theta)I.
$$

Every translated output difference is $-\theta$ times the corresponding input difference. This matrix has full rank, including the eight directions killed above. Full rank needs $\theta\ne0,n$. Irrationality does another job, separating integer orders in the zeta residue. The prime test uses the identity row. Invertibility of the whole family does not imply a bound on that row.

## 4 · Keep the signs and the prime powers straight

For $\rho$ the standard representation and $\eta$ the four unit characters, the relative regular character is $2\sum_\eta \rho\otimes\eta$. On unramified factors this gives the four squared factors in $\zeta_L/\zeta_B$. The sign of $Y$ is the sign of the logarithmic derivative of that quotient. The four characters are linear combinations of the four residue channels. Orthogonality relates their squared energies by a factor of four. A single residue channel can vanish by cancellation.

The existing [square calculation](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-painting-research/CylinderWeilTrace.lean#L51-L66) sums to $-48$ on the six permutations. [LiuTriangles.square_bias](LiuTriangles.lean) sums to $-192$ on all 24 elements, so the average is $-8$. The prime-only correction in the normalization of the first note is $-(-8)/2=4$, or $8(1-1/\sqrt2)$ after applying the dyadic multiplier at $1/2$. The finite sum in Lean checks the sign and coefficient. It does not itself continue a prime series.

The second note combines the twists as $D=L_1L_4/(L_2L_3)$. Its coefficient in $-D'/D$ at the good powers is $d_k=4\mathbf1_{r^k=11}\chi_{\rm std}(g^k)$. The common matrix normalization is $-2d_k$. In particular the equal-Gram comparison needs that factor. All even powers drop out. The cube subtraction, conductor arithmetic and scope of the bad-prime formulas are in [LiuBalanced](LiuBalanced.lean) and the [analytic review](GaussianReview.md). The signed comparison can miss common zeros of numerator and denominator.

## 5 · The frequency reading on the historical prime cells

Let $g(u)$ be the degree-24 relative log-window at exponent $1/2$. The actual [Lean convention](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/validation/dottie-score/dedekind-mixed-theta/DyadicLogMellin.lean#L15-L26) is $e^u/2\le p<e^u$, equivalent to $\log p<u\le\log(2p)$. The first pasted note takes the opposite endpoint convention. The integrals agree, while point samples at a jump can differ. Lean checks the coefficient of every historical cell, including the small-prime convention, and the integral equality for $0\le U\le V$.

Write $M_0=\int_Ig$, $M_f=\int_I g f$, $I=[U,V]$, $A_+=\int_I\max(g,0)$. For measurable unit phases the elementary bound and its exact slack are

$$
 M_0+|M_f|\le 2A_+,\qquad
 2A_+-(M_0+|M_f|)=\int_I |g|-|M_f|.
$$

Take $f=e^{-i\gamma u}$. The left side of the inequality is the largest eigenvalue of the Hermitian two-by-two matrix with diagonal $M_0$ and off-diagonal $M_f$. A fully covered prime contributes its coefficient times $p^{-w}(1-2^{-w})/w$ for $w=1/2+i\gamma$. Since $|2^{-w}|=1/\sqrt2$, the multiplier never vanishes. Truncated endpoint intervals and cancellation across primes still matter.

**What would recover the whole area?** Use $f=1$ wherever $g\ge0$ and $-1$ elsewhere. Then $gf=|g|$ and equality follows. The phase can be chosen once per cell because the only varying factor inside a cell is positive. [LiuFrequency.frequency, sharp and criterion](LiuFrequency.lean) check the bound, attainment and equivalence of the all-unit-probe cap to the old cofinal exponent being zero. Lean's integral defaults to zero for a nonintegrable integrand, so the formal bound even permits arbitrary unit probes. The maximizing probe is measurable.

A single frequency cannot give the converse for general signals. On $[0,2\pi]$ let $g(u)=\cos(2u)$ and $\gamma=1$. Both entries vanish but $A_+=2$. For $m$ frequencies the quadratic form is $\int_I g\,|a^*v|^2\le m\|a\|_2^2 A_+$. This is a lower certificate for area. Turning an adaptive sign into a short list of predetermined frequencies with a controlled loss would require an additional estimate. The prime overlap Gram matrix instead integrates products of individual prime contributions and measures a second moment.

## 6 · Auxiliary phases and scale costs

The second- and fourth-moment bounds in the notes average a fixed finite list over an auxiliary phase. Powers of a prime share the same rotation. There is no such averaging in the single unrotated prime window of [LiuDifference](LiuDifference.lean). Likewise, a fourth-moment estimate in the original window could give a lower bound for its positive area through Hölder and its signed mean. That would still have the lower-bound direction.

For a freely chosen block of nonnegative weights $x_j$ with cost $\sum P_j x_j^2$, Cauchy–Schwarz requires large $\sum 1/P_j$ to get large linear mass at small cost. If $D=\sum 1/P_j$ is large and $P_j>0$, choosing $x_j=D^{-3/4}/P_j$ gives mass $D^{1/4}$ and cost $D^{-1/2}$. This calculation allows freely chosen real weights. It does not supply simultaneous arithmetic realizations or the line hypotheses in Liu's [§40](Supplements.md).
