# The two original prime tests

[The exact signed prime bound equivalent to both survivor tests](GreenGridTranslation.md) · [Independent Lean checks](GreenGridTranslationChecks.md)

[Lean receipts and kernel replay](GreenGridDirectChecks.md) · [Historical calculation](GreenGridPowers.md) · [Exact guards](GreenGridScale.lean#L19)

**Result.** On either original test, a persistent excess has to survive the removal of arbitrarily chosen sparse pairs at every admissible dilation. It then has to appear on many distinct segments of every shifted logarithmic grid. The proof works for each fixed admissible $J$, including $100000$. The upper estimate ruling this out is still required.

## What the review establishes

I checked the [historical proof](GreenGridMatrix.lean#L20), the [rate calculation](GreenGridPowers.lean) and the stored [two-stage replay and receipts](GreenGridCubicChecks.md). The proof of the historical pair calls `Recovery.control_of_matrix Recovery.matrix_obstruction` explicitly. It does not first invoke RH. The recorded replay used 19,745 project declarations for the arithmetic and 16,741 more for the application. I rechecked the hashes and logs for those results. The [first push](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/50993609326) and [second push](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/50996425751) passed their selected checks. Both skipped the Lean job.

For Galois $F/\mathbb Q$ the two tests at $J=100000$ would yield [cubic decay](GreenGridDecay.lean) with exponent $3920/3923$ and [decay through power 3923](GreenGridPowers.lean#L44) with exponent $1/10000$. Indeed $51\cdot3923=200073<200079.99=(1-10^{-4})200100$. This is the strict margin for this argument. A family of successful exponents unbounded in $J$ would give the [full tail budget](GreenGridPowers.lean) and feed the [earlier descent](GreenGridTail.lean). The [direct specialization at 100000](../../local/CheckPair100000.lean) still takes two prime estimates as hypotheses ([Lean output](../../local/CheckPair100000.log)).

## The exact target

For $K=\mathbb Q$ use the identity. For $K=F$ use every nonidentity $g$. For each fixed record $P$ with exponent $J$ and $c>0$, choose a base $q>1$. For arbitrarily large $k$, every admissible scale at $b=q^k$ and every required $g$ must have **some** $t\in H$ with $W(t)<A+e$, where

$$
m=b^J,\quad X=m^2 b^{100},\quad d=[K:\mathbb Q],\quad
A=\log q/d,\quad e=b/m,\quad
W(t)=\sum_{p\in S_t} w_p,
\quad S_t=\{p:tp/X\in\mathrm{core}\},\quad w_p=\mathrm{primeWeight}(g^{-1},p).
$$

Here $p$ ranges over rational primes. The bases and successful powers may differ between the two fields. Equality counts as excess. The [low-effort verification](../../local/CheckGuardExact.lean) expanded both quantifiers in Lean ([log](../../local/CheckGuardExact.log)).

## Which prime pairs can be removed

Write $L=(2J+102)\log b$. For $t\in H$, [the lower support bound](../../../../L37/native18/lib/RelativePaintedBand.lean#L22) and [the upper support bound](../../../../L37/native18/lib/DeterminantScale.lean#L20) give

$$
m^2 b^{98}\le p\le m^2 b^{102},\qquad
0\le w_p\le\frac{\log p}{p}\le\frac{L}{m^2 b^{98}}.
$$

[The harmonic sum estimate](../../../../L37/native18/lib/OrbitZero.lean#L78) gives $W(t)\le L(1+L)$. Pick a subset $R_p\subset S_t$ of at most $3b^{99}$ partners for each $p$. The sets can depend on the scale, direction, dilation and prime. They may be asymmetric and may contain the same partner arbitrarily often. Multiplying the maximum row weight by $W(t)$ proves

$$
\boxed{\ \sum_{p\in S_t}w_p\sum_{r\in R_p}w_r
 \le \frac{3bL}{m^2} L(1+L)
 =\frac{3L^2(1+L)}{b}\, e^2 = o_J(e^2).\ }
$$

[Lean proves the inequality](GreenGridRows.lean#L65) and [its uniform eventual bound for each fixed $J$](GreenGridRows.lean#L82) using [polylogarithmic growth](../../../../L37/native18/lib/OrbitFits.lean#L22). In particular the [radius $b^{99}$](GreenGridDense.lean#L49) is permitted, since there are at most $2b^{99}+1$ integer candidates. The longer weighted Cauchy–Schwarz calculation gives the same estimate. With $D=3b^{99}$, $M=m^2b^{98}$ and $H_1=\sum_{p\in S_t}1/p$, the square of the displayed sum is at most
$(\sum_{p\to r}1/p)(\sum_{p\to r}p w_p^2w_r^2)\le D^2H_1^2 L^4/M^2$. This comparison is on paper.

A separate [explicit estimate](GreenGridClose.lean) works already at $b\ge12(2J+102)$, or $2{,}401{,}224$ at $J=100000$. Radius $b^{92}$ costs at most $e^2/48$. Even after [deleting any $3mb^{97}$ active primes](GreenGridApart.lean#L48), an excess leaves at least $A+3e/4$.

## What failure would force on a common grid

Fix $0<\epsilon<1$ before taking $k$ large. At $t=\exp(u)$ put the response equal to zero when $W(t)\le A$. Otherwise use

$$
C_R(u)=\sum_{p\in S_t}w_p\!\!\sum_{r\in S_t\setminus R_p}\!\! w_r
 -2AW(t)+A^2.
$$

By the [exact partition](GreenGridDense.lean), on the upper side this is $(W(t)-A)^2$ minus the removed weight. A failed guard at a particular scale and direction therefore forces $C_R(u)\ge(1-\epsilon)e^2$ throughout $\log H$ for every allowed choice of partners.

Choose $0\le\delta<c$ and $0\le a<c-\delta$. The starts are $y_j=-\log b+a+j(c-\delta)$ for integers $j\ge0$ with $y_j+\delta\le\log b$. In each log interval $[l,r]$ of $H$, choose the last start no later than $r-\delta$. Since $r-l\ge c$, it lies strictly to the right of $l$. This gives [distinct starts even when intervals touch](GreenGridSites.lean#L62).

At depth zero read both endpoints of $[y_j,y_j+\delta]$, then at each further depth bisect. Combine children with the quaternion identity
$$
\frac{x+y-\sqrt{-\mathop{\mathrm{Re}}\nolimits((\mathbf k(x-y))^2)}}{2}
=\frac{x+y-|x-y|}{2}=\min(x,y).
$$
The [recursion](GreenGridSweep.lean#L17) therefore detects whether **every** sampled value survives. [Theorem `many`](GreenGridDense.lean#L55) forces at least $c\log m$ surviving segments for every phase, every depth and all permissible choices of partners. With $\delta=c/2$ there are at most $\lfloor4\log b/c\rfloor+1$ candidate starts.

**Direct question.** For each original guard, can one find a base and arbitrarily late powers such that each required scale and direction admits a phase, segment length, finite depth and partner choices with **fewer** than $c\log m$ surviving segments? [`RowCheck` and `row_pair`](GreenGridDense.lean#L66) give the precise sufficient condition. The signed centering at $A$ is essential. Sparsity of the removed pairs alone gives no upper bound on the remaining centered sum.

## Independent integration check

For $0\le h\le c$ set $B_h(u)=\sum_{\log(p/X)\in[u-h,u]}w_p$. The pool is truncated at $Xb^2$, which includes every contributing prime for $u\le2\log b$. Failure forces the following inequality by [exchange of the two intervals](GreenQuatGuardExchange.lean) and [integration over admissible starts](GreenQuatGuardFlow.lean#L118).

$$
\log q\int_{-2\log b}^{2\log b}(B_h(u)-h/d)_+\,du
\ \ge\ c(c-h)h\,\log m\,e.
$$

Indeed each start in a dilation interval of length at least $c$ contributes at least $he$ after transposing the sum. There is length at least $c-h$ of starts per interval and there are at least $c\log m$ intervals. Their interiors are disjoint. The outer band has log length $\log q$.

The [finite mesh](GreenQuatGuardTree.lean#L107) and [explicit depth](GreenQuatGuardPair.lean#L23) remove both bands from this sufficient test. A failure forces the recursive price multiplied by $\log q$ to be at least $c^3\log m\,e/16$. The [join identity](GreenQuatGuardTree.lean#L39) makes this price exactly the sum of the positive leaf contributions. Between-child cancellation cannot prove the required strict upper bound by itself. The [alternative grid test](GreenGridSweep.lean#L96) keeps the smaller child instead.

The new replay checks only the stated consequences and conditional implications. It uses the existing definitions of scales, fields and prime weights. It excludes the historical matrix input, the Gaussian side calculation and earlier RH conclusions. The missing upper bound for the genuine prime weights is still open in this independent argument.
