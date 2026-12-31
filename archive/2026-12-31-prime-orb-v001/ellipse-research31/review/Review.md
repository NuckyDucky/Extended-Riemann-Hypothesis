# Independent review and evidence

31 December 2026. Scope is written mathematics, exact finite tests and read-only catalogue evidence. No new Lean jobs or matrix writes. No claim of historical novelty.

## Three new estimates

* [Dual](Dual.md) couples the two dual lattices including even powers and 23-adic frequencies. It proves the second-moment identity and the uniform unsmoothed bound $\min(X,\sqrt{cX}\log(2c)\sqrt{\sigma_{-1}(c)})/\log(2X)^{1/3}$ up to an absolute constant for the periodic squarefree ideal sum.
* [Balanced](Balanced.md) uses a variable order, a maximum-coordinate subdivision and a uniform tilted inverse estimate. For $L=\log X$ this improves the squarefree bound to $O_\epsilon(c^{1/2+\epsilon}\sqrt X\exp(-\kappa_\epsilon L^{1/6}))$ and gives $O(\sqrt{c\sigma_{-1}(c)}X\exp(-\kappa L^{1/6}))$ for the signed inverse and its prime-power row. All exponents $\kappa$ here are positive constants. The first bound of Dual remains useful for very large moduli.
* [Population](Population.md) retains arbitrary joint labels for the number of large rational primes occurring once, the complete small-prime valuations and a periodic phase. It gives $O(\sqrt{c\sigma_{-1}(c)}Z\exp(-\kappa_\delta(\log Z)^{1/7}))$ for the original signed long kernel on $Z^{1-\delta}\le d\le Z$, including either the two-single-prime population or all higher even populations. The mass row and the required power margin remain separate.

These are written arguments. They use the stated multiplicative table. No proof here uses a later Prime Orb receiver, a no-pole conclusion, a tensor price, or a zero location input. This is a statement about these written derivations only.

## Sharp constant and a smaller finite close

I checked the positive and negative progressions in [the original review](../../digest31-review/Review.md). The maps $(x,y)\mapsto(2x,2y)$ and $(x,y)\mapsto(x-3y,x+y)$ have images the even-even lattice and the congruence $r=s\bmod4$. Both give the same value of the scaled norm on their intersection, including the origin. The two progressions left after deletion are disjoint, and central inversion takes row $s$ onto row $-s$. Integer endpoints matter for the residual discrepancy, in particular a singleton can have length zero. The odd and even modulus proof of the vanishing row sum is sound. For even moduli the two nonnegative restored families together use $2k$ and $2k+1$, traversing a doubled period. Neither family by itself needs to be uniform.

For the closed interval of length $L$ centered at $\alpha$ with $m$ integer points,
\[
 m-L=1-\{\alpha+L/2\}-\{-\alpha+L/2\}.
\]
The fractional parts have difference congruent to $2\alpha$ modulo 1, so their sum and two minus their sum are both at least $\operatorname{dist}(2\alpha,\mathbb Z)$. Hence $|m-L|\le1-\operatorname{dist}(2\alpha,\mathbb Z)$. Here the center is $-3s/8-\mathbf1_{2\mid s}/2$, giving the sharper rounding caps $1,3/4,1/2,3/4$ for $s\bmod4$. Their sum for $1\le s\le N$ is at most $3N/4$ by stripping blocks of four.

For $c=1$, the nonterminal differences $L_j-L_{j+1}$ are nondecreasing. This can be seen without differentiating the root by writing each as $23(2j+1)/(16(L_j+L_{j+1}))$ with positive denominator. Their alternating sum has the sign of the last summand and magnitude bounded by the last difference, by induction after reversing signs at each step. The terminal difference $L_N$ has opposite sign. Each magnitude is at most $\sqrt{23(2N+1)}/4$ by subtracting squares, even for $L_N=0$. Therefore the original signed sum in modulus is at most
\[
 \tfrac12+\tfrac34N+\sqrt{23(2N+1)}/8
 \le\sqrt{23}N/4\le\sqrt X\qquad(N\ge6).
\]
Divide the middle inequality by $N$ to see the left side decreases. At 6 it says $40+\sqrt{299}\le12\sqrt{23}$, which follows by squaring both positive sides. The first squaring gives $1600+299+80\sqrt{299}\le3312$, or $80\sqrt{299}\le1413$, true since $6400\cdot299<1413^2$. Thus $X\ge52$ suffices in place of 828.

For $c\ge2$ the original bound for the row discrepancy is correct. In detail the $t$ heavy and $c-t$ ordinary classes give $(2t(c-t)+(c-2t)(L-m))/c$ for $1\le t<c$, and $|m-L|$ for $t=0$. This includes $L=0,m=1$. The following optional reductions shrink the finite checks further.

* For even $c$ the centered partial interval of row means has odd length modulo $2c$, so its bound is $c-1$. At $c=2$ the overall normalized ratio is at most $1/4+(4/\sqrt{23}+1/2)/2<1$ for every $X\ge1$.
* At $c=3$, the six successive row means are $A,-B,B,-A,B,-B$ as linear functionals, where $A=(1,2,0)/3$, $B=(2,0,1)/3$ on the three weight values. This follows by evaluating the two progressions at $k=0,1,2$. Centered partial sums have norm at most $7/3$ since they are, up to sign, $A$ or $A-2B$. The normalized ratio is at most $7/18+(5/9)(4/\sqrt{23}+1/4)<1$ for $X\ge4$.
* For $c\ge4$ the rounding coefficient divided by $c$ is at most $13/25$ by using $1/2$ for even $c$ and $1/2+1/(2c^2)$ otherwise. Thus $1/2+(13/25)(4/\sqrt{23}+1/8)<1$ for $X\ge16$. The small ranges for $c=3$ and $c\ge4$ follow immediately from $|a(n)|\le1$ through 15 and $X\le c^2$.

These arguments use symmetric row intervals in the mean-layer sum. The ratio 1 is attained at $X=c=1$, so the constant in the original formulation is sharp.

## Arithmetic and long checks

The local cube comparisons in the original review hold with the stronger exact residual in the [cube agent's argument](../cube). The principal factor ratio is $(1-T^2)^{-6}$, the turn ratio $(1-T^3)^{-4}$, the inert ratio $(1-T^4)^{-3}$ and the factor at 23 is $(1-T^2)^{-3}$. This agrees with an independent derivation by polynomial multiplication. Turning at 2 forces $3v\ge2k$ for $u^{*k}\le m^{*v}*a^{*(k-v)}$. More generally for nonnegative integers $r,s,t$,
\[
 u^{*s}\le m^{*r}*a^{*t}\quad\Longleftrightarrow\quad r+t\ge s,\quad 2r-t\ge s.
\]
Necessity uses a principal prime such as $59=Q_0(5,2)$ and the turn prime 2. Sufficiency follows locally. Principal, inert and 23 use $r+t\ge s$ in the geometric factors. The turn series is $(1-T)^{-(2r-t)}(1-T^3)^{-t}$, dominating $(1+T+T^2)^s$. Integer optimization forces $r\ge\lceil2s/3\rceil$ and at equality in the continuous relaxation one has $t=s/3$. This explains the integer 3 within this family.

The small-prime deletion identity uses the actual convolution unit and includes the coefficient at 1. The coprime-power gcd factors are multiplicative by taking valuations. The $p=23$ square term vanishes. The harmonic argument in the handoff sums the signed variable **before** dropping the product constraint. Exchanging those steps would be unsafe. The Abel bound through 23 is valid as $S(23)=0$. The two mass applications require $m\ge0$, which is available directly from the form counts. No contradiction was found in the explicit cube-root bound.

The mass-kernel correction in [Long](../../ellipse30/Long.md) has the right sign. The constant Laurent coefficient of $-F'_0-F_0(1/w-C_0/R+\beta w)$ is $-2C_1+C_0^2/R-R\beta$. The unit computation for $V(1/Z)$ uses $Z>e^c$. The flipped table uses $P(T)P(-T)$ at large primes, so the inert factor has square coefficient $-2$ with a fourth-order correction. It differs from the ideal-parity polynomial. The shifted exponent bound uses the upper shell endpoint $2J+102$ for $Z^{\sigma-1/2}$ and the lower endpoint $2J+98$ after normalizing by $Z$. This remains a one-sided constraint on the coupled difference.

The finite-difference construction [Principal](../long/Principal.md) has an important cost. Its principal coefficient for $h=r$ is $3^r r!$ and the retained group has at least $r$ principals, so even a uniform all-$k_z$ estimate does not apply as is. The number of principal primes is a separate label from $k_z$. In particular the extension of [Population](Population.md) to arbitrary marks distinguishing principal and turn primes would require controlling the prime sum of that mark. Marking them by independent phases $u,v$ replaces $\Lambda_1(p)/\log p$ at split primes by $2u,-v$. The decomposition into signed and mass readings then has mass coefficient $(u-v)/3$, seen by solving $2\alpha+2\beta=2u$ and $-\alpha+2\beta=-v$. This identifies the obstruction to extending the cancellation proof by the same argument.

## Reproduction and catalogue evidence

[Check.py](Check.py) uses integer discriminants and picks one vector per antipodal pair by $x>0$ or $x=0,y>0$. Its [saved output](Check.json) verifies all four maxima from the handoff, the local cube comparison at 20,000 positive indices, the second moment convolution, the inverse and square inflation, and the marked modular geometry for both forms at 2,914,390 vectors. The closed-interval grid comprises 10,537 intervals with moduli 1 through 9. It tests the finite balanced identities at orders 2 to 8 for a completely additive integer weight in place of $\log$. These are exact finite checks. The asymptotic estimates are proved on paper above, not inferred from these checks.

The shared preflight and workspace instructions were inspected in the inherited environment. My read-only checks of [the inverse](../../ellipse-inverse30/EllipseInverse30.lean) reproduce the exact source hash, 16 standard axiom reports, five original import roots, object identity and three historical input audit checks in [Inverse.json](Inverse.json). [Workflow2.json](Workflow2.json) still says pending with commit headroom 6.321 GiB below the publisher's stated 9.38 GiB requirement at the time of inspection. [Board2.json](Board2.json) records review and zero points. The old complete proofs and the matching receipt do not audit the new graph.

The engine guide, project stats, discovery, type searches, history, equivalents and Night prior were used. Discovery on the loaded `FieldTarget.CylinderThesis.Ellipse.Product.inverse` in erh437 returned three local bridges. The first supplier [other_balance](../../../L37/revision-work/verification/liu-cylinder/research/hankel/EllipseForms.lean#L106) requires an integer prime $p$ not dividing 2 or 23 and a $Q_1$ representation. Its Balance supplies the premise of [from_other](../../../L37/revision-work/verification/liu-cylinder/research/hankel/EllipsePrimeLaw.lean#L40), giving Rule p (false,1). The caller [exists_rule](../../../L37/revision-work/verification/liu-cylinder/research/hankel/EllipsePrimeLaw.lean#L96) obtains the representation from isotropy on this branch, and separately handles $2$, inert and principal. It concludes existence of a rule, without a summatory bound. The first audit was truncated at 4,999 nodes. A larger [full audit](BridgeAudit.json) reached 8,172 with zero missing and both required direct paths. That audit requested no forbidden names. The signed log search on [combine](../../../L37/revision-work/verification/liu-cylinder/research/hankel/EllipseLogPaint.lean#L54) found the local composite_zero user but no additional discovery bridge. The Night index also points to the earlier Gaussian Mangoldt convolution in a different field.

A useful cross-project type search on gaussSum and gaussTerm surfaced [Tau Ceti's lattice Gauss sums](../../../RESULTS/liu-native-batch-20261209-175157/checkouts/tau-ceti/TauCeti/Algebra/Module/ZLattice/GaussSum.lean#L343), a source preview. The vanishing theorem uses an even integral lattice, modulus divisible by the lattice level and a dual element outside the original lattice. The completing-square theorem at line 405 requires a lattice element and a modular inverse. These are exactly the roles of the rational preimage $H^{-1}\lambda$ outside or inside the integral lattice at $23\mid v$ here. At coprime modulus one can first choose a representative in the image modulo $v$. The separate Jacobi formula at line 661 requires odd modulus coprime to the discriminant, so it does not cover all of our cases. Dual proves the needed formulas by finite orthogonality without importing that project. The historical source is a comparison, not a checked application in the present release.


