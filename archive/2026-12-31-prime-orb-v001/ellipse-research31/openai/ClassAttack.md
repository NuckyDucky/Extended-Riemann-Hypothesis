# Non-invariant ideals and the prime-excess transfer

31 December 2026. I found a counterexample to commuting a Galois automorphism with reduction at a chosen split prime. I found **no use of that false step** in the inspected paper or formal transfer. There is a genuine error in a Mathlib prose summary about which ideal is conjugated. The formal lemma has the correct ideal.

I compared the [paper](Paper.pdf) with the [OpenAI Lean source at commit 0a7d702ba75db81ba09de7600adeefcd637588c1](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis). The PDF SHA-256 is 95af7eae4661b66b4a4b2e21ca84f96dcb7558a5cde6b7ef7611898bea903ac1. I recomputed Git blob hashes for the 171 local Lean files against [PinTree.json](PinTree.json). I also inspected the upstream cyclic character calculation and Mathlib revision specified by [the pinned manifest](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lake-manifest.json). This is a source review and finite arithmetic check, without a new compilation or a transitive dependency audit.

## 1. A split digit prime really does move

Take the splitting field $K$ of $x^3-x-1$. Its ordered roots are $\theta_1,\theta_2,\theta_3$. Put $\Delta=\prod_{i<j}(\theta_i-\theta_j)$, $\omega=(1+\Delta)/2$ and let $h$ cycle the three roots in order. Then $\Delta^2=-23$, $\omega^2-\omega+6=0$, and $h$ fixes $\omega$. Use
\[
 \alpha=-1-(1+\omega)\theta_1+(1-\omega)\theta_1^2.
\]
The relative norm is $-7+2\omega$ by the multiplication matrix in [the cyclic calculation](Cyclic.md), so the absolute norm is 59. The prime $\mathfrak q=(\alpha)$ is one of six places over 59. Reduction at the ordered roots $(4,42,13)$ gives $\omega=33$ there. Evaluating the three cyclic translates in $\mathbb F_{59}$ gives
\[
 \alpha\mapsto0,\qquad h\alpha\mapsto2,\qquad h^2\alpha\mapsto49.
\]
I checked all six root permutations. Exactly this one kills $\alpha$. Thus $[x]_{\mathfrak q}\mapsto[hx]_{\mathfrak q}$ is ill-defined. Even the equal residue labels of $0,\alpha$ would separate after this operation. The example attacks the local claim alone. The lower construction in the pin imposes a larger threshold on the digit prime. The same failure of descent holds at any completely split prime of a nontrivial Galois field for every nonidentity automorphism, since the decomposition group is trivial.

**Where this could have failed.** [Definition 3.2](Paper.pdf#page=20) fixes one principal prime above $q$. [Equation (3.10)](Paper.pdf#page=26) balances powers of its generator, with no assertion of equivariance. [Sections 4.4 and 5.1](Paper.pdf#page=31) fix a residue functional there. Section 5.1 distinguishes the low labels reduced at $\mathfrak q$ from the final labels, which retain equality in the full ring of integers. [Definition 5.3](Paper.pdf#page=35) first applies $h$ to an integral signal, then reduces at a test place $v$ over $p$ with Frobenius $h^{-1}$. This is a different map. The actual application in [Lemma 14.1](Paper.pdf#page=90) applies $h$ to $w=\sum_i U_i+\beta_N C$ **including the carry**, an equality in $\mathcal O_K$. A congruence modulo $\mathfrak q^N$ alone would not justify it. The multiplier in [the proof of Theorem 5.6](Paper.pdf#page=93) is integral before the map and acts afterwards as a scalar. There is no division by its residue in this step.

**Lean consumer.** [CoreTest](pin/Comparison/CoreTest.lean#L22) takes a ring homomorphism from $\mathcal O_K$. [TagTest](pin/Comparison/TagTest.lean#L18) requires $q\ne0$ in that target field. [Admissible.tag](pin/Comparison/Gain.lean#L52) quantifies over all good tests. [Low/Test](pin/Activation/Low/Test.lean#L105) instantiates the ring homomorphism by composing $h$, the map into the local integers and local reduction. Here $p>m\ge q$. In [withFinal_conj](pin/Activation/Theorem.lean#L35) the low copies remain fixed. The final labels are unchanged as partitions since $h(y(e))=h(y(e'))$ iff $y(e)=y(e')$. [The actual call](pin/Activation/Theorem.lean#L93) uses precisely this lemma after extraction. Replacing equality of full labels by equality of digit residues would invalidate that argument.

## 2. A single element matters at the test place

For the same global $h$, take $p=29$. The cubic has no root modulo 29. Work in $\mathbb F_{29}[x]/(x^3-x-1)$ and write triples in the basis $1,x,x^2$. Exact modular powering gives
\[
 x^{29}=(7,8,4),\quad x^{29^2}=(22,20,25),\quad x^{29^3}=x.
\]
I reduced products by $x^3=x+1$ and $x^4=x^2+x$. The two orders of the last two roots give the two places over 29. All entries in the last three columns are residue triples.

| Ordered roots | $\omega$ | $\alpha$ | $h\alpha$ | $(h\alpha)^{29}$ |
|---|---:|---|---|---|
| $x,x^{29^2},x^{29}$ | 11 | (28,17,19) | (4,27,26) | (28,17,19) |
| $x,x^{29},x^{29^2}$ | 19 | (28,9,11) | (0,9,24) | (20,11,23) |

Only the first place satisfies the desired congruence. Both Frobenius elements belong to the same conjugacy class. This checks the inverse orientation independently of the class count. A direction error would be invisible in that count for $S_3$. These are local examples, without any assertion about their membership in a large-scale band.

For an unramified rational prime with Frobenius class $C$ and residue degree $f$, the number of places carrying a *particular* element in $C$ is $|G|/(f|C|)$. Indeed conjugation has fibers of size $|G|/|C|$, and each place accounts for $f$ group elements. Each place weighs $f/|G|$. This gives $1/|C|$ for the fixed element, so 29 contributes $1/2$ before the factor $(p-1)\log p/p^2$. At 37 the sole root is 13, a transposition case with one of three places selected and weight $1/3$. At 59 the identity selects all six. This agrees with [equations (3.2)–(3.3)](Paper.pdf#page=20) and [IsFrob, mass and primeWeight](pin/Primes/Frob.lean#L24). The formal [prime excess](pin/Primes/Excess.lean#L17) uses the inverse, exactly as [the local congruence](pin/Primes/FrobAPI.lean#L72) requires.

There is a **documentation error** in the pinned [Mathlib Frobenius header, line 44](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/RingTheory/Frobenius.lean#L44). It puts $\tau\sigma\tau^{-1}$ at $\sigma Q$. But $\sigma Q=Q$ for a Frobenius $\sigma$. At 29 a transposition $\tau$ interchanges the two places and inverts the three-cycle, giving a direct counterexample to the header. The [formal statements, lines 194–221](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/RingTheory/Frobenius.lean#L194) correctly give $\tau Q$. The hypothesis [Algebra.IsInvariant](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/RingTheory/Invariant/Defs.lean#L31) concerns the fixed **ring**. It imposes no global invariance requirement on $Q$.

## 3. Cyclic restriction, orientation and ramification

I checked the overbars in the [rendered page 22](Cyclic22.png). With $U=\langle g\rangle$ the paper uses $\overline{\chi(g)}$ both in the induced class function and in the residue. Summing $\chi(g^{-1}x)$ over the dual of $U$ selects $x=g$. Omitting the bar would select $g^{-1}$. For a cyclic cubic group these differ, although conjugacy in the sextic $S_3$ field masks the change. Dividing the induced function by $|G|$ leaves the centralizer ratio $1/|C|$.

[FrobExpansion](pin/Primes/FrobExpansion.lean#L73) lifts an arithmetic Frobenius as the inverse of the restriction of a **geometric** Frobenius $\sigma$. The [character sum in the pinned upstream dependency](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Frobenius/Chebotarev/CyclicPreimages.lean#L94) tests $a(\mathrm{res}\,\sigma)^{-1}=1$. Its caller sets $a=x^{-1}$ where $x$ restricts to the requested arithmetic element. Thus the resulting arithmetic element is $x$. The [trivial character coefficient and degree factor](pin/Primes/FrobExpansion.lean#L97) supply the common pole residue $1/[K:\mathbb Q]$ in [frobAnalytic](pin/Primes/FrobHecke.lean#L22).

At 23 the reduction is $(x-3)(x-10)^2$. The simple root lifts, and the other quadratic has discriminant of odd valuation as the full discriminant has valuation one. The local decomposition and inertia groups both have order two. The paper retains inertia-invariant terms in the primitive series at [equation (3.6)](Paper.pdf#page=22). Averaging the identity and a transposition yields class coefficients $(1/2,1/6,0)$ for the identity, swap and turn at every exponent. Lean's prime-only mass is **zero** here because e must be one. There is no assertion of termwise equality at 23. [HasResidues.congr_cofinite](pin/Primes/DirichletAPI.lean#L58) allows finitely many changes to first-prime weights. The separate [Artin Euler statement](pin/LFunction/EulerFactors.lean#L115) explicitly requires a Frobenius lift at every prime and the determinant on inertia invariants for every choice. The two lifts at 23 act identically there.

## 4. Passage to the top field and back

[Proposition 3.4](Paper.pdf#page=21) uses cyclic restriction of the virtual character of orders for $K/k$. At a strip zero of $\zeta_k$ the trivial coefficient is positive. The sum of squares bound forces the order of $\zeta_K$ to be positive, whatever the signs of other Artin orders. The reverse implication needed for the corollary is that vanishing of this top order forces all constituent orders to vanish. A zero of the top field need not be a zero of an arbitrary subfield. No such converse is used.

The [formal proof](pin/Primes/Theorem.lean#L47) instead embeds the violating field $k$ into a normal closure $K\subset\mathbb C$. Write $H$ for the subgroup fixing its image **pointwise**. At an interior strip point with $\Re z>1/2$, [frobZeta](pin/Primes/FrobZeta.lean#L63), [zeta_hasResidues](pin/Primes/Zeta.lean#L17) and [uniqueness](pin/Primes/DirichletAPI.lean#L90) give
\[
 [k:\mathbb Q]\sum_{g\in H}r_g(z)=-\operatorname{ord}_z\zeta_k.
\]
For the nonnormal cubic field the subgroup has order two. Its fixed-element masses times three give 3, 1, 0 degree-one primes for the identity, transposition and three-cycle classes respectively. For the quadratic field the subgroup is $A_3$ and the analogous counts are 2, 0, 2. Using setwise stabilization of the quadratic field would incorrectly give two degree-one primes at 37. [IsFrob.fixes_iff](pin/Primes/FrobRestrict.lean#L74) uses pointwise fixation, and [weight_push](pin/Primes/FrobAPI.lean#L60) preserves the normalized local degrees under restriction. A single nonzero summand suffices. No transfer of a specific zero to a particular preassigned class is inferred.

The main [formal statement](pin/Main.lean#L16) is for every number field in universe Type. It requires an entire pole-removed function, nonzero at one and equal on $\Re s>1$ to $(s-1)\zeta_K(s)$. The identity theorem prevents an arbitrary choice inside the strip. The [Hecke and Artin consequences](pin/LFunction/Orders.lean#L89) proceed from the all-field result using cyclic factorization and Brauer induction. This route does not need a fixed-top-field converse.

## 5. Sign and quantifier attacks

For a nonreal maximizing zero $\rho=\beta+i\gamma$, write $z=\rho-1$, $T=\log X$, $u=\log s$ and $A=(e^{bz}-1)/z$ for a positive log period $b$. The coefficient $A$ never vanishes since $|e^{bz}|<1$. With residue $r$ the conjugate terms sum to
\[
 2|rA|\,\exp\{\Re(z(T-u)+cTz^2/2)\}
 \cos\big(\arg(rA)+\gamma(1+c(\beta-1))T-\gamma u\big).
\]
The negative identity residue changes the phase by $\pi$. It would defeat a positivity assertion at a prescribed dilation. [The paper, p. 24](Paper.pdf#page=24) selects complete positive windows of the cosine inside a growing log interval. The slope $-\gamma$ is nonzero. For a real maximizer the class sum vanishes by rational zeta nonvanishing, and a negative identity residue guarantees some positive class. The paper varies neither the class nor $h$ with the dilation.

The [formal Gaussian statement](pin/Primes/Gaussian/Spec.lean#L49) uses a finite rectangle and a single finite list of points stable under conjugation. [The kernel](pin/Primes/Gaussian/Kernel.lean#L151) supplies the interval factor. [Dominance](pin/Primes/Select/Dominance.lean#L210) may choose any nonzero coefficient at a nonreal leader, using a small positive interval of $u/T$ to break ties. The real case uses the all-element residue sum with $k=\mathbb Q$. [The selector](pin/Primes/Select/Proof.lean#L174) fixes one element before the eventual scale and windows. A collision can cancel a particular class but cannot cancel the nonzero fixing-subgroup sum at the witness. The leader need not be that witness.

[PrimeTarget](pin/Primes/Target.lean#L24) has the order $\exists K\;\forall q\ {\rm prime}\;\exists h,P$ with frequent excess on the resulting filter. [Scale](pin/Primes/Scale.lean#L32) uses $m=b^J$, $X=m^2b^{100}$ and threshold $\log q/[K:\mathbb Q]+b/m$ at **every** dilation in $H$. Here $b$ is an integer scale parameter distinct from the paper's log period. [Chebotarev.band](pin/Primes/Chebotarev.lean#L24) supplies a lower bound for each fixed band. [High/Bridge](pin/Activation/High/Bridge.lean#L116) passes this to the schedule separately from the moving-band excess. The [digit prime](pin/Primes/Digit/Exists.lean#L78) is supplied independently. [CriticalLine](pin/Comparison/CriticalLine.lean#L21) chooses it first in the selected field, instantiates the excess, then reuses the same prices for the geometric and arithmetic bounds. The eventual cap and eventual gain intersect the frequent excess. I found no exchange of a moving asymptotic band with a fixed-band Chebotarev limit at this interface.

The local research search returned an older FrobZeta preview, and the loaded class-number lead reached OrbWinding.Price.principal_root. Its field instance and principal-form representation give a root-existence conclusion. They do not assert that a chosen prime of the top field is fixed by all automorphisms. The findings here rely on the displayed calculations and cited sources. They do not certify the remainder of the ERH argument.

