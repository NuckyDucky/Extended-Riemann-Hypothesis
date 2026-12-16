# Extended Riemann Hypothesis — An Evaluation Using Novel Techniques

[Back to the completed ERH proof and final Lean replay](../README.md) · [How to reproduce it](../README.md#reproducibility)

These research notes preserve the development of the proof, including earlier conditional results and separate experiments.

**[Voros's Gaussian shadow spectrum and the Dottie reference channels](../verification/voros-integration/README.md)** — development integration of the 2003 paper; the parity decoder, shadow identities, moment receivers and prime-tail estimates are tracked separately from the published ERH proof.

**[Liu’s alternative ERH argument, section by section](proofs/liu-alternative-erh.md)** covers all 21 sections and 81 subsections of the new paper, with formulas and links to the current field proof, the cylinder comparison and the earlier analytic routes. The accompanying [Lean multiplier package](../verification/liu-direct-comparison/README.md) verifies the local analytic connection in §21.5.

**[From a zero to a contradiction, twice](../verification/cylinder-channels/comparison/axis/collision/radix/phase/ARGUMENTS.md)** walks through OpenAI’s original comparison and the Super Zeta and prime cylinder route, with formulas and source links for both.

**[Recover two field functions on a common grid](../verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/README.md)** uses the same sample positions for every field. On any fixed disk, both reconstruction errors eventually decay geometrically. The proof uses OpenAI’s Vandermonde inverse bound. A separate [compact-set criterion](../verification/cylinder-channels/comparison/axis/collision/radix/phase/grid/README.md#a-criterion-stated-entirely-with-the-polynomials) gives an equivalent formulation of ERH using the polynomials.

**[Joint recovery with the twelve-class prime cylinder](../verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/README.md)** uses one matrix identity to recover two field readings from a single array and to test equality of two pairs of indices. The guide includes a two-cubic example using exact rational arithmetic.

**[From convergent root samples to every number field](../verification/cylinder-channels/comparison/axis/collision/radix/phase/series/README.md)** traces how the convergence theorem for the squared Dottie roots enters the proof alongside arithmetic data from each field.

**[How much of a root sum is enough?](../verification/cylinder-channels/comparison/axis/collision/radix/phase/prefix/README.md)** explains why infinitely many finite prefixes of the conjugate root sums and ideal counts suffice when the exact entire correction is supplied at the sampling points.

<a name="abstract"></a><a name="introduction"></a>

I propose analysis for the **Extended Riemann Hypothesis for Dedekind zeta functions** through a series of techniques I outline in this GitHub. The technique I refer to is 'tetrational lift', and I will also use a mathematical object called the Dottie spire (a tower that arises from this technique), and the Super Zeta spectrum, the formalization of extending our 'tetrational lift' technique to the complex plane with the ordered pairing $`(P,Q)\mapsto(e^{LQ},e^{-LP})`$. This gives the two phases and the Dottie spire directly.

The Dottie spire is the stack of return-period bands near the fold where the two-step multiplier is one. Super Zeta sums inverse powers of the squared roots of $u=\pm\cos u$ from that condition. Its spectrum has two exact contributions. The half-integer zeros of cosine give ordinary zeta at $w=2s$. The change from the cosine determinant to the determinant of the Dottie roots gives a second function, $J(s;1)$. [Dottie fold](#the-reciprocal-lift-and-dottie-spire) · [Where the two terms come from](#ordinary-zeta-and-the-super-zeta-spectrum)

[**Notable novel discoveries**](#notable-novel-discoveries) · [**Recover the Dottie number**](#the-dottie-number-from-the-nonreal-pairs) · [Root recovery recipes](../verification/cylinder-channels/comparison/Recovery.md) · [**Try the calculation at 853**](#try-the-calculation-at-853) · [Worked examples](../docs/proofs/using-the-techniques.md) · [All-field result and dependencies](#proof-status) · [Reproduction](#reproducibility)

The spire supplies my height-selection rule. I can place the measuring circles at any reference height $T\ge203$. For the archived tests I choose a marked Dottie orbit and ask when its Mellin phase first makes one full turn. That gives me a height. I can rinse and repeat the test at other heights. For each exclusion I need the region to cover the proposed zero and the signed estimates to hold there. [Marked orbit and height](#measuring-circles-and-the-super-zeta-address) · [What excludes a zero](#signed-bounds-on-a-disk)

My Gaussian proof strategy starts with a hypothetical zero and follows the **same complex input** into the Super Zeta chart and back. I use two small reflected rings in the original $w$ plane. Lean proves that signed bounds around the whole right measuring circle force the Gaussian reading to be nonzero on both reflected rings.

Writing the quaternions as $`Q_{\rm H}=a+bj`$, with $`a`$ the completed Gaussian reading and $`b`$ the other slot, $`iQ_{\rm H}j-jQ_{\rm H}i`$ gives $`\Im b`$ and $`\Re a`$. The $`jQ_{\rm H}k-kQ_{\rm H}j`$ comparison reads both coordinates of $`a`$. Lean proves that adding ink, or what I call 'painting' in the $`j,k`$ slot, or specifically on that slice of our zeta domain that's mapped to the spectral zeta function *still* leaves that second difference intact! This gives us a *reversible* way to work backwards through the super zeta construction, eg. should we assume that some zero exists, our super zeta function reflects that. 

The archived forced-Gaussian-zero theorem then says exactly what must happen at the original point and its mirror section on the Gaussian rings. Both Gaussian axes go to zero, so a certified surviving axis contradicts that. Murphy’s primitive Gauss-sum work supplies the $`+1`$ sign used to relate the two reflected readings.

A separate low-height rectangle has its own kernel certificate. At the marked height the measuring disks have radius $31/2048$, and the signed test takes retained and omitted bounds around the full right circumference. [Low-height kernel theorem](../verification/quartic-kernel/source/QuarticVerifiedKernel.lean#L23) · [Marked-height hypotheses](../lean-ideal73/ArchivedDottieRing.lean#L72)

## Extended Riemann Hypothesis proof program

For a number field $K$, the target is to put every zero of its Dedekind zeta function $\zeta_K(w)$ in $0<\Re w<1$ on $\Re w=1/2$. I use the Super Zeta construction to select measuring regions and recover their original inputs. I also give a field argument using Frobenius prime weights. Below I spell out the inputs to each proof. [Formal Conjectures target in Lean](../lean-ideal73/FieldTarget.lean#L11) · [All-field reduction](#what-the-all-field-reduction-needs)

[Theorem catalog by name](../docs/theorems/README.md) · [Theorems and their hypotheses](../docs/proofs/research-theorems.md) · [Theta lifts and reinforcement map](../docs/proofs/theta-lift-reinforcement-map.md) · [Spectral results in Lean](../lean/SuperZeta/Results.lean) · [Number-field results in Lean](../verification/stable-field-results/source/FieldResults.lean) · [Common prime windows](#one-window-for-three-prime-tests)

## Proof status

My first all-field Lean result here is [`DerivedComparisonERH.supplied_erh`](../verification/cylinder-channels/comparison/source/DerivedComparisonERH.lean). For every number field $K$, the [supplied statement](../verification/formal-target-integration/FormalTargets/ExtendedRiemannHypothesis.lean) asks for an entire $Z$ agreeing with $(w-1)\zeta_K(w)$ on $\Re w>1$ such that every zero of $Z$ with $\Re w>0$ has $\Re w=1/2$. [The equivalence with the open-strip formulation](../verification/formal-target-integration/local/ninth-pass/ERHAssemblyLinked.lean) uses regularity and nonvanishing on $\Re w\ge1$.

I start with a proposed off-line zero and use the maximal abelian subfield to remove the identity from a sum over the commutator subgroup. What survives is the zero’s multiplicity divided by the field degree. The [selection argument](../verification/cylinder-channels/comparison/source/NonidentitySelect.lean) forces excess in the prime reading of a nonidentity element on arbitrarily late scales. The [comparison](../verification/cylinder-channels/comparison/source/CommutatorComparison.lean) rules that out. It uses major results from [OpenAI’s ERH library](../verification/public-comparison/README.md), in particular `arithmeticBound` and `gainLowerBound`, together with the linked rational Dirichlet theorem and the project’s [Galois descent](../verification/cylinder-channels/comparison/source/DerivedReceiver.lean). [How the selection works](../docs/proofs/using-the-techniques.md#the-nonidentity-commutator-test)

The [local Lean 4.35 reports](../verification/cylinder-channels/comparison/evidence/lean-reports.txt) and [compiled dependency trace](../verification/cylinder-channels/comparison/evidence/assembly.json) record the assembly with only `propext`, `Classical.choice` and `Quot.sound`. The trace reaches the selector and excludes the named upstream final ERH declarations it tests. The module replays use compiled imports. The [separate kernel replay of the assembled field theorem](../verification/cylinder-channels/comparison/evidence/fresh.log) starts from an empty environment and checks the type and proof body after replaying the dependencies. [What to rebuild and what the checks cover](../verification/cylinder-channels/comparison/README.md#evidence-and-repeatability)

I can also start at $\mathbb Q$ and move up one field at a time. Once I know the result for the field below, I only have to [test nonidentity automorphisms fixing that field](../verification/cylinder-channels/comparison/source/RelativeSelect.lean) in the next Galois field. The same [prime comparison](../verification/cylinder-channels/comparison/source/CylinderComparison.lean) rules out the excess. [RelativeERH.supplied_erh](../verification/cylinder-channels/comparison/source/RelativeERH.lean) carries that argument through the descent. Its [282,032-declaration trace](../verification/cylinder-channels/comparison/evidence/relative_checks.json) and module replay use compiled imports. The empty-environment replay linked above covers the first proof.

I can now put [one signed two-by-two matrix](#one-signed-matrix-at-an-exact-precision) at the degree-24 step. [CylinderERH.supplied_erh](../verification/cylinder-channels/comparison/source/CylinderERH.lean#L79) proves the same supplied statement for every number field. The [tower argument](../verification/cylinder-channels/comparison/source/PaintedTower.lean#L44) uses the relative prime comparison below the cylinder and again in larger Galois fields before descent. [The proof and its checks](../verification/cylinder-channels/comparison/README.md#the-signed-determinant-at-degree-24)

What happens at the edge of the strip? In [CylinderDirect.supplied_erh](../verification/cylinder-channels/comparison/source/CylinderDirect.lean#L116) I keep the signed estimate and use the Frobenius residues [on and beyond $\Re s=1$](../verification/cylinder-channels/comparison/source/CylinderDirect.lean#L22). At $s=1$ I use the nonzero value of the regularized function. [Where the two arguments differ](../verification/cylinder-channels/comparison/README.md#frobenius-residues-at-the-boundary) · [Direct dependency trace](../verification/cylinder-channels/comparison/evidence/direct.json)

In the [isolated positive-scale variant](../verification/cylinder-channels/comparison/positive/README.md), I can take $J=0$ at the prime center and use a positive auxiliary exponent at that same center. [CylinderAny.supplied_erh](../verification/cylinder-channels/comparison/positive/source/CylinderAny.lean#L14) proves the statement for every number field. Its [trust-zero replay](../verification/cylinder-channels/comparison/positive/evidence/replay.log) checked 167,349 reachable declarations across 5,601 modules and recovered the same theorem type and proof body.

Two [further proofs](../verification/cylinder-channels/comparison/positive/README.md#four-proofs-of-the-same-statement) use the [fixed gain ceiling](../verification/cylinder-channels/comparison/Gain.md). In [GuardedCylinder](../verification/cylinder-channels/comparison/positive/source/GuardedCylinder.lean#L143) I use the signed determinant, the twelve-class decoder and the Super Zeta observations. In [OrbitResidues](../verification/cylinder-channels/comparison/positive/source/OrbitResidues.lean#L69) I sum the vanishing residues over the stabilizer of an embedded field. The separate trust-zero replays checked [167,549 declarations across 5,624 modules](../verification/cylinder-channels/comparison/positive/evidence/guarded-replay.log) and [130,783 across 4,169](../verification/cylinder-channels/comparison/positive/evidence/uniform-replay.log). Both recovered the theorem type and proof body.

How much of the degree-24 cylinder do I need to read? In [FocusedCylinder](../verification/cylinder-channels/comparison/positive/source/FocusedCylinder.lean#L166) I choose either turn before choosing a zero, a disk or a scale. Once the degree-eight field is clear, a zero of order $m$ in the right half of the strip upstairs would give that turn [residue $m/48$](../verification/cylinder-channels/comparison/positive/Inputs.md). This lets me test one direction at the cylinder step. The later field lifts still use the general selector. The [trust-zero replay](../verification/cylinder-channels/comparison/positive/evidence/focused-replay.log) checked 167,132 declarations across 5,598 modules and recovered the same theorem type and proof body.

For the larger field lifts, I can take one mean over the nonidentity automorphisms fixing the embedded field. In [AxisCylinder](../verification/cylinder-channels/comparison/axis/source/AxisCylinder.lean#L21) I approximate each weighted reading by a polynomial. Its sign intervals let me choose a single direction on enough of the band to apply the rounding theorem. See [the argument](../verification/cylinder-channels/comparison/axis/README.md), the [all-field replay](../verification/cylinder-channels/comparison/axis/evidence/selected-replay.log) and the [paths to the 840 OpenAI modules reached by the proof](../verification/cylinder-channels/comparison/axis/atlas.py).

In [AxisSigned](../verification/cylinder-channels/comparison/axis/collision/README.md) I reduced the price test to a sparse set of scales. For each exponent, I can use arbitrarily large denominators and then arbitrarily large powers of one prime. If ERH failed, one field would defeat every choice of that prime. The [proof](../verification/cylinder-channels/comparison/axis/collision/source/AxisSigned.lean#L80) puts both claims on the same core and budget.

The [packed proof](../verification/cylinder-channels/comparison/axis/collision/radix/README.md) encodes both cylinder coordinates in one residue. It reaches 834 OpenAI modules out of 868 imported, compared with 836 out of 870 in the [earlier signed proof](../verification/cylinder-channels/comparison/axis/collision/README.md).

The [strip proof](../verification/cylinder-channels/comparison/axis/collision/radix/README.md) supplies both inputs to the [closed theorem `FieldTarget.AxisStrip.supplied_erh`](../verification/cylinder-channels/comparison/axis/collision/radix/strip/AxisStripERH.lean). Its dependency graph contains 164,587 declarations and reaches 781 of the 819 imported OpenAI modules.

The [integer mask proof](../verification/cylinder-channels/comparison/axis/collision/radix/square/README.md) uses a single residue per column. Its [closed theorem](../verification/cylinder-channels/comparison/axis/collision/radix/square/AxisSquareERH.lean) reaches 763 of 804 imported OpenAI modules across 163,527 declarations. It keeps OpenAI’s real lattice transference and `NoCrossing`.

The [finite phase proof](../verification/cylinder-channels/comparison/axis/collision/radix/phase/README.md) chooses all residues at once with a weighted sum. Its trace reaches 760 of 798 imported OpenAI modules across 163,444 declarations. The [source index](../verification/cylinder-channels/comparison/axis/collision/radix/phase/roles.md) groups the 255 modules reached exclusively through `AxisCollision.wins`.

The [rooted proof](../verification/cylinder-channels/comparison/axis/collision/radix/phase/rooted/README.md) uses a product of cylinder matrices and detects zeros in the Super Zeta variable. The trace for `FieldTarget.Rooted.supplied_erh` reaches 163,545 declarations. It reuses arguments from the same 760 OpenAI modules as the earlier phase proof.

The [packing and clock estimates](#which-bands-fit-and-how-many-clock-steps-they-need) explain the quantitative choices. [FocusedPaths.lean](../verification/cylinder-channels/comparison/positive/FocusedPaths.lean) checks that the supplied statement unfolds to the explicit all-field formula. [Thirteen paths through the proof bodies](../verification/cylinder-channels/comparison/positive/evidence/focused-values.json) show where the arithmetic and analytic inputs enter.

I can check a disk by [testing a triangular matrix](../verification/cylinder-channels/comparison/source/DiskMatrixComplete.lean). The inner disk has to be clear. Zeros may still lie between it and the outer measuring circle. For a [finite Dottie grid](../verification/cylinder-channels/comparison/source/FixedDottieTwoGrid.lean) I can use one row count $m$ and one cutoff $2^m$ for every address, with a separate rational inverse at each address. [How a relative prime bound supplies the grid records](../verification/cylinder-channels/comparison/source/RelativeGrid.lean)

For the abelian step, the linked rational Dirichlet theorem and the checked cyclotomic transfer prove Dedekind RH for every abelian Galois extension of $\mathbb Q$, including the sextic's quadratic base $\mathbb Q(\sqrt{-23})$. The linked field proofs and the 1,027-declaration cylinder audit report only `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorryAx` or project-declared axioms in the checked dependencies. [Abelian results](../stable-ports/validation/prime-cylinder/DirectAbelianScope.lean#L8) · [Abelian proof audit](../verification/stable-discriminant23/named-proofs.log) · [Cylinder proof audit](../validation/prime-cylinder/cylinder-audit-replay.txt)

The earlier sextic and general-field implications take [cofinal prime-area bounds](../verification/stable-all-field-green-ranks/source/AllFieldGreenRanks.lean#L39) or a separate [weighted disk cover](#what-the-all-field-reduction-needs) as inputs. I now use the field result to return to [the prime estimates](../verification/cylinder-channels/comparison/source/SharpAssembly.lean). The original Dottie and Gaussian certificates below retain their own orbit, coverage and boundary hypotheses.

## Try the calculation at 853

At cutoff $853$ I get four turns and two identities in the residue-one class. My count is $4-2\cdot2=0$. Did the prime sum cancel? Multiply the primes.

~~~math
8\log\frac{541\cdot577\cdot601\cdot673}{(829\cdot853)^2}
=8\log\frac{126259078261}{500042736769}
\simeq -11.010860766.
~~~

The sign is decided by two integers. The sextic score changes sign at $829$. After I adjoin a primitive twelfth root of unity, the degree-24 score is still positive at $829$ and goes negative at $853$. In both cases I use the shell $m/2<p\le m$.

![Signed log sums in the sextic and the degree-24 field at the same integer cutoffs, with the cells from 829 through 876 shaded](../docs/figures/cylinder-signs.svg)

[**Worked guide from the reciprocal lift to the field result**](../docs/proofs/using-the-techniques.md) · [Interactive cylinder lab](../docs/proofs/cylinder-lab.html) (download and open locally) · [Python example](../tools/erh_examples.py)

Run this from the repository root with Python 3.11 or later. The example counts cubic roots modulo each prime, recovers all twelve classes from the quaternion coordinates and calculates three estimates on the shaded window. The counts and products are exact. The reported logarithms and integrals are numerical.

~~~sh
python -B tools/erh_examples.py
~~~

<a name="novel-notices"></a>

## Notable novel discoveries

I started with a quadratic that gave me an unusually good approximation to $\pi$. One question kept coming up as I worked backwards through the construction. Take the only real squared root out of Super Zeta. Multiply every remaining entry by the same nonzero complex number and shuffle the lot. **Can I tell you what you took out?** With two sums I can tell you that *and* the number you multiplied by.

By *novel* I mean the constructions, identities and proof steps we worked out here. The links show what each step builds on and which parts I checked numerically. I’m leaving the question of historical priority open.

[The reciprocal lift](#from-my-quadratic-to-the-dottie-fold) · [Two grids](#two-reference-grids-for-the-same-roots) · [The product](#the-dottie-number-from-the-nonreal-pairs) · [110 decimal places](#the-dottie-number-from-integer-arithmetic) · [The shuffle](#what-survives-a-shuffle-and-a-complex-multiplier) · [Quaternion paint](#what-the-quaternion-paint-preserves) · [Regular bands and clocks](#which-bands-fit-and-how-many-clock-steps-they-need) · [Prime inversion](#which-primes-survive-the-inversion) · [The field argument](#what-remains-after-i-remove-the-identity)

### From my quadratic to the Dottie fold

I shifted the ordinate of my quadratic by putting $p=2y+3$. The two solutions then exchange under $p\mapsto-1/p$. At $x=e$ the upper solution misses $\pi$ by about $8.6820\times10^{-20}$ on the low side. Completing the square gives $Y^2=(N-D)^2+4N^2$. The two factors $N-D\pm2iN$ explain how a question about an approximation to $\pi$ gave me the [Gaussian quartic](#gaussian-quartic-and-dedekind-zeta) I use for the field tests. [My two quadratics and the change of coordinates](../docs/proofs/reciprocal-constructions.md#L31-L86) · [Precision proof](../lean/SuperZeta/MemePrecision.lean)

For the reciprocal tower I kept **both** bases $e^L,e^{-L}$ and the order of their updates. On the imaginary axis I get Baker and Rippon’s half-step. Off the axis the two coordinates can have different periods. In the [mixed-period interval calculation](../archive/2026-11-18-dottie-mixed-cap-period-v001/README.md), the cap $(1,1)$ approaches a cycle with scalar periods $321$ and $320$. The first joint return under the two-step map takes $102{,}720$ iterations. The original paired period is **205,440**. [Ordered returns and earlier work](#the-reciprocal-lift-and-dottie-spire)

At multiplier one I can reverse the whole construction. Give me a root $u=\sigma\cos u$ with $\sigma=\pm1$. I recover the two exponents and the logarithm of the base.

~~~math
U=\sigma\sin u+iu,\qquad V=\sigma\sin u-iu,\qquad L=\sigma i e^{-\sigma\sin u}.
~~~

Now $UV=1$ and the ordered fixed pair is $(e^U,e^V)$. The positive real root $d=\cos d$ gives the fold $L_*=i e^{-\sin d}$, with negative curvature in the height function. The same inverse works at every nonreal level. The characteristic equation occurs in Hupkes’s work on mixed-type equations. My midpoint boundary operator has a Hilbert–Schmidt inverse. Taking the Fredholm determinant for the square of that inverse gives $\cos^2\sqrt v-v$ at unit coupling. [Inverse in Lean](../lean/SuperZeta/Quartet.lean) · [Fold](../lean-ideal73/SuperZeta/Dottie.lean#L155) · [Boundary operator, determinant and relation to Stoutemyer’s cosine inversion](../docs/proofs/quartet-spectrum.md)

### The signs and the angle of a return

At $L=\log 2$ the words $(-,+)$ and $(+,-)$ take $1$ to $\sqrt2$ and $1/4$. For **any** real $L>0$ I can recover every sign from the final value. Its position above or below $1$ tells me the last sign. Taking its logarithm and dividing by that signed $L$ undoes one stage. At fixed complex $L\ne0$ the entire composed map determines the word. At fixed $L=m\pi i$ with nonzero integer $m$, just the first two derivatives at $1$ suffice. [Map and endpoint](../stable-ports/lean/SuperZeta/SignWords.lean#L167) · [Two derivatives](../stable-ports/lean/SuperZeta/CapRecovery/HiddenLift.lean#L227)

What if I hide $m$ too? For a nonempty word with composed map $f$ and a nonzero integer lift, the single ratio $f''(1)/f'(1)$ determines the lift and word up to one simultaneous change. Replace $m$ by $-m$ and flip every sign in the word. Every stage then has exactly the same exponent as before. Lean proves this is the only ambiguity. [Ratio](../stable-ports/lean/SuperZeta/CapRecovery/Resonant.lean#L19) · [Hidden lift and sign recovery](../stable-ports/lean/SuperZeta/CapRecovery/HiddenLift.lean#L183)

I ran into another ambiguity with the period-640 orbit. Reflecting the angle across $-\pi/2$ can leave the squared determinant unchanged. I measured the reciprocal-root sums $M_\pm$ at two labeled offsets $\theta\pm\pi/6$. For regular probes put $S_\pm=1-2/M_\pm$. Then $S_+-S_-=\cos\theta$ and $(S_++S_-)/\sqrt3=\sin\theta$. I get the **direction** back. [Two-trace inverse](../lean/SuperZeta/Oriented/SpectralInverse.lean) · [The measured lap and the convention for positive angles](../docs/proofs/reciprocal-constructions.md#L328-L360)

On the sixth Hurwitz path I found a different ambiguity. The path crosses height $37.25$ three times, and near $-0.14560046+37.21759523i$ it visits the **same point** twice. I hid the position, the angle and both traces. In the interval experiment, the first Hurwitz summand alone distinguished the two visits. The outgoing directions were about $2.482077$ and $0.054293$ radians counterclockwise from the positive real axis. [Three crossings](../archive/2026-11-19-sixth-passes-v001/README.md) · [The two hidden visits and the limits of this inverse](../archive/2026-11-19-single-term-inverse-v001/README.md)

### The limiting displacement of one quarter

I weighted the radius $R_n$ of each quartet of logarithmic parameters by the probability that two independent sign words of length $2n$ both balance. Put $B_n=4^{-n}\binom{2n}{n}$, $C_n=R_nB_n^2/2$ and $D_n=\pi nB_n^2$. The leading terms cancel. What survives in $n-nC_n$ tends to **one quarter**. The zeta function of the displaced levels $nC_n$ continues to the value $-1/4$ at zero. [Choice of weights and displacement](../docs/proofs/reciprocal-constructions.md#L699-L726) · [Level zeta](../lean/SuperZeta/DeformedZeta.lean)

There was a bonus in the factorial part. If $\rho_n$ is the logarithmic error in Stirling’s leading approximation to $n!$, then $\log D_n=2\rho_{2n}-4\rho_n$. Iterating gives me the error on **one** factorial.

~~~math
\rho_n=-\frac14\sum_{j\ge0}2^{-j}\log D_{2^jn},\qquad
0\le\log D_n+\frac1{4n}\le\frac1{96n^3}\quad(n\ge1).
~~~

The full normalized product $N^{1/4}\prod_{n=1}^N C_n$ tends to $e^{\sin(d)/2}/G(3/2)^2$ with Barnes’s $G$ function. This product uses the **parameter radii**. The product for $d$ below uses the **cosine roots**. [Telescoping proof](../stable-ports/lean/SuperZeta/StirlingCorrection.lean#L325) · [Signed remainder](../stable-ports/lean/SuperZeta/StirlingExpansion.lean#L289) · [Barnes–Dottie derivation](../docs/proofs/reciprocal-constructions.md#L793-L813)

Does the actual quartet radius matter if I already know the limiting displacement? Set $\delta_n=n-nC_n$. The Hurwitz value $\zeta(-1,1-\delta_n)$ changes sign between **28 and 29**. The displacements there are about $0.211094$ and $0.211856$, on opposite sides of $(1-1/\sqrt3)/2$. Directed arithmetic through level $127$ and an analytic bound from $128$ onward give a negative value through $28$ and a positive value thereafter. Replace $R_n$ by $2\pi n$ and the crossing disappears. Lean proves that the comparison displacement $n(1-D_n)$ stays above that threshold at every positive integer. [Quartet calculation and tail](../docs/proofs/reciprocal-constructions.md#L728-L745) · [Comparison grid in Lean](../lean/SuperZeta/Barnes.lean#L196-L224)

### Two reference grids for the same roots

Write $u_k=x_k+it_k$ for the first-quadrant root at level $k\ge1$. In each sum I include $d^{-2s}$ once. At level $k$ I take the principal powers $(u_k^2)^{-s}$ and $(\overline{u_k}^2)^{-s}$. For a reference position $a_k$ I subtract $2(a_k^2)^{-s}$ at that level. Here is what changing that reference does.

| Reference before squaring | What I can sum directly | What I get at $s=1/2$ |
| --- | --- | --- |
| None | [The raw spectrum exactly for $\Re s>1/2$](../verification/cylinder-channels/comparison/source/OddBoundary.lean#L52) | A divergent sum. The continuation has residue $1/\pi$. |
| $\pi(k-1/2)$ | [The correction $J(s;1)$ for $\Re s>0$](../verification/cylinder-channels/comparison/source/OddRelative.lean#L83) | $J(1/2;1)$ |
| $\pi k$ | [The integer-grid series $I(s)$ for $\Re s>-1/2$](../verification/cylinder-channels/comparison/source/OddGridEquality.lean#L35) | $J(1/2;1)+4\log(2)/\pi$ |

On the integer grid I add the powers of the two conjugate squares before estimating the error. At $s=-1/2$ the residual is exactly $-2(\pi k-x_k)$, and the real partial sums go to $-\infty$. [Pair estimate](../verification/cylinder-channels/comparison/source/OddPairEstimate.lean#L57) · [Summation and differentiation](../verification/cylinder-channels/comparison/source/OddIntegerSeries.lean#L81) · [Boundary proof](../verification/cylinder-channels/comparison/source/OddGridBoundary.lean#L36)

Subtract the two corrected sums at the same cutoff. Every Dottie term cancels, right down to the real one. For $\Re s>0$, $2s\ne1$, I get

~~~math
I(s)-J(s;1)=2\pi^{-2s}(2^{2s}-2)\zeta(2s).
~~~

In $0<\Re s<1/2$ the factor multiplying zeta never vanishes. **Two convergent series agree exactly at the ordinary zeros pulled back by $w=2s$, with the same order of contact.** The remaining grid sum is the classical alternating zeta calculation. The point here is how far each of my two root sums converges on its own. [Finite cancellation, equality and multiplicity](../verification/cylinder-channels/comparison/source/OddTwoGrids.lean#L17) · [Separate cofinal count input for the ordinary RH route](../verification/quartic-kernel/source/QuarticHeightAssembly.lean#L53)

### The Dottie number from the nonreal pairs

Why did I want to get past zero? I can now differentiate $I$ there. I get $I(0)=1$ and $I'(0)=0$. The real term contributes $-2\log d$ to that derivative. Each nonreal pair with its subtraction contributes $2\log((\pi k)^2/(x_k^2+t_k^2))$. So the nonreal part has to put back exactly what the real part took out.

~~~math
\boxed{\displaystyle d=\prod_{k=1}^{\infty}\frac{(\pi k)^2}{x_k^2+t_k^2}}
~~~

One factor per pair is enough. I can generate those levels without solving for $d$. For the first $N\ge4$ factors let the product be $P_N$ and write $L_N=\log(21N)$. Then $0\le\log(P_N/d)\le(L_N^2+2L_N+2)/(\pi^2 N)$. [Derivative at zero](../verification/cylinder-channels/comparison/source/OddGridEquality.lean#L63) · [Convergence and product](../verification/cylinder-channels/comparison/source/OddDottieProduct.lean#L56) · [Finite bound](../verification/cylinder-channels/comparison/source/OddDottieTail.lean#L66) · [Kernel replay](../verification/cylinder-channels/comparison/evidence/fresh-dottie.log)

### Letting the second half of the roots calibrate the first

Can I take $\pi$ out of the calculation too? Set $r_k^2=x_k^2+t_k^2$. I use levels $N+1$ through $2N$ to measure a scale, then use levels $1$ through $N$ for the product.

~~~math
q_N=\frac{\sum_{k=N+1}^{2N}2x_k/r_k^2}{\sum_{k=N+1}^{2N}2/k},
\qquad S_N=\prod_{k=1}^N\frac{k^2}{q_N^2r_k^2}.
~~~

For the original levels, $q_N$ approaches $1/\pi$ from below with an explicit bound for every $N\ge1$. At $N=2048$ the error using $2\log2$ in the denominator is about **159.56 times** the error using the finite harmonic weight above. The integer grid also puts $J(1/2;1)$ between $0.289987437748$ and $0.289988425861$ in that run. [Band inequality](../verification/cylinder-channels/comparison/source/OddIntegerBand.lean) · [Correction bound](../verification/cylinder-channels/comparison/source/OddIntegerTail.lean) · [Exact inputs and rounding](../verification/cylinder-channels/comparison/integer_example.py)

Now multiply every $x_k,t_k$ by the same nonzero real $c$. Then $q_N$ becomes $q_N/c$ and **every factor** in $S_N$ stays put. For $N\ge4$ I get $S_N e^{-E_N}\le d\le S_N$ with

~~~math
E_N=\frac{L_N^2+2L_N+2+4\log^2(42N)}{9N}\longrightarrow0.
~~~

The estimator needs the correct levels in order. The example uses $\pi$ to *generate* the root boxes. The calculation receiving the boxes uses the coordinates and the integer indices. [Original scale](../verification/cylinder-channels/comparison/source/OddRootRecovery.lean#L54) · [Unknown real scale](../verification/cylinder-channels/comparison/source/OddScaleFree.lean#L89) · [Kernel replay](../verification/cylinder-channels/comparison/evidence/fresh-scale.log)

### The Dottie number from integer arithmetic

This time I take away **all** the root coordinates. For $D(v)=\cos^2\sqrt v-v$ let $p_m$ be the coefficient of $v^{m-1}$ in $-D'(v)/D(v)$ for $m\ge1$. By the logarithmic derivative it is the sum of inverse $m$th powers of the squared roots, including $d^2$. I turned Newton’s recurrence for this determinant into an integer table with entries $(2m)!\,p_m$. The first two moments are $2$ and $10/3$. [Moment identity](../verification/cylinder-channels/comparison/source/OddNewtonConvolution.lean) · [Integer algorithm](../verification/cylinder-channels/comparison/source/OddIntegerAlgorithm.lean)

~~~math
\left|p_m-d^{-2m}\right|\le4(4/9)^m,\qquad
\sqrt{\frac{p_m}{p_{m+1}}}\longrightarrow d.
~~~

So I can use a single moment to enclose $d$, or take successive ratios to recover the value of the infinite product. If I have a few nonreal levels handy, subtracting the first $N$ pairs improves the error bound to $2/((2m-1)N^{2m-1})$ whenever that is smaller. For example, $p_8=80548636834/638512875$ and $64$ pairs give me $0.739085133215160641655312087673\ldots$ already. [Error and ratio](../verification/cylinder-channels/comparison/source/OddTraceRatio.lean#L48) · [Agreement with the product at every moment](../verification/cylinder-channels/comparison/source/OddClosure.lean#L37) · [Finite pair subtraction](../verification/cylinder-channels/comparison/source/OddMomentRecovery.lean) · [Tail](../verification/cylinder-channels/comparison/source/OddMomentTail.lean)

At $m=180$ the integer test with the error bound above gives the first **110 decimal places**. Here is the truncation.

~~~text
0.73908513321516064165531208767387340401341175890075746496568063577328465488354759459937610693176653184980124664
~~~

I checked the same two rational endpoints a second way using alternating cosine bounds. Both proofs use the same last step to calculate $\lfloor10^{110}d\rfloor$. [Trace proof](../verification/cylinder-channels/comparison/source/OddTraceExact.lean#L29) · [Cosine proof](../verification/cylinder-channels/comparison/source/OddDottieCheck.lean#L102) · [Exact digits](../verification/cylinder-channels/comparison/source/OddFirstDigits.lean#L26) · [Trace replay](../verification/cylinder-channels/comparison/evidence/fresh-trace.log) · [Cosine replay](../verification/cylinder-channels/comparison/evidence/fresh-cosine.log)

### What survives a shuffle and a complex multiplier

Remove $d^2$. Take **both** squared roots at every nonreal level, multiply each square by the same unknown $c\in\mathbb C\setminus\{0\}$ and give them to me in any order as $w_j$. I get to keep only two running sums. In the limit they give

~~~math
a=\sum_j\frac1{w_j}=\frac{2-d^{-2}}c,\qquad
b=\sum_j\frac1{w_j^2}=\frac{10/3-d^{-4}}{c^2}.
~~~

Dividing $b$ by $a^2$ cancels the entire complex multiplier. Put $r=\Re(b/a^2)$ and $A=2-d^{-2}$. The two moment equations give $(1/A-3)^2=\tfrac32(5-r)$. Since $0<A<1/3$ I know which square root to take.

~~~math
A=\frac1{3+\sqrt{\tfrac32(5-r)}},\qquad
\boxed{d=\frac1{\sqrt{2-A}},\qquad c=\frac A a}.
~~~

Here $c$ acts on the squares. A prefix can stop halfway through a pair. As long as every entry occurs exactly once, both answers converge and the multiplier is unique. The theorem gives no uniform finite error bound over all shuffles. With $2{,}048$ complete levels and $c=2+3i$ the floating-point example gives $d\approx0.7390840344$ and $c\approx2.00110+3.00166i$. Drop level one and I get $3.34749+5.02123i$ for the scale. That last experiment shows why I specified *every* level. [Choice of sign](../verification/cylinder-channels/comparison/source/OddShape.lean#L35) · [Exact recovery](../verification/cylinder-channels/comparison/source/OddUnordered.lean#L78) · [Prefixes and uniqueness](../verification/cylinder-channels/comparison/source/OddShuffledLimit.lean#L27) · [Kernel replay](../verification/cylinder-channels/comparison/evidence/fresh-shuffle.log) · [Run the examples](#reproducibility)

### Getting the roots back from Super Zeta

I also worked in the opposite direction. Start with the correction $J(1/4+iT;1)$ and raise $T$. The first upper root dominates. Once I recover and subtract its power, the second root dominates the remainder. For each real shift $h$ I take the limit of the ratio of the remainders at $T+h$ and $T$ as $T\to\infty$. Differentiating that limiting function at $h=0$ gives me $-2i$ times the principal logarithm of the next root. I can repeat this at **every finite rank**. [Recursive inverse in Lean](../stable-ports/lean/SuperZeta/MellinRootPeeling.lean#L443) · [Real root from the positive axis](../stable-ports/lean/SuperZeta/MellinDottieRecovery.lean#L294)

For my two-input sum take $x=r+ih$, $y=r+ik$, $r>1/4$. A pair of squared roots $R e^{\pm i\psi}$ contributes $2R^{-2r}e^{-i(h-k)\log R}\cosh((h+k)\psi)$. Hold $h+k=0$ to read the radii. Vary $h+k$ at fixed $h-k$ to see the angles. In the [five-reading interval experiment](../docs/proofs/reciprocal-constructions.md#L566-L596) I isolated the first pair by subtracting two totals near $8.49\times10^8$ that differed by only about $1.20\times10^{-33}$.

The same roots let me read the residue and finite part at $1/2$. After subtracting $J$ those two coefficients give Euler’s constant. At $3/2,5/2,\ldots$ the corrected values give the odd zeta values with explicit scale factors. **OpenAI’s theorem** supplies joint algebraic independence of $\pi,\zeta(3),\zeta(5),\ldots$. I used it to prove that I can choose one sum, full or correction, at each of these half-integers so that the entire chosen family and $1/\pi$ are algebraically independent over the algebraic numbers. The side can vary with the sample. [Finite part](../verification/cylinder-channels/comparison/source/OddFinitePart.lean#L79) · [Selection from differences](../verification/cylinder-channels/comparison/source/OddChoices.lean#L36) · [Transfer and source](../verification/cylinder-channels/comparison/source/OddHoffman.lean)

### A height from a marked lap

At my marked flanks both scalar periods are $320$. The ordered orbit first returns after $640$ updates. For the derivative scale I count the $320$ appearances of one stage. Taking the logarithm of the ratio $\sqrt{x^2+y^2}/y$ gives the factor $160$ in $T_D=2\pi/(160\log(1+(x/y)^2))$. I can also invert that rule to find the flank for a nearby height. [Interval replay of the orbit and winding](../verification/dottie-height/README.md) · [Inverse in Lean](../lean-ideal73/DottieHeightTransport.lean#L15)

At the first three multiples of $T_D$ the interval counts in my three short windows were **2, 5 and 4** simple ordinary zeros on the line. My height rule selects where to look. A disk exclusion needs coverage of the proposed point and bounds on the whole circumference. For general fields I used the mixed theta continuation from AxiomMath and showed how to pay for the gaps between samples and the omitted integral separately. For each number field the [completed weighted sample condition through $7/8$](../validation/dottie-score/dedekind-mixed-theta/DedekindWeightedDottieCompleteness.lean#L147) is equivalent to Dedekind RH. [What the cover requires](#what-the-all-field-reduction-needs) · [Window evidence](../docs/proofs/reciprocal-constructions.md#eleven-simple-critical-line-zeros-in-the-three-height-windows) · [Sample bound](../verification/stable-weighted-dottie-scope/source/DedekindWeightedDottieSamples.lean#L90)

### What the quaternion paint preserves

I wanted to mark a point and still be able to check the Gaussian factor there. My chart recovers the original $w$ in its high band. With $Q=a+(b+\eta)j$ and $D(Q)=jQk-kQj$, changing the ink $\eta$ leaves $D(Q)=2i\overline a$ fixed. Read $D(jQ)$ and I get $-2i(b+\eta)$ as well. At the same $w$ I can now test each factor of my quartic zeta separately. [Chart and two ordered readings](../lean-ideal73/SuperZeta/QuarterLine/QuarticTurn.lean#L63) · [The three zero tests](../lean-ideal73/ArchivedQuarticSpectralAddress.lean#L55)

In the [low rectangle](../verification/quartic-kernel/source/QuarticVerifiedKernel.lean#L18) given by $|x|\le1/20$ and $|t|\le27/100$, I proved $\Im a(1/2+x+it)=xtS(x,t)$ with $S>400{,}000$ and excluded off-line Gaussian zeros there. If the two signed bounds $-190x_wS_0$ and $+189x_wS_0$ hold around the whole right measuring circle, they leave a margin $x_wS_0$ in the test for my [reflected rings](../lean-ideal73/ArchivedQuarticSpectralAddress.lean#L80). Murphy’s Gauss-sum result enters the reflection. The [marked field test](../validation/dottie-score/DottieProductionField.lean#L13) takes the moment enclosures, joint omitted-sum bound and nonvanishing of the ordinary and beta factors at the trial point.

At $73$ the ordered Hecke coefficients at odd powers are $(-1,1)$. Add them and both places disappear from the coefficient. I kept the places separate. Conjugation by $i+k$ or $i+2k$ swaps $(3+8j)^m$ and $(3-8j)^m$ for **every** $m\ge1$. On the imaginary lift it exchanges the Dottie stage orders too. The case $m=1$ illustrates classical metacommutation. [Place matrices and lifts](#quaternion-place-swaps-at-73) · [Which ideals have norm 73](../docs/proofs/gaussian-ideals-and-super-zeta.md)

Here is why keeping the places matters. The signed Gaussian coefficient at $73$ is zero, yet there are **two** ideals of norm $73$ in my quartic. Both are above $(3-8i)$. Above $(3+8i)$ there is one prime of norm $73^2$. At norm $73^n$ I count the solutions of $a+b+2c=n$ in nonnegative integers. For $n=2r$ there are $(r+1)^2$, and for $n=2r+1$ there are $(r+1)(r+2)$. [All three prime ideals](../lean-ideal73/PrimeDecomposition73.lean) · [Bijection at every exponent](../lean-ideal73/PrimePowerIdealCount.lean)

I could even **select** a place by changing the order and weights of centered turns. With common multiplier $z$, my normalized second-derivative difference has factor $(1-z^{36})^r$ in $36r+1$ turns. Evaluated on the labeled diagonal entries with initial difference one, it reads $0\bmod73^r$ at one place and $1\bmod73$ at the other. [Construction and proofs](../validation/quaternion-place-paths/ordered-turn-words.md)

I can select one place over $73$ and one over $89$ at the same depth $r\ge1$ with **two weighted turns**. At $z=3+8j$, the relation $z^2=6z-73$ reduces $((6-z)(8-z))^r$ to $a+bz$ with integer coefficients. Its squared norm is $(a+3b)^2+(8b)^2=(73\cdot89)^r$. Every nonzero integral affine reading vanishing at the selected places modulo $73^r$ and $89^r$ has at least that squared norm. The two turns attain the minimum. [Weights and norm](../validation/quaternion-place-paths/QuaternionTurnProduct.lean#L25-L55) · [Selection and sharp lower bound](../validation/quaternion-place-paths/QuaternionTurnProduct.lean#L121-L181)

### Reading all twelve positions with the spire

The log modulus of the first phase of my neutral reciprocal pair is $\sin d$, where $d=\cos d$. That gives me one physical step. I use the shuffled, scaled squares of the nonreal roots to [calibrate the frequency](../verification/cylinder-channels/comparison/source/SpireCalibration.lean) for a clock with twelve positions. The limiting phase $\rho$ has order twelve.

How do I tell which position I am looking at? For a complex reading $z$ I try each $j$ from $0$ to $11$ and compute

$$
R_j(z)=\frac{1}{12}\sum_{k=0}^{11}(z\rho^{12-j})^k.
$$

At $z=\rho^i$ that gives one for $j=i$ and zero elsewhere. The geometric sum is classical. The part I had to connect was the clock from the spire to the twelve painted positions. With a finite prefix I keep a position when $\Re R_j(z)>1/2$. [Lean proves](../verification/cylinder-channels/comparison/source/SpireProjection.lean) that for all sufficiently long prefixes this works at every position at once, even with additive errors tending to zero. The point where it starts working can depend on the shuffle and the errors.

For the residue-one turn I can also [take a dot product with the turn row](../verification/cylinder-channels/comparison/source/PaintedMatrixTurn.lean) and divide by twelve. The quaternion reading gives the same indicator. To tell which way the turn went I keep both marks bracketing the prime. The [upper triangular matrix product](../verification/cylinder-channels/comparison/source/PaintedTurnOrder.lean) then remembers the weighted count of right turns followed by left turns in its top right entry.

### A finite matrix for a whole band of primes

Suppose the rank of a nonsingular square integer matrix drops by $r$ modulo $p$. Then [$p^r$ divides its determinant](../verification/cylinder-channels/comparison/source/DeterminantRank.lean). All the primes in my band use **the same matrix**. I can add the costs $r\log p$ and [bound the total by Hadamard's inequality](../verification/cylinder-channels/comparison/source/DeterminantHeight.lean). The height here is the sum of the logarithms of the Euclidean row lengths.

Now turn it around. Give $p$ one diagonal slot for every unit of rank loss I want at $p$. Those slots cost exactly $r\log p$ and cause no loss at the other primes. [This attains the least possible height](../verification/cylinder-channels/comparison/source/DeterminantCopies.lean). With the [rounded prime weights](../verification/cylinder-channels/comparison/source/DeterminantBand.lean) I get an equivalence between a strict bound on a finite band and the existence of an integer precision and a matrix passing the rank and height tests.

In the [degree-24 compositum](../verification/cylinder-channels/comparison/source/RelativeUpperEmbedding.lean) both turn directions have the same local weight at every prime. One matrix can therefore serve both on that band. The [passage to Dottie grid records](../verification/cylinder-channels/comparison/source/DeterminantLayer.lean) uses the bound at all sufficiently late scales for each choice of scale parameters, the analytic Frobenius input and the result for the field below. [Dependency trace for the grid step](../verification/cylinder-channels/comparison/evidence/determinant_layer.json)

### One signed matrix at an exact precision

Can I choose the precision **before** I know which part of the band I’m going to use? Every prime visible at any allowed dilation satisfies $p\le B=m^2b^{102}$. I take $N=24(B!)^2$. Then $p^2$ divides $(B!)^2$, so [rounding up and rounding down give the same exponent](../verification/cylinder-channels/comparison/source/DeterminantPaintedExact.lean#L32). This is a large but [explicit choice for the whole scale](../verification/cylinder-channels/comparison/source/DeterminantScale.lean#L20).

For each retained prime I put $p^{N(p-1)/(2p^2)}$ in the right or left product, $R$ or $L$, according to its turn. Both products are odd. That gives me the [integer matrix](../verification/cylinder-channels/comparison/source/OrientedPrimeTable.lean#L20)

$$
M=\frac12\begin{pmatrix}R+L&L-R\\ L-R&R+L\end{pmatrix},
\qquad \det M=RL.
$$

The determinant tells me how much I spent. The matrix still tells me which way the prime turned. Modulo $p$ it kills $(1,-1)$ for a right turn and $(1,1)$ for a left turn. [Reading the two adjacent marks](../verification/cylinder-channels/comparison/source/PaintedOrientedCap.lean#L45)

Try $R=3^2$ and $L=5$. The first row is $(7,-2)$. Reverse the turns and it becomes $(7,2)$. Both determinants are $45$, but only the first row gives $9\mid x-y$ and $5\mid x+y$. [Run this finite example](../verification/cylinder-channels/comparison/orientation_example.py)

[My estimate](../verification/cylinder-channels/comparison/source/CylinderERH.lean#L42) gives one auxiliary prime $q$. For every choice of scale parameters, at every sufficiently late scale I can choose **one dilation for every painting** so that $\log\det M<N((\log q)/24+b/m)$. Equality fails the test. A [missed disk upstairs](../verification/cylinder-channels/comparison/source/PaintedTower.lean#L33), with the field below already checked, would force failure at every dilation on arbitrarily late scales. That is where the matrix enters the field proof.

### Which bands fit and how many clock steps they need

With $c=1/2$ I can fit a regular dilation band at every sufficiently large base for $J=1$ through $7$. At $J=8$ I cannot fit one at **any** integer base $b\ge2$. The [exact packing test](../verification/cylinder-channels/comparison/source/OrbitStrict.lean#L58) for $J>0$ and $c>0$ is $c<1$ and $c^2J<2$. At equality the square of the interval count would be a positive integer multiple of $(\log b)^2$. [That square of the logarithm is irrational](../verification/cylinder-channels/comparison/source/OrbitLog.lean#L114).

For the digit construction I can choose the [least admissible clock size](../verification/cylinder-channels/comparison/source/OrbitOptimal.lean#L74) at sufficiently late scales. Once the opening and closing times are fixed, they divide the clock into three spans. I round up the number of steps for each span separately. [Their sum is the minimum](../verification/cylinder-channels/comparison/source/OrbitGrid.lean#L156), at most two steps above $16000mB$.

[Working backward from the gain inequality](../verification/cylinder-channels/comparison/Gain.md), I can fix a ceiling from the field degree and band regularity before choosing the output width. A single admissible block at each sufficiently late scale suffices if its gain after the carry cost beats that ceiling. The positive gap can shrink with the scale.

### Which primes survive the inversion

The primes $101$ and $193$ are both $9\bmod23$. Frobenius at $101$ fixes all three roots of $X^3-X-1$. At $193$ it cycles them. I used the derivative labels to build two gcds at the integer cutoff $M$. Dividing out their common factors with $\mathrm{lcm}(1,\ldots,\lfloor M/2\rfloor)^2$ leaves the turn product $H_M$ and the completely split product $I_M$ in the shell. The signed sextic sum is $\log(H_M/I_M^2)$. A further ordered trace tells me which way the turn went. [Exact products and cutoff hypotheses](../validation/dottie-score/dedekind-mixed-theta/SexticExactTraceWindow.lean) · [Opposite directions at 47 and 71](../validation/dottie-score/dedekind-mixed-theta/SexticOppositeTrace.lean)

Adjoin a primitive twelfth root of unity and watch what happens to $59$. It splits completely in the sextic, then drops out of the split count because $12$ does not divide $58$. At $829$ I still count the prime because it splits in the sextic and $828=12\cdot69$. I packed the four residue classes and three permutation types into three quaternion sums. The rows of the resulting matrix are orthogonal. I can undo the sums and recover even the swaps whose signed weight was zero. [59 in Lean](../verification/stable-split-at-59/source/SplitAt59.lean) · [Matrix proof](../verification/cylinder-channels/source/CylinderTwelve.lean) · [All 65 primes at cutoff 853](#twelve-classes-from-three-quaternion-sums)

What if I give you the logarithmic derivative, powers and all? A prime that dropped out can reappear at its square. For example $101^2$ contributes $-16\log101$. I raised the residue and the permutation together, removed the doubles and triples, and restored their overlap at six. On the surviving exponents coprime to six, the mark equals the first mark. Classical Möbius inversion now kills every exponent above one. [Prime-square calculation](../docs/proofs/weil-wheel-and-prime-squares.md) · [Exact coefficient inversion](../verification/cylinder-channels/source/CylinderPrimePowerInversion.lean)

### Why the two cylinder volumes have to be joined

I made the cross-sectional areas of my two disk stacks equal to $\max(\pm S(x)/\sqrt{x},0)$ at $\log x$. That makes their smaller volume exactly the quantity in the sextic area criterion. Between the split primes $821$ and $829$ the smaller volume is zero. Between $829$ and $853$ it is zero again. Join the blocks and the smaller volume is **positive**. The surviving side changed at the join. For signed block differences $D_j$ the missing term is

~~~math
\frac12\left(\sum_j |D_j|-\left|\sum_j D_j\right|\right).
~~~

To bound the joined volume on $[X,Y]$ I read the primes in $[X/2,Y)$ in increasing order, omitting the ramified prime $23$. With steps $+1,0,-2$ for turns, swaps and identities, the smaller of the largest rise and largest fall bounds the joined volume after multiplication by $4(\log X+2)/\sqrt X$ on $[X,Y]$, $1<X\le Y$. I can also replace the prime phases by projections of recovered spire roots with an error independent of the far endpoint. [Join at 829](../validation/dottie-score/dedekind-mixed-theta/PrimeHornFlip829.lean#L127) · [Join formula](../validation/dottie-score/dedekind-mixed-theta/PrimeHornOutsideIn.lean#L25) · [Ordered bound](../validation/prime-cylinder/SexticCountExcursions.lean#L120) · [Mellin rotation and its error](#the-axial-trace-and-the-prime-cylinder-rotations)

For the class factor over $\mathbb Q(\sqrt{-23})$ I also used reflection to save work in finite counts. Once I have $L$ line zeros with multiplicity, a total below $L+2$ rules out an off-line pair. The [Lean count through absolute height 33](../verification/height33-class-count/DedekindDiscriminant23ThirtyThreeCount.lean) gives $46$. The [separate interval count through 37](../verification/sextic-reflected-count/README.md) gives $56$. The factor is squared in the sextic, so its contribution to the sextic count is doubled.

### What remains after I remove the identity

For a Galois number field $K/\mathbb Q$ write $G$ for its Galois group and $G'$ for the commutator subgroup. At a proposed zero $\rho$ with $1/2<\Re\rho<1$, sum the Frobenius residues $r_g(\rho)$ over $G'$. Its fixed field is the maximal abelian subfield. The abelian result supplied through Alpöge’s rational Dirichlet theorem makes this sum zero. Here’s the useful part. **Take the identity out** and I can read the multiplicity of the proposed zero.

~~~math
\sum_{g\in G',\ g\ne1} r_g(\rho)
=\frac{\mathrm{ord}_\rho\zeta_K}{[K:\mathbb Q]}.
~~~

The same expression has nonnegative real part on the real interval $(1/2,1)$. That lets me adapt OpenAI’s selection argument to just the nonidentity elements of $G'$. For each auxiliary prime the proposed zero forces a fixed surviving element and fixed parameters with excess on arbitrarily late scales. To contradict it I need **one** auxiliary prime for that field for which every such choice eventually has no excess. The threshold can depend on the element and parameters. [Residue identity](../verification/cylinder-channels/comparison/source/NonidentityResidues.lean) · [Positive selection](../verification/cylinder-channels/comparison/source/PositiveSelection.lean) · [Surviving element](../verification/cylinder-channels/comparison/source/NonidentitySelect.lean)

The arithmetic upper bound and geometric gain theorem come from [OpenAI’s comparison library](../verification/public-comparison/README.md). I use them in the [restricted comparison](../verification/cylinder-channels/comparison/source/CommutatorComparison.lean), then [descend from Galois fields containing the sextic and a primitive twelfth root](../verification/cylinder-channels/comparison/source/DerivedReceiver.lean). This gives the [supplied ERH statement](../verification/cylinder-channels/comparison/source/DerivedComparisonERH.lean). The restriction to the nonidentity elements, the multiplicity calculation and the adapted selector are how I connect those imported bounds to our field reduction. [Dependency trace](../verification/cylinder-channels/comparison/evidence/assembly.json) · [Empty-environment replay](../verification/cylinder-channels/comparison/evidence/fresh.log)

### Getting the prime estimates back on one window

I had three separate ways of asking the prime question. Could I choose the width once and use the **same starts** for the positive score area, the area from twice-square block means and the signed distant-pair integral? I averaged the distance cutoffs with triangular weights, tied the cutoff to the start, and used continuity and the Baire category theorem to keep one width on arbitrarily late windows. For rational Galois fields the simultaneous statement is equivalent to Dedekind RH. The width can be chosen in any prescribed open subinterval of $(0,1)$. [Cutoff selection](../verification/cylinder-channels/comparison/source/VaryingSelection.lean) · [Fixed widths](../verification/cylinder-channels/comparison/source/BaireWidths.lean) · [Both implications](../verification/cylinder-channels/comparison/source/FourRoutes.lean)

For the degree-24 field I added a fourth test using radicals of two powered differences. OpenAI’s abc result supplies the arithmetic input. I choose the window first, then take the power sufficiently large for that window. For the ordered cylinder I recovered the remaining four trace coordinates from subfield splitting contrasts. Alongside the eight Dirichlet coordinates this gives one sufficiently late threshold for all choices of places and all nonnegative integer separations at fixed admissible test parameters. These applications share the field result above. [Four tests and exact bounds](#one-window-for-three-prime-tests) · [Radical equivalence](../verification/cylinder-channels/comparison/source/PowerTogether.lean) · [Trace contrasts](../verification/cylinder-channels/comparison/source/TraceMarks.lean) · [All separations](../verification/cylinder-channels/comparison/source/TraceEvery.lean)

## Super Zeta

<a name="read-tetration"></a><a name="read-dottie-spire"></a><a name="from-the-original-meme-to-the-dottie-spire"></a>

### The reciprocal lift and Dottie spire

I take the reciprocal bases $a=e^L$ and $b=e^{-L}=1/a$, so one complex logarithm $L$ specifies both exponentiation stages. The ordered map $F_L(P,Q)=(e^{LQ},e^{-LP})$ retains the two phases and starts at $(P,Q)=(1,1)$. Two applications give separate scalar returns, with the two stages in opposite orders. At a fixed pair, write $U=LQ$ and $V=-LP$. The derivative of each scalar return is $UV$. [Reciprocal lift in Lean](../lean/SuperZeta/Reciprocal.lean#L18) · [Fixed-pair derivatives](../docs/proofs/reciprocal-constructions.md#user-content-read-dottie-spire) · [Baker and Rippon, *Iterating exponential functions with cyclic exponents* (1989)](https://doi.org/10.1017/S0305004100067852)

On the imaginary axis $L=iy$, the relation $Q=\overline P$ is preserved. One paired step acts on $P$ by Baker and Rippon's half-step $H_y(z)=\exp(iy\overline z)$. Its square is the holomorphic return $H_y^2(z)=\exp(iy\exp(-iyz))$. I keep the ordered pair when varying $L$ off the axis. [Baker and Rippon, *Towers of exponents and other composite maps* (1989), Theorem 8.1, equations (12)–(13), and the remark on p. 200](https://doi.org/10.1080/17476938908814364) · [Centerline specialization](../archive/2026-11-18-lean-foundations-v001/papers/dottie-spire/main.tex#L100)

On the positive imaginary $L$ axis, two fixed branches meet at $L_*=i e^{-\sin d}$, where $d$ is the real solution of $d=\cos d$ in $(0,\pi/2)$. The multiplier $UV$ is one there. I call the stack of period groups near this fold the Dottie spire. [Fold and curvature in Lean](../lean-ideal73/SuperZeta/Dottie.lean#L155) · [Period groups and Baker–Rippon's half-step](../docs/proofs/reciprocal-constructions.md#the-dottie-fold-and-the-marked-spire)

<a href="../docs/figures/proof-dottie-spire.png"><img src="../docs/figures/proof-dottie-spire.png" width="500" alt="Paired return periods in the complex L plane, with a magnified view of the Dottie fold at right"></a>

The horizontal and vertical axes are the real and imaginary parts of $L$. For each sampled $L$ I start at $(1,1)$. Blue marks a numerically detected fixed pair, the other period colors mark returns after 2 through 256 updates, and gray means no period was assigned in 8,000 updates. The right panel enlarges the dashed box. The white dot is the exact fold $L_*=i e^{-\sin d}\simeq0.509864i$. The marked orbit for the Mellin height is verified separately. [Figure and color key](../docs/proofs/reciprocal-constructions.md#fig-3) · [Plot coordinates](../tools/figures/proof-archived-figures.py#L113) · [Marked orbit replay](../verification/dottie-height/README.md)

[![Hybrid 4K Dottie Spire](../site/widgets/dottie-spire/refined-preview.png)](https://nuckyducky.github.io/Extended-Riemann-Hypothesis/widgets/dottie-spire/)

**[Explore the recovered bands](https://nuckyducky.github.io/Extended-Riemann-Hypothesis/widgets/dottie-spire/)** · [Lean and interval checks](../verification/dottie-returns/README.md)

The newer atlas uses one sampled parameter at each location. Two pairs of directed returns, $(46,84)$ and $(92,84)$, give the same period of $1,932$ while the two-step scalar periods change from $(42,23)$ to $(42,46)$. The unordered scalar periods survive a change of phase. The original figure above retains its own sampling convention.

### Ordered exponential stages

A sign word is a finite list $(\varepsilon_1,\ldots,\varepsilon_n)$ with each $`\varepsilon_j\in\{-1,+1\}`$. Stage $j$ acts by $z\mapsto\exp(\varepsilon_j Lz)$, with bases $e^L$ and $e^{-L}$. I apply the stages in chronological order, starting with $\varepsilon_1$. Two updates of $F_L$ give the word $(-,+)$ on $P$ and $(+,-)$ on $Q$. [Sign words and two paired updates in Lean](../stable-ports/lean/SuperZeta/SignWords.lean#L13)

In the animation $L=\log 2$ and $z_0=1$. The word $(-,+)$ gives $1\to1/2\to\sqrt{2}$, and $(+,-)$ gives $1\to2\to1/4$. [Exact endpoint calculation](../docs/proofs/chronological-order.md) · [Animation source](../tools/figures/quartic-figures.py#L50)

<a href="../docs/figures/quartic-sign-orders.gif"><img src="../docs/figures/quartic-sign-orders.gif" width="500" alt="Animated paths from 1 through 2 to one quarter and from 1 through one half to the square root of two"></a>

For real $L>0$, the endpoint reached from $1$ determines the sign word. At $L=m\pi i$ with $m\in\mathbb Z$, Lean proves that the first two derivatives at $1$ determine the composed map. For fixed $m\ne0$, they also determine the sign word. [Real endpoint recovery](../stable-ports/lean/SuperZeta/SignWords.lean#L304) · [Map recovery](../stable-ports/lean/SuperZeta/CapRecovery/HiddenLift.lean#L227) · [Word recovery at integral lifts](../stable-ports/lean/SuperZeta/CapRecovery/HiddenLift.lean#L183)

<a name="read-super-zeta"></a>

### Ordinary zeta and the Super Zeta spectrum

Imposing $UV=1$ on a complex fixed pair gives $u=\pm\cos u$ for $u=(U-V)/(2i)$. I define $\mathcal Z(s;1)$ from the inverse powers $(u^2)^{-s}$ of the classified squared roots. The original Mellin argument identifies the sum on $1/2<\Re s<1$. I can now [sum the inverse powers on the whole half-plane](../verification/cylinder-channels/comparison/source/OddConvergence.lean#L83) $\Re s>1/2$, and [that is the exact range of summability](../verification/cylinder-channels/comparison/source/OddBoundary.lean#L52). [Multiplier-one equations](../lean-ideal73/SuperZeta/Quartet.lean#L60) · [Determinant and root sum](../lean-ideal73/SuperZeta/UnitSpectrum.lean#L26)

~~~math
\mathcal Z(s;1) = 2\pi^{-2s}(2^{2s}-1)\zeta(2s)+J(s;1).
~~~

On the negative integration ray the coupled determinant is $\cosh^2\sqrt t+t$. I factor out $\cosh^2\sqrt t$. Its reference spectrum counts each $[\pi(n+1/2)]^2$ twice, giving the sum over odd integers in the first term. The logarithm of the remaining factor is $\log(1+t/\cosh^2\sqrt t)$. For $\Re s<1$ its Mellin integral is

~~~math
J(s;1)=\frac{s\sin(\pi s)}{\pi}\int_0^\infty
t^{-s-1}\log\!\left(1+\frac{t}{\cosh^2\sqrt t}\right)\,dt .
~~~

What happens at the first positive half-integer? At $s=1/2$, the ordinary zeta input is $2s=1$. The pole of $\zeta(2s)$ contributes $1/(2(s-1/2))$ and its prefactor there is $2/\pi$. The residue is $1/\pi$ for both $\mathcal Z(s;1)$ and $\mathcal Z(s;1)-J(s;1)$ because $J$ is entire. [Residue at one half](../lean/SuperZeta/Reference.lean#L209) · [Full and corrected readings](../verification/cylinder-channels/comparison/source/OddHalf.lean)

Can I get $1/\pi$ just by adding up reciprocals of roots? At $1/2$ the full sum diverges. I add the reciprocals of the first-quadrant roots and their conjugates at levels $N+1$ through $2N$ and divide by $2\log 2$. That tends to $1/\pi$. If I keep the whole prefix through level $N$, including the reciprocal of the real root, and subtract $(2/\pi)\log(\pi N)$, I get the constant term of the full Laurent expansion in the limit. Subtracting $J(1/2;1)$ gives me the corrected constant term. That term and the residue together recover Euler’s constant $\gamma$. [Band and prefix](../verification/cylinder-channels/comparison/source/OddCutoff.lean#L68) · [Recovering Euler’s constant](../verification/cylinder-channels/comparison/source/OddFinitePart.lean) · [Try 4,096 levels](../docs/proofs/using-the-techniques.md#reading-the-pole-from-the-roots)

Both terms follow from the same determinant. The integral continues to an entire function. For example, $J(1;1)=1$, and at $s=2$ the full spectrum is $10/3$, of which $J(2;1)=3$ and the reference contributes $1/3$. [Determinant identity](../lean-ideal73/SuperZeta/Reference.lean#L109-L122) · [Mellin integral](../lean-ideal73/SuperZeta/Reference.lean#L174-L187) · [Entire continuation and integer values](../lean-ideal73/SuperZeta/MellinContinuation.lean#L213-L235) · [Calculation at two](../docs/proofs/gaussian-ideals-and-super-zeta.md#L44)

I can also get $J$ from the roots on the quarter line. At each level I subtract the two cosine reference terms from the conjugate pair **before** summing. With the real Dottie term included once, this [series for the correction](../verification/cylinder-channels/comparison/source/OddRelative.lean#L83) converges to $J(s;1)$ for every $\Re s>0$, including $s=1/4+it$. [The pairing formula](../docs/proofs/using-the-techniques.md#reading-the-pole-from-the-roots)

Using the integer endpoint of each level gives me a [second series that converges past zero](#two-reference-grids-for-the-same-roots). Its derivative there yields [a product for the missing real root](#the-dottie-number-from-the-nonreal-pairs). Once I have the first two integer moments, I can [recover that root and the scale of a shuffled spectrum](#what-survives-a-shuffle-and-a-complex-multiplier).

In $0<\Re s<1/2$, ordinary zeta vanishes at $2s$ precisely when the full spectrum equals $J(s;1)$. The order to which the two functions agree is the multiplicity of that zero. The root-sum proof starts with the classified Dottie roots. [Root-sum reconstruction](../lean-ideal73/SuperZeta/DeterminantProduct.lean#L94-L103) · [Equality and order of contact](../lean-ideal73/SuperZeta/UnitSpectrum.lean#L56-L74)

The finite samples at odd half-integers start at $3/2$. Write the difference as $C(s)=\mathcal Z(s;1)-J(s;1)$. At $3/2,5/2,7/2$ I get $14\zeta(3)/\pi^3$, $62\zeta(5)/\pi^5$ and $254\zeta(7)/\pi^7$. With $r=1/\pi$ from the pole I can recover $\zeta(3)=C(3/2)/(14r^3)\simeq1.2020569032$. [Try the odd sum](../docs/proofs/using-the-techniques.md#what-to-subtract-from-super-zeta). The [sample identities](../verification/cylinder-channels/comparison/source/OddCorrected.lean) give the exact normalizations.

I use [OpenAI’s joint theorem for $\pi$ and the odd zeta values](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L13-L17) in [`half_spectrum`](../verification/cylinder-channels/comparison/source/OddHoffman.lean#L65). The residue and **all** these differences are algebraically independent over the algebraic numbers. I can also keep the residue and choose either $\mathcal Z(s;1)$ or $J(s;1)$ at each $s=3/2,5/2,\ldots$ so that the entire chosen family stays algebraically independent. The side can vary. [How the choices fit together](../docs/proofs/using-the-techniques.md#choosing-one-sum-at-each-half-integer) · [Lean replay of the theorem and its dependencies](../verification/cylinder-channels/comparison/evidence/fresh-half.json)

Lean checks $J(\sigma;1)>0$ for real $0<\sigma<1$. In the band $7/32\le\Re s\le9/32$, $\Im s\ge100$, let $u_1$ be the first upper quartet root. The bound $|J(s;1)/u_1^{-2s}-1|<1/64$ proves that $J$ is nonzero there. In this band the ordinary zero test is equivalently $\mathcal Z(s;1)/J(s;1)=1$. [Real positivity](../lean/SuperZeta/CorrectionKernel.lean#L42) · [High-band estimate and quotient](../lean/SuperZeta/CorrectionHighBand.lean#L54) · [Interaction term, Lean audit, and numerical enclosures](../docs/proofs/mellin-interaction.md)

### Recovering the spire roots from the Mellin function

I started with the roots of $u=\pm\cos u$ to construct Super Zeta. The unit-coupling Mellin function $J(s;1)$ lets me work backwards. Write $u_1,u_2,\ldots$ for the roots in the first quadrant in order of increasing imaginary part, and put $s_T=1/4+iT$. Subtract $u_1^{-2s_T}$ from $J(s_T;1)$. As $T$ increases, the remainder divided by $u_2^{-2s_T}$ tends to one. After any finite number of subtractions the same statement holds for the next root. The angle between successive roots determines the rate. [Relative error bound and limit](../stable-ports/lean/SuperZeta/MellinRootPeeling.lean#L371)

I can also recover the root itself. For the remainder $f$ I form $R(h)=\lim_{T\to\infty}f(T+h)/f(T)$. I vary $h$ and recover the root as $\exp(R'(0)/(-2i))$. Lean proves that starting with $J$ alone and subtracting each recovered root’s contribution returns the actual root at every finite rank. On the positive real axis a separate estimate recovers the real root $d=\cos d$ that determines the spire’s fold. [Recursive recovery in Lean](../stable-ports/lean/SuperZeta/MellinRootPeeling.lean#L443) · [Real fold enclosure](../stable-ports/lean/SuperZeta/MellinDottieRecovery.lean#L294)

The prime cylinder can be read at the corresponding input $w=2s_T$. At $T=0$ its integral is the positive volume less the negative volume. Changing $T$ rotates each signed contribution according to its position on the log-prime axis. The interactive comparison lets me vary the prime cutoff and the spectral height independently. [Prime-cylinder transform](../stable-ports/lean/SuperZeta/PrimeCylinderMellin.lean#L42) · [Derivation, numerical example, and replay commands](../docs/proofs/mellin-root-peeling.md) · [Download the offline cylinder and root traces](https://raw.githubusercontent.com/NuckyDucky/Extended-Riemann-Hypothesis/main/docs/figures/mellin-roots-prime-cylinder.html)

<a href="../docs/figures/mellin-roots-prime-cylinder.png"><img src="../docs/figures/mellin-roots-prime-cylinder.png" width="560" alt="At left, the sextic prime cylinder between 101 and 167. At right, the measured first Mellin remainder divided by the first root term follows the curve predicted by the second spire root."></a>

### The axial trace and the prime-cylinder rotations

The dashed curve on the cylinder records how far each triangle corner travels along the prime rail. I call it the **axial trace**. On the segment from 821 to 853, B stays on the hinge during both transpositions. At the 827 swap A moves ahead of the center. At the 839 swap C takes A's place and moves just as far ahead, over four times the cutoff distance. The signed box weight changes sign just after 829, while all three axial offsets are zero. [Exact trace and prime events](../validation/prime-cylinder/CylinderAxialTrace.lean) · [Download the interactive trace](https://raw.githubusercontent.com/NuckyDucky/Extended-Riemann-Hypothesis/main/docs/figures/axial-trace.html)

I can also hold the prime cutoff fixed and raise the Mellin input $s$ by $ih$, with $w=2s$. I select a spire root for each prime and project its rotation onto the prime's own phase. If the first cutoff is $X\ge4\pi$, this changes the cylinder's smaller signed volume by at most $32\pi|h|(\log X+2)/\sqrt X$, however far the window extends. An off-line zero of the discriminant $-23$ sextic would force a measurable consequence. For every fixed $h$, some $0<\kappa<1/2$ would make that volume exceed $X^\kappa$ on every sufficiently late window $[X,X^{1+\delta}]$, for each fixed $\delta>0$. [How the volumes are measured](../docs/proofs/axial-trace-and-mellin-rotation.md) · [Recovered-root bound](../lean/SuperZeta/MellinCylinderShell.lean) · [Sextic theorem](../verification/stable-sextic-root-window/source/SexticRootWindowTerminal.lean#L24) · [Kernel replay](../verification/stable-sextic-root-window/fresh-windows-replay.json)

<a name="the-dottie-spire-and-the-measuring-height"></a>

### Measuring circles and the Super Zeta address

For any supplied $T\ge203$, I use a right measuring circle of radius $31/2048$ centered at $33/64+i(T-1/512)$. The left circle is its image under $w\mapsto 1-\overline w$. On $15/64\le\Re s\le17/64$ and $\Im s\ge101$, the continued root sum is injective. The chart takes $w$ to $\mathcal Z(w/2;1)$ and its inverse recovers $w$ from that value. Both measuring circles lie in the chart's domain in the $w$ coordinate. [Circle at a supplied height](../verification/quartic-kernel/source/QuarticCrossAnalysis.lean#L43) · [Injectivity](../lean-ideal73/SuperZeta/QuarterLine/QuarterOriginalUnivalent.lean#L73) · [Chart and inverse](../lean-ideal73/SuperZeta/QuarterLine/QuarticTurn.lean#L63) · [Circle replay and axiom output](../verification/stable-quartic-archive/FinalExpected.log#L77-L99)

Fix the vertical coordinate $y$ in the $L$-plane. The flank coordinate $x>0$ is the horizontal distance from the imaginary axis. Moving that distance to either side of the midpoint $L_0=iy$ gives the marked parameters $L_\pm=\pm x+iy$. For the marked height I use $x=4.749479070945369\times10^{-8}$ and $y=0.509892982511772$. Each scalar return has primitive period 320 in the orbit replay. Lean shows that the paired map then has primitive period 640, so it first returns after 640 steps. For the 320 occurrences of one stage, the log of the derivative-scale ratio between either flank and the midpoint is $\Delta=160\log(1+(x/y)^2)$. [Flank witnesses and derivative ratio](../archive/2026-11-17-dottie-grid-match-v001/README.md#nomination-before-forecasting) · [Period theorem](../lean-ideal73/DottieMarkedHeight.lean#L27)

The tangent winding on each flank has magnitude one in the interval replay. I set the Mellin phase $e^{iT\Delta}$ to make its first positive full turn. This gives the marked height used below. [Orbit and winding replay](../verification/dottie-height/README.md) · [Height definition in Lean](../lean-ideal73/DottieHeightTransport.lean#L13)

~~~math
T_D=\frac{2\pi}{160\log(1+(x/y)^2)}
    \simeq 4{,}526{,}119{,}322{,}477.945393.
~~~

For every $T$ with $|T-T_D|\le10^8$, Lean recovers the unique positive flank coordinate $x=y\sqrt{\exp(2\pi/(160T))-1}$. It lies within $10^{-12}$ of the archived value above. The corresponding right disk contains the input $w$ when $T=\Im w+1/512$ and $1/2048\le\Re w-1/2\le63/2048$. The separate interval replay checks the period and winding on both flanks. [Height inverse](../lean-ideal73/DottieHeightTransport.lean#L15) · [Disk coverage](../lean-ideal73/DottieMarkedHeight.lean#L115) · [Lean replay and axiom output](../verification/dottie-height/dottie-dyadic-rings-audit.txt#L5-L27) · [Orbit replay](../verification/dottie-height/README.md)

<a href="../docs/figures/proof-riemann-windows.png"><img src="../docs/figures/proof-riemann-windows.png" width="500" alt="Three ordinary zeta height windows centered at the marked height and its first two multiples, with two, five, and four critical-line zeros"></a>

In the three ordinary-zeta windows centered at $kT_D$ for $k=1,2,3$, the interval counts give two, five, and four zeros respectively, all simple and on the critical line. Each row plots $t-kT_D$, where $t=\Im w$. Each marker is the midpoint of a zero bracket. [Intervals and counts](../docs/proofs/reciprocal-constructions.md#eleven-simple-critical-line-zeros-in-the-three-height-windows) · [FLINT interval output](../archive/2026-11-20-liu-angular-velocity-v002/windows.json)

Baiying Liu's Theorem 1.1 gives the all-height bound $`1-B_*\le\Re w\le B_*`$ for nontrivial ordinary-zeta zeros, with $B_*\simeq0.8733458561067186$. I use it to bound the angular speed of zeros in the symmetrized Hurwitz reading, using the equation of motion of Ross C. McPhedran, Lindsay C. Botten, and Nicolae-Alexandru P. Nicorovici. Lean checks the endpoint polynomial and the transfer from the corresponding rational Dirichlet bound. Joseph Bebel's separate replay certifies that Dirichlet input at the exact endpoint. [Liu, Theorem 1.1](https://hexagonmath.org/pdf/2611.00421v1#page=2) · [Equation of motion, equations (3.1) and (3.4)](https://doi.org/10.1098/rspa.2006.1763) · [Angular comparison](../archive/2026-11-20-liu-angular-velocity-v002/README.md) · [Lean polynomial](../stable-ports/lean/SuperZeta/Oriented/LiuEndpointTransfer.lean#L63) · [Lean transfer](../stable-ports/lean/SuperZeta/Oriented/LiuEndpointTransfer.lean#L166) · [Bebel's verified submission](https://github.com/GTimG/QuasiRiemannTracker/pull/143)

For the separate counting route, [`spectral_matches_on_line_of_cofinal_counts`](../verification/quartic-kernel/source/QuarticHeightAssembly.lean#L53) takes arbitrarily high checkpoints, a finite set covering every ordinary strip zero through each absolute height, and equality between each set’s total count and its on-line count. It puts all spectral matches in the pulled-back strip on $\Re s=1/4$. [Matching source replay](../verification/stable-quartic-archive/FinalExpected.log#L47-L54)

### Signed bounds on a disk

If a function $H$ is holomorphic on the closed measuring disk and $\Im H\le-m$ everywhere on its boundary for $m>0$, the imaginary part stays strictly negative inside. Lean uses this to rule out a zero of $H$ throughout the disk. [Signed boundary theorem](../verification/stable-weighted-dottie-scope/source/DedekindWeightedDottieSamples.lean#L11)

For the Gaussian quartic below, let $a(w)$ be the completed Gaussian Hecke reading. Choose a height $T\ge203$, a positive normalization $\kappa$, and a positive reference $S_0$. On the right measuring circle at $T$, split $a(w)/\kappa=P(w)+R(w)$ into a retained part and a remainder. The bounds use the distance to the critical line, $x_w=\Re w-1/2$. [Variable-height boundary theorem](../lean-ideal73/ArchivedQuarticZeroTransport.lean#L110) · [Normalization at the marked height](../lean-ideal73/ArchivedDottieRing.lean#L33)

~~~math
\Im P(w)\le -190x_w S_0,\qquad
\Im R(w)\le 189x_w S_0.
~~~

If both bounds hold around that circle, then $x_w\ge1/2048$ gives the full normalized reading an imaginary part at most $-S_0/2048$. Multiplying by $\kappa$ puts those inequalities in the variable-height Lean theorem. It carries the sign through the disk and reverses it at $1-\overline w$. The two disks are zero-free for the Gaussian Hecke factor at any supplied height where these boundary bounds hold. [Disk bound and reflection](../lean-ideal73/ArchivedQuarticZeroTransport.lean#L99)

<a href="../docs/figures/gaussian-reflected-circles.png"><img src="../docs/figures/gaussian-reflected-circles.png" width="500" alt="The archived right measuring circle and its reflection at height T D minus one over 512"></a>

The archived instance uses $T=T_D$. Its annuli have inner radius $15/1024$ and outer radius $31/2048$, with the same centers as the measuring disks. [Marked rings](../lean-ideal73/ArchivedDottieRing.lean#L14) · [Same-input signed test](../lean-ideal73/ArchivedQuarticSpectralAddress.lean#L80)

<a name="read-quartic"></a>

## Gaussian quartic and Dedekind zeta

I take $E=\mathbb Q(i,\sqrt{-5045155+1027708i})$ from a Gaussian quadratic factor of my original quartic. It has degree four over $\mathbb Q$ and degree two over $\mathbb Q(i)$. Its ideal norms give the coefficients of $\zeta_E$. How the prime ideals of $\mathbb Q(i)$ split in $E$ fixes the quadratic character of the Gaussian Hecke factor $L_{\rm G}$ and therefore its Euler factors. This identifies which Dedekind zeta the Gaussian certificate addresses. [Quartic construction and ideal counts](../docs/proofs/gaussian-ideals-and-super-zeta.md) · [Field degrees](../lean-ideal73/RelativeQuartic.lean#L141) · [Local Euler factors](../lean-ideal73/QuarticArchivedEuler.lean#L122)

Lean identifies $\zeta_E(w)=\zeta(w)\beta(w)L_{\rm G}(w)$ away from $w=1$, where $\beta$ is Dirichlet beta. The completion $a(w)$ of $L_{\rm G}(w)$ has the same zeros for $\Re w>0$. The completed functional equation uses Peter W. Murphy's Lean proof that the root number of a real primitive Dirichlet character is $+1$. [Field and ideal coefficients](../docs/proofs/gaussian-field-target.md) · [Murphy's theorem](https://github.com/DrMurphyIsIn/real-dirichlet-dbn-lean/blob/b0a613a65bfafb30774c6fe7ef05934720644b23/lean/gauss/GaussSign.lean#L283) · [Quartic Gauss sign and continuation in Lean](../lean-ideal73/QuarticConductorSign.lean#L34) · [Quartic output](../verification/dottie-quartic/quartic-contour-replay.txt#L247-L254)

### Quaternion painting

I use the chart to follow a candidate quartic zero at its original $w$. If the ordinary zeta and beta factors are nonzero there, the remaining zero test is the completed Gaussian reading $a(w)$. I put that reading in one quaternion slot and attach a complex mark to the same input in the other. The inverse chart gives back $w$, and the two ordered comparisons below recover both the Gaussian reading and the mark. [Same-input zero test](../lean-ideal73/ArchivedQuarticSpectralAddress.lean#L55) · [Reading and left multiplication in the chart](../lean-ideal73/SuperZeta/QuarterLine/QuarticTurn.lean#L83)

For spectral input $s=w/2$, let $b(w)$ be the averaged Dirichlet reading and $\eta(w)$ the complex mark. I set $Q_\eta(w)=a(w)+(b(w)+\eta(w))j$. If $\eta=u+iv$, the change is $uj+vk$, in the $j,k$ coordinates. [Dirichlet reading](../lean-ideal73/ArchivedQuarticTotal.lean#L27) · [Painted reading](../lean-ideal73/ArchivedQuarticOrders.lean#L88)

For the two orders of $j,k$, set $D(Q)=jQk-kQj$. This difference lies in the complex $1,i$ plane. Left multiplication by $j$ exchanges the two complex slots with conjugation and takes $a+bj$ to $-\overline b+\overline a j$. [Ordered difference](../lean-ideal73/ArchivedQuarticOrders.lean#L10) · [Left multiplication by j](../lean-ideal73/SuperZeta/QuarterLine/QuarticTurn.lean#L10)

~~~math
D(Q_\eta)=2i\,\overline{a(w)},\qquad
D(jQ_\eta)=-2i\bigl(b(w)+\eta(w)\bigr).
~~~

The first difference recovers $a(w)=i\overline{D(Q_\eta)}/2$. The second recovers the tag as $\eta(w)=iD(jQ_\eta)/2-b(w)$. The $i,j$ comparison gives $iQ_\eta j-jQ_\eta i=2\Im(b(w)+\eta(w))+2\Re a(w)k$. [Gaussian recovery](../lean-ideal73/ArchivedQuarticOrders.lean#L43) · [Two-slot readout](../lean-ideal73/SuperZeta/QuarterLine/QuarticTurn.lean#L10) · [i,j comparison](../verification/quartic-kernel/source/QuarticCrossAnalysis.lean#L11) · [Paint and recovery axiom output](../verification/dottie-quartic/quartic-contour-replay.txt#L294-L298)

Lean gives $\zeta_E(w)=0$ exactly when $\mathcal Z(w/2;1)=J(w/2;1)$, $\beta(w)=0$, or $D(Q_\eta)=0$. The signed boundary bounds give $D(Q_\eta)\ne0$ on the chosen right disk and on its reflection, shrinking the region where I still need to search for Gaussian zeros. The ordinary and beta nonvanishing inputs then give the field exclusion at that $w$. [Three zero tests](../lean-ideal73/ArchivedQuarticSpectralAddress.lean#L55) · [Disk and reflection](../lean-ideal73/ArchivedQuarticZeroTransport.lean#L110) · [Field exclusion](../validation/dottie-score/DottieProductionField.lean#L13)

### Gaussian certificates

For $w=\tfrac12+x+it$ with $|x|\le1/20$ and $|t|\le27/100$, the kernel certificate proves that the imaginary part of the completed reading is $xtS(x,t)$ with $S(x,t)>400{,}000$. It also proves that every zero of the completed reading in this rectangle has $\Re w=1/2$. [Exact kernel statements](../verification/quartic-kernel/source/QuarticVerifiedKernel.lean#L18) · [Replay commands](../verification/quartic-kernel/README.md#run-the-replay) · [Kernel certificate output](../verification/stable-quartic-archive/FinalExpected.log#L10-L21)

At $T_D$ I group the weighted Gaussian ideal terms by norm. The retained sum $P$ uses an initial range of norms, three later intervals, and a separately bounded tail of very large norms. The other terms give the remainder $R$. The reference $S_0$ is the magnitude of a finite reference sum on the critical line at the circle's center height, $T_D-1/512$. [Norm partition and reference](../lean-ideal73/ArchivedDottieTailPartition.lean#L119) · [Retained norm ranges](../lean-ideal73/ArchivedDottieTailPartition.lean#L15) · [Band replays](../verification/dottie-quartic/README.md)

The signed test takes enclosures for the Taylor coefficients of the prefix and reference sum. With these inputs and the checked band sums, Lean proves $\Im P\le-190x_w S_0$. It takes an upper bound $188.889x_w S_0$ on the imaginary part of the first unsmoothed omitted block plus the remaining smoothed terms through norm $8\times10^{24}$. Lean bounds the smoothing correction and the rest of the omitted tail separately, bringing the allowance for $\Im R$ to $189x_w S_0$. With $\zeta(w)$ and $\beta(w)$ nonzero at the trial point, the theorem excludes a zero of the quartic zeta in the right ring. [Exact numerical and cofactor premises](../validation/dottie-score/DottieProductionField.lean#L13) · [Omitted-sum budget](../validation/dottie-score/DottieProductionReferenceTight.lean#L90) · [Axiom audit](../validation/dottie-score/DottieProductionField.audit.txt)

### From prime windows to the quarter line

Lee Crossley's ramp is $G(x)=\sum_{n\le x}\Lambda(n)(x/n-1)-x\log x+(1+\gamma)x$, with von Mangoldt weights $\Lambda(n)$ and Euler's constant $\gamma$. For $1/2<\theta<1$, the Landau argument excludes ordinary-zeta zeros with $\Re w>\theta$ if $G(x)\le x^\theta$ throughout arbitrarily late windows $[Y,Y^{3/2}]$. With $X=x^2$, the condition becomes $G(\sqrt X)\le X^{\theta/2}$ throughout $[Y^2,(Y^2)^{3/2}]$. [Crossley's theorem 1.2 and remark 3.6](https://doi.org/10.5281/zenodo.24466908) · [Lean windows and ordinary-zeta theorem](https://github.com/leecrossley/crossley-criteria-riemann-hypothesis/blob/5fdcf17aef81eed22eded82acc29519ae4ff92c7/theta-window/ConvertedThetaWindows.lean#L10) · [Lean replay](https://github.com/leecrossley/crossley-criteria-riemann-hypothesis/blob/5fdcf17aef81eed22eded82acc29519ae4ff92c7/theta-window/README.md)

For a signed prefix $R$, Crossley's compact filter is $K(x)=-R(x)+3R(x/2)-2R(x/4)$. With $\widehat R(X)=R(\sqrt X)$, the shifts become $X/4$ and $X/16$. The same substitution sends the continued Mellin transform $\Phi(w)$ to $2\Phi(2s)$ and keeps the residue of a simple pole as its input moves from $w$ to $s=w/2$. [Crossley's compact filter](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/50) · [Window, transform, and residue in Lean](../lean-ideal73/CrossleyQuarterWindow.lean)

The quartic's dyadic sum uses rational primes $p$ in $x/2\le p<x$. Beyond the conductor cutoff, the Frobenius label of $p$ in the Galois closure determines its weight. The nonidentity central label gives $+2\log p$, the identity gives $-2\log p$, and the other labels give zero. Thus the sum measures the signed difference between the two central classes. [Prime weights and Frobenius labels](../validation/alpoge-super-zeta/gaussian-prime-windows/GaussianDyadicFrobeniusWindow.lean#L65)

A prime $p$ contributes while $p<x\le2p$. Squaring the sum produces one term for each pair $p,q$, with the product of their signed weights times an integral over the interval where both are active. In the log cutoff $u=\log x$, the integral uses weight $e^{-2\theta u}$. Lean bounds the pairs with $p=q$ and the short overlaps where $2p-\lfloor\sqrt p\rfloor\le q<2p$. The remaining sum $I_\theta(U,V)$ uses $p<q<2p-\lfloor\sqrt p\rfloor$ on the log-cutoff interval $[U,V]$. [Exact pair expansion](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/e3df6a1ac399a60080fef591a11c36d143b8cbeb/validation/alpoge-super-zeta/gaussian-prime-windows/GaussianDyadicPairMoment.lean) · [Diagonal and short overlaps](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/e3df6a1ac399a60080fef591a11c36d143b8cbeb/validation/alpoge-super-zeta/gaussian-prime-windows/GaussianDyadicPairBounds.lean)

For $1/2<\theta<1$, the criterion takes the rational Dirichlet critical-line result and some $\delta>0$ such that for every $\eta>0$, the bound $I_\theta(U,(1+\delta)U)\le e^{\eta U}$ holds for arbitrarily large $U$. Lean then puts the quartic's nontrivial zeros in $1-\theta\le\Re w\le\theta$. [Exact criterion](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/e3df6a1ac399a60080fef591a11c36d143b8cbeb/validation/alpoge-super-zeta/gaussian-prime-windows/GaussianDyadicPairCriterion.lean) · [Build and axioms](../verification/stable-gaussian-pair-criterion/printed-axioms.log#L463-L466)

For a separate norm-window bound, I use Liu's later mixed-moment theorem for the Dedekind zeta of the quartic's splitting field. Applying the effective Chebotarev estimate of Christopher Frei, Efthymios Sofos, and Martin Widmer to the two central classes gives the written prime-prefix bound for each $\theta>\theta_G\simeq0.873332637445905$. Lean takes the prefix and reciprocal-center estimates as inputs and transfers them to the retained norm sum. [Liu, Theorem 7.33](https://hexagonmath.org/pdf/2611.00741v1#page=66) · [Frei, Sofos, and Widmer, Theorem 1.1](https://arxiv.org/html/2610.18491v2#S1.Thmtheorem1) · [Written derivation](../validation/alpoge-super-zeta/gaussian-prime-windows/gaussian-norm-power-bound.md) · [Exact Lean inputs](../validation/alpoge-super-zeta/gaussian-prime-windows/ArchivedGaussianNormPowerBound.lean#L105) · [Lean output](../validation/alpoge-super-zeta/gaussian-prime-windows/gaussian-norm-power-audit.txt#L17)

## Quaternion primes

I use *quaternion prime* here for a quaternion with integer coefficients whose reduced norm is a rational prime. Lean proves that these elements are irreducible in the integral quaternion ring. The two Gaussian factors $P_\pm=3\pm8j$ of $73$ have reduced norm $73$. Either $q=i+k$ of norm $2$ or $q=i+2k$ of norm $5$ reversibly swaps their powers $P_+^m$ and $P_-^m$ for every $m\ge1$. The two places remain distinct even at odd $m$, where their signed contributions to the Gaussian Hecke factor cancel. [Prime-norm irreducibility and factorization at 73](../validation/quaternion-place-paths/QuaternionPlaceMatrices.lean#L100) · [Distinct places and odd coefficient cancellation](../validation/quaternion-place-paths/QuaternionPrimePowerPaths.lean#L75)

### Quaternion place swaps at 73

Lean checks that both choices of $q$ satisfy

$$
P_+^m q=qP_-^m \qquad (m\ge 1).
$$

In the rational quaternion algebra, $x\mapsto q^{-1}xq$ exchanges the paths at the same $m$. Since $q^2$ is the scalar $-2$ or $-5$, applying the map twice restores each place. Multiplying by $P_\pm$ takes $P_\pm^m$ to $P_\pm^{m+1}$ on the same path, and squaring sends $m$ to $2m$. At $m=1$ the exchange is an example of metacommutation of Hurwitz primes. [Swap at every exponent](../validation/quaternion-place-paths/QuaternionPlaceMatrices.lean#L72) · [Norm-2 and norm-5 calculations](../validation/quaternion-place-paths/QuaternionDottieSwap.lean#L16) · [Henry Cohn and Abhinav Kumar, *Metacommutation of Hurwitz primes* (2015)](https://doi.org/10.1090/S0002-9939-2014-12358-6)

I represent the quaternions by $2\times2$ matrices over $\mathbb Z/73^r\mathbb Z$. On the Gaussian plane each diagonal entry reads one place, and the entries agree under reduction from $73^{r+1}$ to $73^r$. Modulo $73$, the two powers have diagonals $(0,6^m)$ and $(6^m,0)$ with $6^m\ne0$. The matrix for $q$ has determinant $2$ or $5$, so it is invertible at every depth. [Matrix representation and inverse](../validation/quaternion-place-paths/QuaternionPlaceMatrices.lean#L18) · [Matrix determinant](../validation/quaternion-place-paths/QuaternionPlaceMatrices.lean#L58) · [Compatible lifts](../validation/quaternion-place-paths/QuaternionPlaceLifts.lean#L90) · [The two powers modulo 73](../validation/quaternion-place-paths/QuaternionPrimePowerPaths.lean#L33)

In the Gaussian Hecke factor $L_{\rm G}$ of this quartic, the two places contribute $(-1)^m$ and $1$ to the coefficient of $73^{-mw}$ in $-L_{\rm G}'(w)/L_{\rm G}(w)$, before the common factor $\log 73$. At odd $m$, the ordered contributions are $(-1,1)$ and their sum is zero. [Quartic residues and ordered coefficients](../validation/quaternion-place-paths/QuaternionPrimePowerPaths.lean#L62)

To compare with the Dottie lift, I set $a=P_+/\sqrt{73}$ and $b=P_-/\sqrt{73}=a^{-1}=\bar a$ in the $1,j$ plane. The first reciprocal step at $L_0=\log a$ takes $(1,1)$ to $(a,b)$, with $L_0$ purely imaginary. Two reciprocal steps act on the two coordinates by $R_L$ and $R_{-L}$. On the imaginary parameter axis, the same quaternion conjugation takes $R_L(z)=e^{L e^{-Lz}}$ to $R_{-L}(\bar z)=e^{-L e^{L\bar z}}$, exchanging the order of the two exponential stages. Lean gives $F_L(a,b)\ne(a^2,b^2)$ for every $L\in\mathbb C$. [The two scalar returns](../lean/SuperZeta/Reciprocal.lean#L24) · [Dottie return and sign exchange](../validation/quaternion-place-paths/QuaternionDottieSwap.lean#L61) · [First reciprocal step](../validation/quaternion-place-paths/QuaternionDottieSwap.lean#L102) · [Squaring test](../validation/quaternion-place-paths/QuaternionDottieSwap.lean#L115)

The quaternion ring also gives a factorization at $3$. Lean checks that $3$ is prime in the Gaussian integers and that $3=(1+i+j)(1-i-j)$ in the integral quaternions, with both factors irreducible and of reduced norm $3$. [Factorization at 3](../validation/quaternion-place-paths/QuaternionDottieSwap.lean#L36) · [Reproduce these proofs](../validation/quaternion-place-paths/README.md)

## Discriminant −23 and other number fields

Write $F=\mathbb Q(\sqrt{-23})$ for the quadratic base and $H$ for its Hilbert class field. The extension $H/F$ has degree three. Each nontrivial character of the order-three ideal class group of $F$ gives the same factor $L_\chi$, so the factorization is $\zeta_H(w)=\zeta_F(w)L_\chi(w)^2$. [Hilbert class field](../validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Hilbert.lean#L65) · [The two class readings](../validation/dottie-score/dedekind-mixed-theta/Discriminant23ClassLogDerivative.lean#L44) · [Continuation and square factor](../validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23CompletedProduct.lean#L244)

This class factor has 42 zeros in the open strip through $|\Im w|\le31$, counted with multiplicity, all on the critical line. Its square adds 84 to both the total and critical-line counts for $H$ over the quadratic base. [Exact counts](../validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23ThirtyOneCount.lean#L101) · [Count outputs and axioms](../validation/dottie-score/dedekind-mixed-theta/discriminant23-thirty-one-count-audit.txt#L39-L73)

The [Lean count at absolute height 33](../verification/height33-class-count/DedekindDiscriminant23ThirtyThreeCount.lean) gives 46 class-factor zeros, all on the line. I combine that count with the quadratic base in the [sextic theorem through 33](../verification/height33-class-count/DedekindDiscriminant23SexticThirtyThree.lean). A separate [Arb interval computation through 37](../verification/sextic-reflected-count/README.md) gives 56 class-factor zeros. The reflected-band test is useful here. If I certify $L$ line zeros, any off-line zero brings its distinct reflection at the same height, so a total strictly below $L+2$ suffices. [Counting theorem](../verification/sextic-reflected-count/ReflectedClassCounts.lean)

The linked modulus-$23$ Dirichlet theorem supplies the quadratic-base critical-line result. In the original height-31 reduction the remaining strip test for $H$ is nonvanishing of the class factor at $1/2<\Re w\le7/8$ and $\Im w>31$. AxiomMath's separate CM character theorem takes a rational Dirichlet character composed with the ideal norm. Our class character has two different values at the two ideals of norm $2$, which prevents that norm composition. The sextic has Galois group $S_3$ with complex conjugation acting as a noncentral transposition, outside AxiomMath's embedding-independent conjugation hypothesis. [Quadratic-base theorem](../stable-ports/validation/prime-cylinder/DirectAbelianScope.lean#L13) · [Remaining band](../validation/dottie-score/dedekind-mixed-theta/DedekindPoleRemovedDottie.lean#L82) · [Norm-two theorem](../validation/dottie-score/dedekind-mixed-theta/Discriminant23NormTwist.lean#L11) · [AxiomMath's exact scope](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/main.lean#L61-L92)

A separate criterion uses the lesser of the positive and negative areas of the signed prime reading on a log-cutoff window $[U,(1+\delta)U]$. For each $0<\kappa<1/2$, it takes some fixed $\delta>0$ for which the lesser area is at most $e^{\kappa U}$ at arbitrarily large $U$. [Two areas](../validation/dottie-score/dedekind-mixed-theta/Discriminant23PrimeArea.lean#L17) · [Exact prime-area premise](../validation/dottie-score/dedekind-mixed-theta/Discriminant23PrimeAreaClosure.lean#L13) · [Lean output](../validation/dottie-score/dedekind-mixed-theta/discriminant23-prime-areas-audit.txt#L37-L52)

The primes $101$ and $193$ are both $9$ modulo $23$. Frobenius fixes all three derivative labels of $X^3-X-1$ at $101$ and cycles them at $193$. The same labels give an integer $G_M$ for each cutoff. For every integer $M\ge529$, its logarithm exceeds or equals the sum of $\log p$ over the three-cycle primes in $(M/2,M]$, with excess at most $\lfloor\sqrt M\rfloor\log M$. Lean proves that bounding the weighted average of these gcd readings on arbitrarily late windows is equivalent to bounding the completely split share from below on those windows. The same criterion can be stated with the earlier factorial gcd. Together with the Dirichlet critical-line result modulo $23$, either bound gives Dedekind RH for this sextic. [Construction and determinant question](../validation/dottie-score/dedekind-mixed-theta/discriminant23-frobenius-gram.md) · [Weighted error and equivalence](../validation/dottie-score/dedekind-mixed-theta/SexticTraceAverage.lean) · [The two gcds and the field hypotheses](../validation/dottie-score/dedekind-mixed-theta/SexticGcdComparison.lean) · [Replay](../validation/dottie-score/dedekind-mixed-theta/discriminant23-trace-average-replay.txt)

Dividing each trace gcd by its common factor with $\mathrm{lcm}(1,\ldots,\lfloor M/2\rfloor)^2$ removes every prime at or below $M/2$. The remaining products $H_M$ and $I_M$ consist of the three-cycle primes and the completely split primes, respectively. At $M=\lceil x\rceil-1$, the signed log weight in $[x/2,x)$ is exactly $\log(H_M/I_M^2)$. Together with the Dirichlet input modulo $23$, a bound on the smaller of the two signed areas on arbitrarily late bands suffices for Dedekind RH for this sextic. [Exact products](../validation/dottie-score/dedekind-mixed-theta/SexticExactTraceWindow.lean) · [Area theorem and painted disk test](../validation/dottie-score/dedekind-mixed-theta/SexticTraceArea.lean) · [Replay](../validation/dottie-score/dedekind-mixed-theta/discriminant23-exact-trace-area-replay.txt)

For a three-cycle, I use $T_{p+2}-T_{2p+1}$ to recover the direction from the same theta labels. With the ideal chosen by the smaller residue of $\sqrt{-23}$, the turns at $47$ and $71$ are $+2\pi/3$ and $-2\pi/3$. Applying the root swap $j$ in the two orders gives half-turns about different quaternion axes. [Ordered trace and axis proof](../validation/dottie-score/dedekind-mixed-theta/SexticOppositeTrace.lean) · [Derivation and residue table](../validation/dottie-score/dedekind-mixed-theta/discriminant23-frobenius-gram.md#the-direction-of-a-frobenius-three-cycle) · [Replay](../validation/dottie-score/dedekind-mixed-theta/discriminant23-opposite-trace-replay.txt)

I use the same cutoff to follow the Frobenius triangle in 3D and read its phase in the complex plane. The two disk stacks have slice areas $\max(\pm S(x)/\sqrt{x},0)$ along $u=\log x$. Lean proves that the smaller volume is the sextic prime-area quantity. Between consecutive green markers, the negative side is bounded by a finite sum over the completely split primes whose pulses begin at or before the left marker. For longer windows the joining identity gives the additional term to bound. [Interactive HTML](../docs/figures/sextic-prime-horn.html) (download the raw file and open it in a browser) · [Volume formulas and proofs](../validation/dottie-score/dedekind-mixed-theta/prime-horn.md) · [Lean replay](../validation/dottie-score/dedekind-mixed-theta/prime-horn-replay.txt)

[Ordered prime bounds](#lean-proof-update-for-the-sextic-prime-window) · [Twelve classes and the field score](#twelve-classes-from-three-quaternion-sums)

The standalone cylinder opens at the midpoint of the swap at $67$. Choose the $821$–$853$ segment and the prime-box volume surface to see the sign switch and positive join at $829$. Download the HTML and open it locally. [Interactive cylinder with the stabilized normal and signed volume](../docs/figures/sextic-cylinder-2026-12-02.html) · [Checked normal and radial bound](../validation/prime-cylinder/CylinderStabilizedAxis.lean)

At $829$, the three-corner calculation tracks the switch using exact integer quaternion coefficients. [Three-corner calculation at 829](../docs/proofs/cylinder-corner-interactions.md)

<a href="../docs/figures/sextic-prime-horn.png"><img src="../docs/figures/sextic-prime-horn.png" width="660" alt="Sextic prime-box disk stacks beside the synchronized complex phase of the Frobenius triangle at cutoff 141.06"></a>

### What the all-field reduction needs

For general $K$, I use AxiomMath's mixed theta continuation of the field's ideal-counting series. Its completed reading $F_K$ has the same zeros as $\zeta_K$ in the open strip. With a reference $B$ nonzero throughout a disk and a holomorphic weight $W$, Lean also checks the boundary test $\Im(WF_K\overline B)$. A strictly negative bound and an upper bound on $|B|$ give the sign for $WF_K/B$ and exclude a target zero inside. [AxiomMath's mixed theta identity](https://github.com/AxiomMath/DedekindZetaZeroFree/blob/09afbb4ce6570c1615d58509dc197fc9f0956b7d/DedekindZetaZeroFree/Theta/Inversion/MixedPairGlobalSelfDuality.lean#L9) · [Same-input zero theorem](../validation/dottie-score/dedekind-mixed-theta/DedekindMixedThetaCompletedRings.lean#L25) · [Weighted comparison](../validation/dottie-score/dedekind-mixed-theta/DedekindLocalDottieComparison.lean#L15) · [Lean output](../validation/dottie-score/dedekind-mixed-theta/dedekind-local-dottie-comparison-audit.txt#L69)

Lean reduces the field question to Galois extensions $L/\mathbb Q$ containing a primitive twelfth root of unity. Levent Alpöge's rational Dirichlet critical-line theorem supplies the input for the abelian cases and the quartic's ordinary and beta cofactors. Boyang Hu's Hecke theorem gives the right edge $\Re w>7/8$ by taking the trivial character. Conjugation and reflection reduce the strip test to the remaining right-hand band at nonnegative heights. [Galois reduction](../validation/dottie-score/dedekind-mixed-theta/DedekindTwelfthRootTarget.lean#L60) · [Alpöge's exact Dirichlet theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean#L10) · [Independent verification](https://math.mit.edu/~drew/grh/#what-was-verified) · [Quartic cofactor transfer](../validation/alpoge-super-zeta/AlpogeAdapters.lean#L43) · [Hu's theorem](https://github.com/Rogerhu12/hecke-seven-eighths/blob/c77efa9237c4635ed61933fbca98722c359c984a/src/Solution/HeckeSevenEighthsSolution.lean#L56) · [Right-edge replay](../validation/dottie-score/dedekind-mixed-theta/hecke-seven-eighths-replay-and-axioms.txt)

For the separate weighted-disk route, one sufficient input for the nonabelian fields in that family is the weighted cover. For every nonnegative height $t$, it takes a bounded closed band containing $t$. For each $\varepsilon>0$, every $w$ in that band with $1/2+\varepsilon\le\Re w\le7/8$ must lie in an open scaled Dottie disk with a certificate on its closed disk. Lean supplies the near-line clearance needed on each band. It proves the converse as well. If a field satisfies the critical-line conclusion, the weighted cover exists for that field. [Exact cover](../validation/dottie-score/dedekind-mixed-theta/DedekindWeightedDottieSamples.lean#L126-L157) · [Equivalence for a single field](../validation/dottie-score/dedekind-mixed-theta/DedekindWeightedDottieCompleteness.lean#L147) · [Replay and axioms](../validation/dottie-score/dedekind-mixed-theta/weighted-dottie-replay-and-axioms.txt#L197-L229)

On a disk of radius $r$, choose a holomorphic weight $W$ and take $m>0$ subdivisions on each quarter of its rational boundary grid. Let $F_{L,R}$ be the completed theta reading truncated at $R\ge1$, $\tau$ a bound on the omitted integral, and $M$ a bound on the derivative of $WF_L$ on the closed disk. At each boundary sample $v$, the required margin is

~~~math
\Im(W(v)F_{L,R}(v))+M(2r/m)+|W(v)|\tau\le-b,\qquad b>0.
~~~

The two allowances cover the movement between samples and the omitted theta integral. The alternative test takes enclosures of the full reading at the samples. Lean checks a coefficient bound for a polynomial weight in that version and chooses the truncation afterward. [Truncated-reading certificate](../verification/stable-weighted-dottie-scope/source/DedekindWeightedDottieSamples.lean#L90) · [Full-reading enclosure test](../validation/dottie-score/dedekind-mixed-theta/DedekindWeightedDottieFullReadings.lean#L12) · [Enclosure replay](../validation/dottie-score/dedekind-mixed-theta/weighted-dottie-height29-replay-and-axioms.txt#L263-L268)

The prime-area route uses rational Galois overfields containing both the sextic and a primitive twelfth root. For each such field it suffices to control the cofinal positive area of its centered split-prime deficit. The relative version measures that deficit against the maximal abelian subfield, whose critical-line theorem is supplied by the linked Dirichlet proof. The split primes and window estimates belong to each individual overfield. At $59$ all three cubic roots are fixed in the sextic, while complete splitting in the overfield would require a square root of $-1$ modulo $59$. [Field family and descent](../validation/prime-cylinder/NonCMFieldDescent.lean#L82) · [All-rank centered area](../verification/stable-all-field-green-ranks/source/AllFieldGreenRanks.lean#L39) · [Relative area](../validation/prime-cylinder/DirichletFieldApplications.lean#L38) · [Prime 59](../verification/stable-split-at-59/source/SplitAt59.lean)

### AxiomMath's CM result

AxiomMath gives nonvanishing for the pole-removed zeta of every CM field, a totally imaginary quadratic extension of a totally real field. Its Lean theorem uses the averaged Colmez theorem of Yuan and Zhang and the Brumer–Stark theorems of Dasgupta–Kakde and Dasgupta–Kakde–Silliman–Wang as external declarations. The pole-removed reading agrees with $(w-1)\zeta_K(w)$ off $w=1$. In our Lean reduction this all-CM result is the input $h_{\rm CM}$. With it supplied, the same weighted cover suffices for the **non-CM Galois fields containing a primitive twelfth root of unity**. [AxiomMath, Theorem 1.4](https://hexagonmath.org/pdf/2611.01389v1#page=3) · [Lean CM theorem](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/main.lean#L70) · [External declarations](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/external.lean#L23-L88) · [Yuan–Zhang, Theorem 1.1](https://annals.math.princeton.edu/2018/187-2/p04) · [Dasgupta–Kakde, Theorem 1.3](https://annals.math.princeton.edu/2023/197-1/p05) · [Dasgupta–Kakde–Silliman–Wang, Theorem 1.1](https://arxiv.org/abs/2310.16399v1) · [Normalization](../validation/dottie-score/dedekind-mixed-theta/DedekindPoleRemovedDottie.lean#L22-L46) · [Our conditional reduction](../validation/dottie-score/dedekind-mixed-theta/DedekindPoleRemovedDottie.lean#L93) · [Local theorem and axiom output](../validation/dottie-score/dedekind-mixed-theta/axiom-dottie-transfer-audit.txt#L40-L65)

<a name="preprints-and-reproduction"></a><a name="read-preprints"></a><a name="proofs-figures-and-open-questions"></a><a name="read-credits"></a>

## Proofs and preprints

- [Quartic replay widget and local preview](../widgets/quartic-progress/README.md)
- [Reciprocal tetration and Dottie preprints](../docs/proofs/reciprocal-constructions.md#user-content-read-preprints) · [Dottie development and audits](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/58)
- [Full research index with figures, experiments and credits](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/0ed015f4fb89d8f38f1f8e892ac1c7f5c81e638b/README.md) · [Archive and reproduction policy](../PRESERVATION.md)

## Twelve classes from three quaternion sums

I can tell how a prime moves the roots of $X^3-X-1$ by counting its fixed roots. For an unramified prime away from $2,3,23$, the identity, a swap and a turn give signed coefficients $-2,0,1$. I paint the mass, the permutation sign times the mass and the signed coefficient times the mass. Four residue classes modulo twelve give four coordinates for each sum.

The resulting $12\times12$ matrix has orthogonal rows, so I can work backwards. The squared lengths are $24,8,12$ for the identity, swap and turn. At $853$ this recovers all 65 primes by class, including the eight swaps in residue one that contribute zero to my field score. I keep the direction of a turn separately. The primes $127$ and $151$ have the same residue and coefficient but opposite turns in my display. [Matrix, inverse and table](../docs/proofs/using-the-techniques.md#how-i-read-twelve-classes-from-three-quaternions) · [Orientation in Lean](../verification/formal-target-integration/local/prime-pairs/CylinderOrientation.lean)

At a prime power I raise the permutation and the residue to the same exponent. The square and cube corrections remove the multiples of two and three, restoring the overlap at six. Möbius inversion isolates the prime. At $73$ the first six signed marks before $\log73$ go from $(8,8,-16,8,8,-16)$ to $(8,0,0,0,0,0)$. This is the degree-24 comparison. The [two Gaussian places above 73](#quaternion-place-swaps-at-73) belong to the earlier quartic calculation. [Power calculation](../docs/proofs/using-the-techniques.md#how-to-remove-powers-without-losing-a-prime) · [Coefficient proof](../verification/cylinder-channels/source/CylinderPrimePowerInversion.lean)

Eight of the twelve channels come from Dirichlet characters modulo $276$, with the quaternion axis signs restored. The four trace channels can be read from splitting contrasts in subfields. The [result for translated bands](../docs/proofs/using-the-techniques.md#what-becomes-of-the-twelve-channels) holds for all sufficiently large scales with one threshold for every choice of places and every integer separation. [Exact uniform theorem](../verification/cylinder-channels/comparison/source/TraceEvery.lean)

## One window for three prime tests

I can now measure the positive score area, the positive area of the preceding twice-square block means and the signed contribution of distant prime pairs on the same window. At $U=\log829$, $V=\log877$, $\varepsilon=\log24/U$, I get $0.095434794$, $0.572759909$ and $-2.593420614$. The pair cutoff is **strictly greater than** $24$. The pair estimate is an upper bound on a signed integral. [Calculate all three](../docs/proofs/using-the-techniques.md#three-measurements-on-one-window)

The [field equivalence](../verification/cylinder-channels/comparison/source/FourRoutes.lean) is stronger than this finite check. For each $0<\varepsilon<1/2$ and every open interval $(l,r)$ with $0<l<r<1$, I can choose one $\delta\in(l,r)$ and find arbitrarily late starts $U$ with both positive areas at most $e^{\varepsilon U}$ and the signed integral below $3e^{\varepsilon U}/4$ for $|p-q|>\lfloor e^{\varepsilon U}\rfloor$. All three use $[U,(1+\delta)U]$. For a rational Galois field the comparison uses its maximal abelian subfield. [How the width stays fixed](../docs/proofs/using-the-techniques.md#why-the-three-estimates-can-use-one-window) · [Equivalence trace](../verification/cylinder-channels/comparison/evidence/equivalence.json)

The three applications through pairs, blocks and one-sided areas share the field theorem above. The [separate return to ordinary RH and the Hecke and Artin strip results](../verification/cylinder-channels/comparison/source/HeckeArtinReturn.lean) uses the comparison library’s implications from that same field conclusion.

### A fourth test for the degree-24 field

At $853$ I can read the same sign from radicals by taking a limit. Let $A$ be the product of the turn primes and $B$ the product of the completely split primes in the residue-one class. The [pinned abc result from OpenAI](../verification/cylinder-channels/comparison/source/PowerInput.lean) lets me recover the score $8\log(A/B^2)$ from the radicals of $A^k-1$ and $B^{2k}-1$. A radical multiplies the distinct prime factors once each. At $k=1$ I even get the opposite sign. [Work it out at 853](../docs/proofs/using-the-techniques.md#why-i-use-two-radicals-at-853)

For the degree-24 field, Dedekind RH is [equivalent to a positive-area bound for this radical score](../verification/cylinder-channels/comparison/source/PowerTogether.lean#L15) on arbitrarily late windows. Applying the field result, I can use the same width and starts as the three tests above. The fourth area is strictly below $e^{\varepsilon U}$ for every sufficiently large $k$ on each chosen window. The threshold for $k$ can depend on the window. [Order of choices and proof](../docs/proofs/using-the-techniques.md#when-the-fourth-area-fits-the-same-window)

## Lean proof update for the sextic prime window

For raw cutoffs $0<P\le Q$, I use $m(P,Q)$ for the smaller of the two prime-cylinder volumes. The two slice areas at $u=\log x$ are $\max(\pm S(x)/\sqrt{x},0)$, where $S(x)$ is the signed prime-box sum over $x/2\le p<x$ for the discriminant $-23$ sextic. Lean identifies this smaller volume with the prime area in the field criterion. [Exact prime-box reading](../validation/dottie-score/dedekind-mixed-theta/SexticTraceArea.lean#L136) · [Volume-area identity](../verification/stable-sextic-root-window/source/SexticRootWindowAnalyticBridge.lean#L47)

### An unconditional bound between cutoffs

For every pair of positive integer cutoffs $P\le Q$, Lean proves

~~~math
m(P,Q)\le \frac{2\log Q}{P^{3/2}}(Q-P)^2.
~~~

I take the sign for which the score at $P$ is nonpositive and bound its rise across the block. A prime enters just after $p$ or leaves just after $2p$. The changed primes occupy distinct integer positions and each changes the score by at most $2\log Q$. Integrating the resulting bound gives the squared gap above, including on every green-to-green block. [Prime event count](../validation/dottie-score/dedekind-mixed-theta/PrimeHornCrossingGaps.lean#L13) · [Squared-gap theorem](../validation/dottie-score/dedekind-mixed-theta/PrimeHornCrossingGaps.lean#L105)

If $D_j$ is the positive volume minus the negative volume in block $j$, the joined minimum is the sum of the block minima plus $\tfrac12(\sum_j|D_j|-|\sum_jD_j|)$. The ordered Frobenius marks recover each $D_j$. A green marker is a completely split prime, where Frobenius fixes all three roots. At the three consecutive green markers $821,829,853$, the score switches from positive to negative just after $829$. Both block minima are zero and the joined minimum is strictly positive. [Exact join cost](../validation/dottie-score/dedekind-mixed-theta/PrimeHornOutsideIn.lean#L25) · [Ordered partition theorem](../validation/dottie-score/dedekind-mixed-theta/PrimeHornOutsideIn.lean#L127) · [Checked green markers](../validation/dottie-score/dedekind-mixed-theta/PrimeHornFlip829.lean#L67) · [Checked switch at 829](../validation/dottie-score/dedekind-mixed-theta/PrimeHornFlip829.lean#L90) · [Positive joined volume](../validation/dottie-score/dedekind-mixed-theta/PrimeHornFlip829.lean#L127)

### The largest rise and fall of the ordered prime count

For the discriminant $-23$ sextic, I now have a bound for the smaller cylinder volume that uses the order in which the primes occur. Start at zero and read the primes in $[X/2,Y)$ in increasing order. Add one when Frobenius cycles the three roots of $x^3-x-1$, subtract two when it fixes all three, and leave the count alone when it swaps two. Omit the ramified prime $23$. Let $D_{\rm rise}$ be the largest increase from any earlier count to a later one, and $D_{\rm fall}$ the largest decrease. Allow equal endpoints so each maximum is at least zero. For every $1<X\le Y$, Lean proves

~~~math
m(X,Y)\le\frac{4(\log X+2)}{\sqrt X}\min\{D_{\rm rise},D_{\rm fall}\}.
~~~

The inequality includes every green-to-green join in the window. Its arithmetic consequence concerns the Dedekind zeta function of this field. A nontrivial zero off the critical line would force **both** a rise and a fall greater than $X^{1/2+\varepsilon}$ for one $\varepsilon>0$, on every sufficiently late window $[X,X^{1+\delta}]$ of each fixed width $\delta>0$. It therefore suffices, for every $0<\varepsilon<1/2$, to find a fixed width and arbitrarily late windows with either move at most that threshold. This would prove Dedekind RH for the sextic. [Closed-form bound in Lean](../validation/prime-cylinder/SexticCountExcursions.lean#L120) · [Dedekind implication](../validation/prime-cylinder/SexticCountExcursions.lean#L148) · [Independent kernel replay](../verification/mellin-root-peeling/green-excursions-field-audit.txt)

In the original height-31 calculation, the real part of a proposed zero tells me how large both swings would have to be. Write the zero as $w=\beta+i\gamma$ with $1/2<\beta<1$. The height count and the field factorization place it in $|\gamma|>31$ and $\beta\le7/8$. A signed Dottie disk containing $w$ excludes it. For any $0<\eta<\beta-1/2$, the same zero would force both swings above $X^{1/2+\eta}/(4(\log X+2))$ on every sufficiently late window of each fixed width $\delta>0$. If either swing is at most that threshold on arbitrarily late windows of one fixed width, the same windows exclude every zero in $1/2+\eta<\Re w<1$, at all heights. [Height and Dottie exclusions](../validation/prime-cylinder/SexticContributionAudit.lean#L37) · [Quantitative zero test](../validation/prime-cylinder/SexticContributionAudit.lean#L49) · [Combined replay](../verification/mellin-root-peeling/green-contributions-field-audit.txt)

The same ordered count explains what happens when the count returns to zero and the log-weighted score survives. At cutoff $180$, four active primes contribute $+1$ to the count and the next five contribute $-1$. The six cycle primes still have a larger product than the squared product of the three green primes, leaving a log score of about $+0.17946234$. A formula for any number of primes gives the contribution of each gap to that score. [Exact nine-prime box in Lean](../validation/prime-cylinder/SexticFourFive.lean) · [Ordered groups, gap formula and Dottie rotations](../docs/proofs/ordered-prime-groups.md)

### Grant's two-scale estimate and the signed sextic weights

The primes 101 and 193 both have residue 9 modulo 23. Grant's quadratic nonsplit weight at auxiliary prime 23 gives zero for both, for every progression modulus. Frobenius fixes all three roots of $t^3-t-1$ at 101 and permutes them in a three-cycle at 193, so my prime cylinder assigns the two primes $-2\log 101$ and $+\log 193$. Choosing 7 as the auxiliary prime separates these two primes in Grant's calculation. [Lean comparison at 101 and 193](../validation/prime-cylinder/TwoScalePaint.lean#L25) · [Auxiliary prime 7](../validation/prime-cylinder/TwoScalePaint.lean#L68)

The same finite sum with weight $1/n-1/x$ occurs in both constructions. Lean identifies the exact difference between Grant's centered prime reading and my sextic cutoff difference. The ordered quaternion marks recover every sextic coefficient in that difference. Grant's choice of geometric scale also applies to a hypothetical sextic zero. Its real part sets the rate at which both chronological prime swings and the smaller spire-marked volume would have to grow. [Derivation, hypotheses and Grant's source](../docs/proofs/grant-two-scale.md) · [Local Lean replay](../validation/prime-cylinder/two-scale-replay.txt)

<a name="open-question-on-arbitrarily-late-prime-windows"></a>

### The original sextic question on arbitrarily late prime windows

My original question was whether I could bound the smaller cylinder volume on arbitrarily late windows. For each $0<\kappa<1/2$, Lean’s `hArea` asks for a fixed $\delta>0$ and arbitrarily large $U$ satisfying

~~~math
m\bigl(e^U,e^{(1+\delta)U}\bigr)\le e^{\kappa U}.
~~~

A zero of the completed class factor with $\Re w>1/2+\kappa$ would force both volumes above that budget on every sufficiently late window of the chosen width. The linked proof already supplies the Dirichlet input modulo $23$, so the cofinal volume bound gives Dedekind RH for this sextic. [Zero forces large areas](../validation/dottie-score/dedekind-mixed-theta/Discriminant23PrimeArea.lean#L32) · [Closed Dirichlet input and exact volume premise](../validation/prime-cylinder/DirichletFieldApplications.lean#L27) · [Power-of-two window equivalence](../validation/prime-cylinder/CylinderDyadicWindows.lean#L104)

One sufficient arithmetic condition is to fix $\delta>0$ and find arbitrarily late windows $e^U<x\le e^{(1+\delta)U}$ with the following property. For one sign $\sigma\in\{-1,1\}$ throughout the window, every cutoff $x$ has a preceding or equal cutoff $0<y\le x$ with $\sigma S(y)\le0$ and $\lceil x\rceil-\lceil y\rceil\le\sqrt{x}$. Lean then bounds the whole window’s smaller volume by $2\delta(1+\delta)U^2$. This is one way to approach the original sextic estimate directly. The [field comparison and return](#one-window-for-three-prime-tests) use a different argument. [Square-root spacing bound](../validation/dottie-score/dedekind-mixed-theta/PrimeHornCrossingGaps.lean#L146) · [Cofinal criterion](../validation/dottie-score/dedekind-mixed-theta/PrimeHornCrossingGaps.lean#L173)

A finite pairing can also improve the bound. I allocate positive log weight from three-cycles against negative log weight from completely split primes, up to the available weight at each prime. I deduct each matched amount only while both primes are in the box. For example, pairing $47$ with $59$ strictly improves the gross bound on $59\le x\le94$. An allocation that meets the cofinal budget would give sextic RH. [Pairing bound and finite saving](../verification/stable-cylinder-readouts/source/CylinderPrimePairOverlap.lean#L138) · [Cofinal pairing criterion](../verification/stable-field-results/source/FieldResults.lean#L32) · [Independent field replay](../validation/prime-cylinder/field-results-replay.txt)

The pinned Lean replay checked 13 modules and printed 90 axiom reports using only `propext`, `Classical.choice` and `Quot.sound`. [Replay transcript](../validation/dottie-score/dedekind-mixed-theta/prime-horn-ordered-replay.txt) · [Run the replay](../validation/dottie-score/dedekind-mixed-theta/prime-horn.md#reproducibility)


### Green-prime deadlines from ordered prime pairs

For the splitting field of $X^3-X-1$, let $m$ be the cutoff and take the signed differences $y=p-q$ of three-cycle primes through $m$. Evaluate $N(y)=|f(y+\sqrt{23}\,j)|^2$ with $j^2=-1$. Remove prime factors through $m$ and factors dividing $3y^2-24$. A prime shared by two remaining norms supplies a completely split prime. At $m=151$ the pairwise gcds certify five distinct new greens by $307$. Together with $59$ and $101$, this puts the seventh green at or before $307$, a wait of at most $156$.

Lean also checks a limit of this construction. At $m=31$, five three-cycles have appeared and the third green is needed. Every gcd from two distinct signed differences is either $1$ or $59$. Reversing the pairs still gives a norm whose surviving prime factors have a cubic root. A three-cycle prime has none. These finite certificates do not give a square-root-plus-epsilon bound on the two arrival deadlines at all sufficiently large ranks. [Lean certificate](../validation/dottie-score/dedekind-mixed-theta/PrimeHornPrefixDeadlines.lean) · [Replay transcript](../validation/dottie-score/dedekind-mixed-theta/prefix-deadlines-replay.txt) · [Prefix search and reproduction](../validation/dottie-score/dedekind-mixed-theta/prefix-deadlines.md) · [Interactive prime cylinder with rank and mirror readings](../docs/figures/sextic-mirror-rank-horn.html)

<a name="results-and-how-to-check-them"></a>

## Reproducibility

From the root of this checkout, run these examples with Python 3.12. The first two calculate the prime sums and the half-integer correction. The next three use the same 4,096 nonreal levels to compare the reference grids, form the product and estimate $d$ with a hidden real scale.

~~~sh
python -B tools/erh_examples.py
python -B verification/cylinder-channels/comparison/half_example.py 4096
python -B verification/cylinder-channels/comparison/integer_example.py 2048
python -B verification/cylinder-channels/comparison/dottie_product.py 4096
python -B verification/cylinder-channels/comparison/root_only.py 2048 --scale 7
~~~

Try a moment with $64$ pairs, then the $180$th moment with no root data. The last two commands run the floating-point shuffle with the same multiplier, first keeping all the levels and then deliberately dropping the first pair.

~~~sh
python -B verification/cylinder-channels/comparison/moment_example.py 8 64
python -B verification/cylinder-channels/comparison/trace_example.py 180 --places 120
python -B verification/cylinder-channels/comparison/shuffled_example.py 2048 --scale 2+3j
python -B verification/cylinder-channels/comparison/shuffled_example.py 2048 --scale 2+3j --omit 1
~~~

The [trace calculation](../verification/cylinder-channels/comparison/trace_example.py) derives both rational endpoints using integer and rational arithmetic. The [shuffle](../verification/cylinder-channels/comparison/shuffled_example.py) illustrates convergence. The following commands check the source and evidence records, including the finite windows, without invoking Lean.

~~~sh
python -B -X utf8 verification/cylinder-channels/verify.py --windows
python -B -X utf8 verification/cylinder-channels/comparison/verify.py
~~~

The [cylinder](../verification/cylinder-channels/README.md#verification-and-reproduction) and [comparison](../verification/cylinder-channels/comparison/README.md#evidence-and-repeatability) use Lean 4.35.0. Their `--mathlib` checks replay the modules that require only Mathlib and one another. The `--linked` checks also require the compiled project dependencies and, for the comparison, the [pinned upstream port](../verification/public-comparison/README.md).

Install Git, Python 3.11 or later, and Lean through elan. Open a new terminal after installing elan. The original Super Zeta package under `lean/` uses the Lean 4.19.0 toolchain and Mathlib revision recorded in the repository. [Install Git](https://git-scm.com/downloads) · [Install Python](https://www.python.org/downloads/) · [Install elan](https://lean-lang.org/install/)

~~~sh
git clone -c core.autocrlf=false -c core.longpaths=true https://github.com/NuckyDucky/Extended-Riemann-Hypothesis.git
cd Extended-Riemann-Hypothesis
python tools/check_lean.py --fetch-cache
~~~

Use `python3` if that is your Python command. The first run downloads the pinned Mathlib cache. The script builds the original Super Zeta package and checks the transitive axioms of every theorem in that package. A successful audit prints `Checked … theorem declarations against the foundational axiom list.` Later runs can omit `--fetch-cache`. [Toolchain and audit details](../lean/README.md#run-the-proofs) · [Clean-checkout audit](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/45066292913)

The field verifications have their own inputs and replay commands.

| Result | Replay |
| --- | --- |
| Twelve channels and the common window | [Finite examples and matrix proofs](../verification/cylinder-channels/README.md) · [All-field assembly and three returns](../verification/cylinder-channels/comparison/README.md) · [Applications and dependencies](../verification/cylinder-channels/comparison/Applications.md) |
| Dottie height | The interval replay checks cap capture, period exclusions and winding on the marked flank intervals. The Lean theorem takes those orbit properties as hypotheses. [Dottie height replay](../verification/dottie-height/README.md#replay) |
| Original quartic field and Dottie ring proofs | The archived Lean package pins Lean 4.33.1 and its own Mathlib revision. Its replay details include the original field and signed ring hypotheses. [Archive build and cache](../lean-ideal73/README.md) |
| Gaussian quartic | The certificate replay checks the finite lattice arithmetic, then the proof chain checks the low-height sign theorem and prints its axioms. [Quartic certificate replay](../verification/quartic-kernel/README.md#run-the-replay) |
| Gaussian prime windows | The Lean replay checks the arithmetic reductions, including the dyadic prime-pair criterion with the Dirichlet and cofinal signed-pair hypotheses. [Prime-window replay](../verification/stable-gaussian-pair-criterion/manifest.json) |
| Ordered sign words at 73 | The Lean replay checks the weighted word identity and the two labeled place calculations at every prime-power depth. [Ordered word replay](../validation/quaternion-place-paths/README.md#reproducibility) |
| Dedekind mixed theta | The pinned replay checks the comparison theorems for number fields, including the open-strip zero test and its signed tail. [Dedekind replay](../validation/dottie-score/dedekind-mixed-theta/README.md#replay) |
| Sextic prime box and cylinders | The Lean replay checks the volume identity, the unconditional squared-gap bound and the sufficient cofinal criterion. [Replay instructions](../validation/dottie-score/dedekind-mixed-theta/prime-horn.md#reproducibility) · [Axiom output](../validation/dottie-score/dedekind-mixed-theta/prime-horn-ordered-replay.txt) |
| All-rank cylinder and linked fields | Lean 4.35.0-rc3 with separately pinned field imports. The replay includes the exact rank sums, field implications and compact Dirichlet transfer. [Source inventory and commands](../validation/prime-cylinder/PRIME-CYLINDER-AUDIT.md#reproduction) · [Axiom reports](../validation/prime-cylinder/PRIME-CYLINDER-AUDIT.md#what-the-kernel-receipts-cover) |
| Negative-integer marks and paint | Lean 4.19.0 checks the marked lattice and both individual quaternion turns. [Proof and replay](../lean-quartic-orders/negative-integer-paint.md) |

