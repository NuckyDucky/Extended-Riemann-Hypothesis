# What the cylinder proofs use

I traced the [746 selected theorems](claims.txt) about the prime helix, ellipse counts, prime windows, height lists and full turns. I wanted to know both what each theorem assumes and which earlier proofs it actually calls.

For example, [TurnPulse.sublinear](../research/hankel/TurnLink.lean) assumes symmetric weights, a width in $(0,1/10]$, a density limit and an upper bound of $o(T)$ for the signed triangle lists. It transfers that bound to the original centered lists. [The calculation](../research/hankel/TurnStack.md) gives the arithmetic interpretation and identifies the remaining estimate. The [printed statements](statements.txt) include the hypotheses even where the result uses only standard Lean axioms.

The [helix reconstruction](../research/hankel/HelixReadings.md) concerns exact counts. The two-height lower bound at 58 assumes a positive start of height 108 on the three specified axes. It permits the second multiplier to depend on the first answer. Its finite witness table uses Lean’s kernel decision procedure. [The color and cutoff proofs](../research/hankel/HelixColors.md) then classify all 140 patterns and give a sharp bound on how far one has to look for the last distinct pair.

The [grid census](../research/hankel/HelixCensus.md) counts distinct infinite grids at fixed height. Its Dirichlet series identities hold for real part greater than one. The [three-color count](../research/hankel/HelixColorPi.md) recovers the central binomial coefficient on a specific sequence of heights. Its limit uses the earlier Stirling calculation.

The [spoke correspondence](../research/hankel/HelixSpokes.lean) gives a bijection between the drawing’s indexed marks and all infinite grids when the dimension is positive and the height is four times three to the power of that dimension.

The [signed count](../research/hankel/HelixSign.md) gives an arithmetic lower bound and a reconstruction of the three-step turn. The series calculation uses the Dirichlet character modulo three and the convergent series for its L-function. The order calculation uses regularity of that L-function. Neither requires a zero-location hypothesis.

The [amplitude comparison](../research/hankel/HelixBands.md) pairs the two signs at each nonzero magnitude with the corresponding grids in one fewer dimension. The residual moment theorem sums over distinct grids at fixed height. It does not weight them by the frequency of their starting integers.

The [initial reading](../research/hankel/HelixOrigin.md) counts grids by the sign at offset zero. Its three analytic declarations use the same checked Mathlib facts as the corresponding residual series, order and product identities. The audit verifies each list separately.

[The two sign populations](../research/hankel/HelixRedistribution.md) follow from pairing complementary divisors after removing the powers of three. The comparison and the sign of the initial majority are finite statements.

[The reversal law](../research/hankel/HelixReversals.md) compares the two signs on the same grids. At one and two axes it uses the nonnegative divisor counts. The proof for every higher dimension uses the positive excess after removing powers of three.

[How close can a reversal be?](../research/hankel/HelixMargin.md) counts both outcomes and classifies every one-grid margin in three or more dimensions.

[How many grids have the same opening?](../research/hankel/HelixSlots.md) gives the ordered factorization of each readable grid and the exact count behind every opening pair.

[Which directions do we need to watch?](../research/hankel/HelixVisibleFace.md) The opening pair and one height in each selected direction determine every mixed walk along those directions when the opening difference is nonzero. The count includes every visible grid sharing that restricted view.

[One count can identify a grid](../research/hankel/HelixOneCount.md). Either individual ellipse suffices for a finite family of visible grids at a common height. With two or more axes the heights can vary. The one-axis counterexample includes all offsets.

[Which ellipse gave us the number?](../research/hankel/HelixUnlabelled.md) One unlabelled measurement can separate all distinct traces. At height 220 there are 225. The two extra prime probes recover the original counts from the overlap corrections.

[Two adaptive readings](../research/hankel/HelixAdaptive.md) determine an unlabelled trace at any positive height on independent axes. On three axes, four fixed readings are optimal at height 660, and five are optimal at positive multiples of 1,980.

[The least forward step](../research/hankel/HelixForward.md) separates every remaining pair in a tied group. The two explicit integer starts are checked at all four displayed visits.

[The fixed minimum](../research/hankel/HelixFixedCost.md) depends on just two prime counts. On three independent axes the minimum is always 1, 3, 4 or 5. The residue criterion applies in any number of axes.

[Six visits, twenty axes](../research/hankel/HelixCapacity.md) gives an unbounded gap between fixed and adaptive readings at height 12. It identifies the maximum number of axes with an earlier negative grid count.

[From a negative grid to a set of visits](../research/hankel/HelixPaintBijection.md) converts one observed negative grid into the phases of a single new axis. It reaches every layer of the subset lattice.

[Literal binary visits](../research/hankel/HelixBinary.md) suffice at full capacity from five visits onward at height 12. Reducing any successful schedule modulo 3 preserves recovery in the stated range. The decoder only requires integer counts.

[Exactly two complete turns](../research/hankel/HelixTwoTurns.md) determines the minimum cost for six independent axes with four visits and one hidden ellipse at height 12. The lower bound covers arbitrary exponents, and the upper bound checks all 112 scalar count functions.

[The paired intervals](../research/hankel/CylinderPair.md) connect the prime test to its fitted loss. [The signed cell calculation](../research/hankel/CylinderCell.md) includes the primitive and cancellation against a varying weight. The selected Lean results check local identities and conditional implications. The growth limits and the passage from local errors to bounds on every large block are written mathematics.

[Signed prefix areas](../research/hankel/CylinderMoments.md) give the exact best slope from two measurements. The four-coordinate identities and finite error estimates are checked here. The asymptotic results and the conditional transfer through twelfth powers are written arguments.

[One compact signed sum](../research/hankel/CylinderSlice.md) gives a continuous comparison under explicit convergence and ordinary limiting hypotheses. The support, reversal, uniform bound and edge identities have formal proofs. The sample transfer and the growth argument are written. An independent estimate for the split primes remains open.

[Folding the seven strips](../research/hankel/CylinderSlice.md#folding-the-seven-strips) gives a convex average of adjacent changes after normalization. Lean verifies the fixed mass and the signs. An arithmetic bound on the changes is a separate question.

[The composite calculation](../research/hankel/CylinderComposite.md) uses two multiplicative ellipse counts and a square-zero coefficient to check the exact divisor cut. The finite cancellation and prime-square correction hold independently of zero locations. The size estimate for the residual signed sum remains open.

## From the interval formula to the quaternion coefficient

The six [TurnCorrelation](../research/hankel/TurnCorrelation.lean) theorems are part of the same review. For a finite set of weights and scales, `atom` and `row` turn the three sampled heights into a sum of tents. `mean` computes the centering term. `triangle` and `exact_area` give the signed area of the three points. Finally `paint` identifies twice this area in the quaternion product. The last two identities assume $0<q<1$ and $h>0$. The choice of prime powers, the identification with the interval integral and the estimate over arbitrarily long lists remain separate steps.

## From short lists to all list lengths

The 19 new [list theorems](../research/hankel/TurnListBoundary.md) show exactly what can go wrong for abstract kernels. A zero-mean oscillation gives a negative score on every nonzero list of up to 201 sites. A 202-site list hits its peaks. The proof of `signed_obstruction` needs explicit bounds on the field kernel as well as exchange and density. The example alone says nothing about the actual primes.

The converse estimate `diagonal_cap` subtracts squares and bounds the remaining diagonal. It assumes a pointwise series decomposition and off-diagonal signs, including the case of two different labels at one start. The theorem `geometric_cap` allows an error that decays geometrically with separation. Neither statement assumes a location for the zeros of a zeta function.

## Two checks I keep separate

* **Kernel replay** checks the formal proofs. The [4.37 verifier](../../lean437/README.md) runs this on the selected project modules. For example, the [turn-stack group](../../lean437/scopes/turn-stack.json) has three roots. The closure of `TurnLink` contains 87 modules and the closure of `TurnCorrelation` contains 77. Their union has 90 modules. Adding `TurnListBoundary` gives 91 distinct modules and 2,537 declarations.
* **Dependency review** follows types and bodies from the selected theorems through the private proof data, including upstream declarations. [Trace.lean](Trace.lean) records the edges. [verify.py](verify.py) checks the import list, source digests, exact printed statements up to spacing, axiom reports, graph reachability, [counts and the digest of the full dependency graph](review.json). It flags unfamiliar axioms and names associated with the historical proof, line hypotheses, tensor or spectral arguments. A flagged dependency gives a path from a claim.

The 349 project modules in [the source list](sources.json) supply the imports. The actual dependency walk reaches 3,275 declarations from 285 of those modules. Including upstream code, it reaches 62,939 declarations. The axiom set is `Classical.choice`, `Quot.sound` and `propext`.

The [review](review.json) lists exactly which of eleven Mathlib facts each listed analytic claim uses. These comprise the zeta definition, its completed version, zero-parameter Hurwitz identities, the convergent series and regularity away from the pole. Here “zero parameter” means evaluation at parameter 0. None of these facts asserts a location for a zero. Each other claim must reach an empty set of these facts, even when its proof shares a helper with an analytic one. The check also matches the owner and kind of every listed declaration and follows its dependencies. [Regression cases](test_guard.py) cover leakage through a shared helper, a new line hypothesis, a changed owner or edge that leaves all counts unchanged, an unexpected axiom and the message Lean prints for a proof using no axioms.

The [historical finite-grid proof](../../finite-grid-437/source/README.md) has the same axiom set. Its dependency graph contains this path.

```text
FieldTarget.FiniteGrid.supplied_erh
→ FieldTarget.FiniteGrid.supplied_line
→ FieldTarget.Recovery.matrix_obstruction
→ OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseB._proof_1
```

I keep that proof separate. Replaying it tests the migration. I do not use it to derive the independent arithmetic estimate.

## Reproducing the review

Run from the checkout root. The first command checks the pinned source list and saved statements without compiling. The second inspects an existing local trace. The third runs the regression cases.

```sh
python -I -B verification/liu-cylinder/independence/verify.py --plan
python -I -B verification/liu-cylinder/independence/verify.py --inspect PATH_TO_TRACE
python -I -B verification/liu-cylinder/independence/test_guard.py
```

For a fresh replay, use the [pinned compiler and shared packages](../../lean437/README.md), with `lean` on `PATH`. Choose an unused output directory. Follow the [local queue instructions](../../../AGENTS.md) if the machine has a shared build queue.

```sh
python -I -B verification/liu-cylinder/independence/verify.py --out NEW_DIRECTORY --package-root EXISTING_PACKAGE_ROOT
```

This produces a fresh trace under `NEW_DIRECTORY/trace`. Its `graph.jsonl` rows list the owning module, declaration name, kind and dependency names. The graph digest pins the combined trace for this import order. For each declaration in increasing name order, serialize the array `[name, owner, kind, sorted_dependencies]` by Python's `json.dumps` with ASCII escapes and separators `(",", ":")`. Write one LF after each record and compute SHA-256 over the resulting bytes. Neither row order nor dependency enumeration order affects the digest. Duplicate rows and repeated edges are invalid.

A smaller import list can give a generated theorem a different owner. For example, the isolated six-theorem walk assigned `DFunLike.coe.hcongr_6` to `Mathlib.Algebra.Group.Hom.Defs`. The combined walk and its earlier 721-claim prefix both assigned it to `Mathlib.Logic.Equiv.Defs`, with the same kind and dependencies. Inspect the full walk with the recorded imports. Never take the expected digest from a submitted trace.

A saved inspection relies on a trusted copy of this review and cannot establish who ran Lean. A new `--out` replay connects the reviewed source to freshly compiled proof objects. A change of digest warrants comparing the differing records before a new review.

The scope is the named theorems on the reviewed inputs. Name checks can miss a differently named argument. I review changes to a hypothesis or a proof before updating the source list or statement record. An implication can have an open arithmetic premise even with no flagged dependencies.
