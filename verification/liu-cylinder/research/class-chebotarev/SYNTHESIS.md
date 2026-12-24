# Dottie, Super Zeta, the prime cylinder and repainting: where a strict four-point gap can come from

*2026-12-23. This combines Nick's Super Zeta paper (`ERH-Local/secondary-research/papers/prime-cylinder/ERH_Preprint_Audited.tex`), the Dottie fold, the cylinder's Lean path and this session's work. Every claim below is labeled with its status.*

## The question

Liu's route needs a valuation with a **strict four-point gap** (LIU-BRIDGE §7). Here the question is whether the prime cylinder can supply one, and if so through which structure.

## The answer in five steps

**1. The cylinder's paint is a gauge choice.**
- In Lean, each Frobenius element on the ordered path comes from a `Classical.choice` of places (`PrimeHornOrderedPath.chooseSexticPlaces`). The weights do not depend on that choice (`sextic_weight_from_action`, `reverse_steps_preserves_net`).
- Nick: "we can assign any quaternion paint structure to any prime, including some error w^n = 0".
- *Status: read from Nick's Lean and the paper.*

**2. Independent repainting at each prime leaves only class readings, and class readings give no gap.**
- The nilpotent part of a repainting is the turn. Repainting by 1 + εX with ε² = 0 changes q by exactly ε[X, q], which is 2ε(X × q) for pure readings (`GaugeTurn.gauge_first_order`, `gauge_pure`).
- A pure reading that no repainting moves is 0 (`invariant_pure_iff`).
- Readings that see only conjugacy classes give gap ≤ 0 on every four S₃ elements (`class_reading_gap`, through `zero_pair_gap`). Commuting readings give gap ≤ 0 (`QuaternionJoin.collinear_gap`).
- *Status: Lean, standard axioms.*

**3. The Super Zeta readout records an axis, and its leftover freedom is exactly the turns about that axis.**
- The paper's ordered readout is D(Q) = jQk − kQj. It keeps the complex slot span(1, i) and drops the ink slot span(j, k) (`SuperZetaGauge.readout_eq`, `readout_ink`).
- D is blind to the infinitesimal repainting by X, for every reading, **if and only if X turns about i** (`readout_turn_iff`). Finite turns cos θ + i sin θ leave D unchanged (`readout_rotation`).
- So the recorded axis is the stabilizer of the readout, and the readout extracts a gauge-invariant **complex** number a.
- *Status: Lean, standard axioms.*

**4. The Dottie fold sits on that axis and generates that U(1).**
- The neutral fixed pair has L* = i·e^{−sin d} with d = cos d (paper, Theorem `thm:fold`).
- At a real coordinate, its return e^{L* Q} is the unit turn cos θ + i sin θ with θ = e^{−sin d}·Q (`dottie_return_unit`, `dottie_turn_is_return`). That turn leaves the Super Zeta readout unchanged (`dottie_turn_readout`).
- The marked Dottie height T_D = 2π/Δ, with Δ = 160·log(1 + (x/y)²), counts the first full turn of this phase. That is the paper's winding equation T·Δ = 2π.
- *Status: Lean for the turn and readout statements. The height formula is the paper's proposition, backed by `DottieMarkedHeight.lean`.*

**5. Complex readings carry planar Euclidean geometry, where strict gaps exist. For Frobenius readings, though, the size of the gap is a statistic of the zeros.**
- Four points in the plane can have a strict gap; the corner configuration gives √2 − 1 (`FourPointGap.corner_gap_normalized`). Liu's own source of the gap is the Euclidean planar valuation, which is pointwise minimal. The cylinder's counterpart is the plane that the D-readout records.
- At primes, the gauge-invariant complex readings are complex characters χ(Frob_p).
- Their four-class covariance geometry is a circulant, and its gap is positive exactly when V₂ < V₁ (`covariance_gap_pos_iff`).
- On ℚ(ζ₅) the measured gap is +0.115. GRH, together with linear independence of the zero ordinates, predicts +0.118 from the zeros of L(s, χ) (GAP-TEST round 2).
- On the S₃ field, the readings match the explicit formula prime by prime (correlation 0.91–0.99; GAP-TEST round 3).
- *Status: Lean for the algebra; numerical for the identifications.*

## Conclusion

- **What the cylinder supplies.** Through the Super Zeta readout, the cylinder supplies a gauge-invariant plane, and that plane is where strict four-point gaps live. The quaternion turn does not carry the gap. Its job is to *record the axis*: it is the part of the paint that the readout's stabilizer removes. The Dottie fold generates the leftover U(1), and the marked height is its first full turn.
- **What it does not supply by itself.** When the points are Frobenius readings, the gap's size is a function of the zeros (step 5). So the gap is not an independent input that could control the zeros, at least not through Frobenius data alone. It would have to come from the valuation side, which is Liu's planar valuation and our D-plane, applied to objects other than the Frobenius classes.
- **Where the arithmetic enters.** It enters through which plane gets recorded: the Gaussian reading a(w) in the paper's quartic, or χ(Frob) at primes.

## The Q₈ test

- Dedekind's quaternion field x⁸ − 12x⁶ + 36x⁴ − 36x² + 9 is totally real, with d_K = 2²⁴·3⁶ and biquadratic subfield ℚ(√2, √3). By the conductor–discriminant formula, ρ has conductor 2304. Its Galois group is the quaternion group, so the paint's units *are* the Galois group.
- The quaternionic ρ has Frobenius–Schur indicator −1, which flips Chebyshev's bias. The cylinder mean predicts +(e^{h/2} − 1) when L(½, ρ) ≠ 0.
- **Settled numerically (`numerics/q8_lfunction.py`):**
  - The functional equation with root number W(ρ) = +1 reproduces Λ(2) to a relative 2·10⁻⁵; W = −1 misses by 5%.
  - Λ(½) = 36.42 ≠ 0. So L(½, ρ) has no central zero, which agrees with the sign of the cylinder mean.
  - L(½, ρ) = 0.7088.
  - Low zeros, found from a theta function tabulated once and checked against the 30-digit Λ(½): there are 13 below t = 12, against a smooth count of 13.4. They are 1.5045, 2.7601, 3.6201, 4.6863, 5.3718, 6.3606, 7.0389, 7.8824, 8.6043, 9.4251, 9.9854, 10.9754 and 11.3772.
- **The cylinder reproduces this (`numerics/q8_pointwise.py`, GPU, 50.8 million primes up to 10⁹, h = 1).**
  - These 13 zeros together with the flipped prime-square term +(e^{h/2} − 1) predict the readings with correlation 0.931.
  - The residual RMS is 1.02, against a predicted tail of 1.04 from the zeros above 12.
  - The means in all twelve quarter-decade bins match: the swing from −2.1 to +5.2 is reproduced within about 0.25.
  - Over three decades the data average +0.998 and the prediction +1.002.
  - **The question is settled.** The positive mean is the quaternionic flip of the bias with no central zero. The swings come from the low zero at 1.50.

## Status ledger

| Claim | Status |
|---|---|
| Steps 2 to 4 | Lean, standard axioms (GaugeTurn, SuperZetaGauge, QuaternionJoin, FourPointGap) |
| Step 5 identifications | numerical (GRH predictions match the data; pointwise explicit-formula match) |
| Gap size is a zero statistic | follows from the explicit formula under GRH and linear independence; verified numerically |
| Q₈ root number +1, no central zero; cylinder readings = 13 low zeros + flipped bias | numerical: functional-equation consistency at 30 digits; pointwise match on 50.8 million primes |
| Exact criterion for a strict gap (both directions) | Lean: CrossingGap + GaugeTurn + QuaternionJoin |
| Choice-free strict gap at the class-address level | Lean (`class_address_gap_pos`) + character tables (C₄, S₃, Q₈, D₄, A₄, S₄) + S₄ classes read from primes (W8) |
| Admissibility of the class-address metric (Liu §32) | reduced exactly: equivalent in strength to Liu's Input 32.1 (see the final section) |


## The established answer (2026-12-23, final round)

**Can the prime cylinder give a strict four-point gap? Yes, and here is exactly when.**

1. **Negative side (Lean).**
   - Readings that commute or lie on a line give gap ≤ 0 (`collinear_gap`).
   - Four points with a coincident pair give gap ≤ 0 (`zero_pair_gap`). This covers class readings on any four S₃ elements (`class_reading_gap`).
   - Independent repainting at each prime removes every non-scalar reading (`GaugeTurn`).
2. **Positive side (Lean, any real inner-product space: the D-plane ℂ, ℍ ≅ ℝ⁴, class-address space).**
   - If x₀x₂ and x₁x₃ cross at a point that is not in line with x₀ and x₁, nor with x₀ and x₃, the gap is strictly positive (`crossing_gap_pos`).
   - If the segments merely cross, the gap is ≥ 0 (`crossing_gap_nonneg`).
3. **Choice-free level: needs no recorded axis and no place choice.**
   - The cylinder's class addresses are the character-table columns, and the Gram identity is column orthogonality. So distinct classes are at distance √(|C(g)| + |C(h)|). This is verified for C₄, S₃, Q₈, D₄, A₄ and S₄ (`numerics/class_address_gap.py`).
   - The gap is strictly positive whenever four classes have centralizer orders a < b ≤ c < d (`class_address_gap_pos`, proved from strict concavity of √).
   - **S₄ has such classes (3 < 4 ≤ 4 < 24), with gap 0.087. C₄, S₃, Q₈, D₄ and A₄ do not; their best gap is exactly 0.**
   - For the S₄ field x⁴ − x − 1 (disc −283), all five classes are read straight from factorization patterns mod p. Frequencies over 19,998 primes: 0.0402, 0.2506, 0.1252, 0.3328, 0.2512, against Chebotarev's 1/24, 1/4, 1/8, 1/3, 1/4.
   - So the strict gap is arithmetic, choice-free and independent of zeros.
4. **Averaged over primes, the gap's size is a zero statistic.** This holds for ℚ(ζ₅), S₃ and Q₈, where the readings match the explicit formula prime by prime.

**What this means for the four-point target.**
- **Where the gap is.** The cylinder supplies strict gaps at two levels:
  - the recorded plane, which the Super Zeta readout fixes and whose leftover symmetry the Dottie turn generates;
  - the choice-free class-address geometry, for Galois groups with the centralizer pattern above, such as S₄.
- **Why S₃ and Q₈ fall short at the choice-free level.** S₃ has too few classes, and Q₈'s centralizers are too uniform. For these groups the gap needs the recorded axis.
- **What would turn this into an independent route to zeros.** The gap would have to enter Liu's argument as the static geometry of points 2 and 3, not through prime-averaged samples. Whether the class-address distance satisfies Liu's admissibility axioms (§32) is the next precise question. It is now a finite check on a fixed metric, not a search.


## Admissibility in Liu's sense: the exact status

Liu's admissible valuations F(T; y) (§32) are monotone under restriction and under the approximate order ≼_a, additive under ⊗, invariant under grouping legs, zero at coincident positions, and satisfy F(S+T) ≤ max(F(S), F(T)) + F(D(2)). The pair distance is d(u, v) = F(D_uv(2))/log 2.

1. **Liu's equivalence (his Theorem 50.4, with separation proved in §50).** An admissible F with a strict normalized gap exists **if and only if** Input 32.1 (the crossing lower bound) holds with some exponent δ > 0. Liu proves Input 32.1 by Theorem 91.2, which is tensor geometry. By Nick's rule of 21 December, no part of our Lean formalization may rest on it.
2. **Every necessary condition we can extract holds.** Liu's §52–53 (the symmetric-power identity (311), the eight-point inequality (315), Lemma 52.B) force the pair distance of an admissible F, extended along geodesics, to obey the parallelogram law, so it must be Euclidean. The class-address metric is Euclidean by construction. Its Gram eigenvalues on the S₄ four classes are 4, 9 and 28, all positive (`numerics/class_address_planarity.py`).
3. **It is outside the quantum-functional family.** *(Corrected: an earlier version said "the known admissible family". Liu's own planar valuation is a non-star admissible valuation; it is built through Theorem 91.2.)* Quantum-functional-type valuations, with entropy weights θ on positions, have star pair distances θ_u + θ_v, which have gap exactly 0. The class-address metric is the square root of a star metric with θ = centralizer orders. Under a < b ≤ c < d it is **not** a star metric (`CrossingGap.class_address_not_star`, Lean, standard axioms).
4. **It is not a copy of Liu's plane.** The four S₄ class addresses span three dimensions: the squared Cayley–Menger 3-volume is 28 > 0. So the metric cannot be placed isometrically in ℝ², where Liu's Corollary 91.3 valuation lives. Its 2D linear projections would be admissible as pullbacks of that valuation; pullback along position maps is how Liu himself extends F in Prop. 51.1. But that route imports Theorem 91.2.

**Conclusion.**
- The class-address metric passes every necessary test available without the tensor geometry: it is Euclidean, choice-free, independent of zeros, and has a strict gap.
- *(Corrected 2026-12-23; see ADMISSIBILITY-AUDIT.md.)* Two statements must be kept apart:
  - **E**: some admissible valuation has a strict gap.
  - **X**: our particular metric extends to one.
- X implies E. E implies the field-free statement (M) by an elementary argument (`AdmissibleSkeleton`, Lean). (M) together with Liu's Input 32.2 gives E (his Prop. 32.4). The earlier claim that X "is equivalent to Input 32.1 by Theorem 50.4" conflated X with E, and it rested on our notes of Theorem 50.4 rather than a re-check of its text.
- The remaining problem is located precisely, but it is two problems, not one. The cylinder now supplies a concrete, arithmetic, choice-free candidate metric for it, where before the only candidate was the Euclidean plane of the tensor geometry.
- *Status of item 4's pullback remark: our reading of Liu's definitions, not checked in Lean.*

### For comparison only: with Liu's Corollary 91.3 assumed

*This uses the tensor geometry and is outside every Lean file, per Nick's rule of 21 December.*
- Suppose Liu's admissible planar valuation exists (his Corollary 91.3). Pulling it back along the best 2D projection of the four S₄ class addresses gives an admissible valuation with normalized gap **0.4093**. The square's value, which Liu shows is attained in the plane, is √2 − 1 = 0.4142 (`numerics/class_address_projection.py`).
- So once a planar valuation is available, the cylinder's choice-free S₄ geometry nearly saturates Liu's optimal four-point constant.
- Averaging known valuations gives star metrics again, with gap 0. A strict gap needs a genuinely new, non-linear point of the spectrum.

### Final status of the combined answer

| Question | Answer | Basis |
|---|---|---|
| Can the cylinder give a strict four-point gap? | Yes, exactly for non-degenerate crossing quadrilaterals of readings | Lean (CrossingGap, GaugeTurn, QuaternionJoin) |
| What role do the quaternion turn, Super Zeta and Dottie play? | The turn records the axis; the Super Zeta readout is invariant exactly under turns about it; the Dottie fold generates those turns | Lean (GaugeTurn, SuperZetaGauge) |
| Is there a gap with no choice at all? | Yes, at the class-address level when centralizer orders satisfy a < b ≤ c < d (S₄: 0.087); not for S₃, Q₈, D₄, A₄ or C₄ | Lean + character tables + W8 |
| Does prime-averaged data give a gap independent of zeros? | No; its size is a zero statistic | numerical (ℚ(ζ₅), S₃, Q₈ explicit-formula matches) |
| Is the class-address metric admissible in Liu's sense without the tensor geometry? | Open. It splits into (M) (field-free; forced by any strict-gap valuation; gives E with Input 32.2) and the extension question X. Every condition is evaluated in ADMISSIBILITY-AUDIT.md | Lean (AdmissibleSkeleton) + Liu §32 text |
| Q₈ central zero? | None: W(ρ) = +1, L(½, ρ) = 0.7088 | numerical |

The one item that is not closed is a single named statement: Input 32.1 by a route that avoids the tensor geometry. Its strength is that of Liu's Theorem 91.2. Nothing in this session proves it, and it should not be treated as proved.

### Addendum: the two nilpotent directions (Lean, `lean/NilpotentJoin.lean`, 5 theorems, standard axioms)

Nick's NilpotentCutoff reads with ε² = 0 along the cutoff. For pure readings its ε-part is the **aligned** part, L = 2⟨x, y⟩ (`jet_cross`), and min{H(x+y), H(x−y)} = D − |L| (`reflect_min`). Repainting reads with ε² = 0 along the gauge, and its ε-part is the **turn**, x × y (GaugeTurn).

Lagrange's identity splits the product of the norms exactly between the two: (L/2)² + ‖x × y‖² = ‖x‖²‖y‖² (`aligned_turn_split`). So the cost of the worse orientation satisfies |L| ≤ 2‖x‖‖y‖ (`worse_cost_le`), with equality **exactly when the turn vanishes** (`worse_cost_eq_iff`).

The idle turn is therefore what lowers the price of the worse sign in Nick's cutoff test. That is the same quantity whose control at late stages NilpotentCutoff.md lists as open ("|L| ≤ 1 + D for all rows").
