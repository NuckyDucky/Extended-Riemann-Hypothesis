# The four-point gap test, round 1 (2026-12-23)

**Question.** Can the cylinder supply an *admissible* tensor valuation F whose pair distance
d(u,v) = F(D_uv(2))/log 2 has a strict four-point gap
gap = d02 + d13 − max(d01 + d23, d03 + d12) > 0?

"Admissible" is Liu's §32 notion: monotone under restriction and under his approximate order
modulo ℤ, additive under ⊗, invariant under grouping legs, zero at coincident positions, and
satisfying F(S+T) ≤ max(F S, F T) + F(D(2)).
- If such an F exists, the cylinder replaces the tensor geometry's crossing input.
- Liu's own F with a gap exists only through his non-constructive separation argument
  (§50, from Thm 91.2).

**Correction to earlier notes.** Liu §83.6 proves two things:
1. A pseudometric satisfying the tree inequality (531) is a nonnegative sum of cut distances.
2. If (531) held for *all* cubic valuations, X_n would have cheap dyadic expansions (Prop. 83.1);
   Part VII rules this branch out.

It does **not** say that structures built from the dyadic window tree are tree-like. That was a
proposal in the agent notes (P11), and I wrongly repeated it as Liu's result.

## Calibration (Lean, `lean/FourPointGap.lean`, passes with the standard three axioms only)

| Metric | Gap | Theorem |
|---|---|---|
| Star d(u,v) = θ_u + θ_v (entropy-weighted functionals on pair diagonals) | exactly 0 | `star_gap` |
| A single cut metric (one flattening's log-rank) | ≤ 0 | `cut_gap` |
| Quaternion corners ±i, ±j under the cylinder contrast √(−q²) | 4 − 2√2 > 0, normalized √2 − 1 | `corner_gap`, `corner_gap_pos`, `corner_gap_normalized` |
| Circulant square (cyclic quartic covariance geometry) | 2(o − a); > 0 iff V₁ > V₂ | `gap_circ`, `covariance_gap_pos_iff` |

So the explicit valuations known to be admissible (cut log-ranks, entropy functionals) give no
gap, while the cylinder's quaternion contrast sits exactly at Liu's extremal square. The open link
is admissibility: is the contrast geometry the pair distance of some admissible F the cylinder can
define?

## First cylinder measurement: covariance geometry (`numerics/gap_z4.py`, `gap_z4.out`)

ℚ(ζ₅) has group (ℤ/5)^× = ⟨2⟩ ≅ ℤ/4. Take the classes in square order 1, 2, 4, 3, the normalized
class readings E_g on log-windows of length h, and d(g,g′) = √Var(E_g − E_g′).
Primes up to 2·10⁸, 100 000 windows per range.

| Y range | h | normalized gap | V₁ (complex χ) | V₂ (quadratic χ) |
|---|---|---|---|---|
| 10⁶–10⁷ | 1/64 – 1/4 | −0.009 to −0.089 | ≈ V₂ | ≈ V₁ |
| 10⁶–10⁷ | 1 | **+0.057** | 0.81 | 0.43 |
| 2·10⁷–2·10⁸ | 1/64 – 1/4 | −0.016 to −0.035 | ≈ V₂ | ≈ V₁ |
| 2·10⁷–2·10⁸ | 1 | **+0.060** | 0.83 | 0.51 |

**Reading.**
- On short windows the class readings form a near-regular simplex, which is tree-like: the
  characters act as independent with equal variance.
- At log-length 1 a small strict gap appears, steady across scales. It comes from the complex
  characters' readings varying more than the quadratic one's. Plausibly that is the
  low-lying zeros of the two L-functions; this was not checked.
- The cylinder's own geometry is therefore non-tree, but only weakly (0.06 against √2 − 1 ≈ 0.41).

**Caveats.**
1. This is a statistic of prime data, not an admissible valuation. Nothing here shows the
   covariance distance is a pair distance of the kind Liu needs.
2. If the gap comes from L-function zeros, using it to control zeros risks circularity.

## Next steps for round 2

- **Non-abelian sites.** Use the S₃ cross-section with its six slots and quaternion corners, where
  readings come from the regular action rather than from independent characters. Test whether
  the non-commutative join (the idle part) changes the geometry from a simplex toward a square.
- **Admissibility checks.** Take the contrast geometry as a candidate F on small tensors (pair
  diagonals, the crossing X_w for w = 1, 2) and check Liu's axioms that can be tested finitely:
  monotonicity under restriction, ⊗-additivity, and the addition rule.
- **Prop. 69.1.** In any planar valuation a diagonal at a set S costs
  (half-perimeter of conv S)·log m. Test whether a cylinder reader that copies one label to k
  corners costs the half-perimeter of their hull.

# Round 2 (2026-12-23, same session)

## Idle structure: the quaternion join (Lean, `lean/QuaternionJoin.lean`, standard axioms only)

Readings are now general pure quaternions x = ⟨0,a,b,c⟩ instead of ⟨0,0,0,x⟩.

| Theorem | Statement |
|---|---|
| `mul_pure` | x·y = −⟨x,y⟩ + x×y: real part minus the inner product, imaginary part the cross product (the "turn") |
| `commutator_pure`, `comm_iff` | x·y − y·x = 2(x×y), so two readings commute iff they are collinear |
| `lagrange` | ⟨x,y⟩² + \|x×y\|² = \|x\|²\|y\|²: each pair splits into an aligned part and a turned part |
| `contrast_pure` | contrast √(−x²) = Euclidean length |
| `fee_pos_iff` | the vector fee is positive iff (x·y).re > 0, i.e. the readings point apart |
| `line_gap`, `collinear_gap` | **readings that pairwise commute (collinear) never give a strict four-point gap** |

Consequence: any strict gap the cylinder gets from its readings must use non-commuting readings,
i.e. the cross-product (turn) part of the quaternion join, which the current paint never uses.

## GRH for ℚ(ζ₅): the covariance gap is a zero statistic

- **Zeros** (`wolfram/zeros_mod5.wls`, CSVs in `wolfram/`): all zeros with |t| ≤ 300 of the complex
  character (427) and the quadratic character (428) have |Re s − ½| < 10⁻¹². This is GRH verified
  numerically in that range. The lowest ordinates are 4.133 (complex) and 6.648 (quadratic).
- **Prediction** (`numerics/grh_predict.py`). By the explicit formula with GRH and linear
  independence of the ordinates,
  Var S_χ(h) = Σ_γ (1 + eʰ − 2e^{h/2} cos hγ)/(¼ + γ²), plus a tail beyond |t| = 300.

| h | V₁ pred | V₁ data | V₂ pred | V₂ data | (diag−side)/side pred | data |
|---|---|---|---|---|---|---|
| 1/64 | 0.0707 | 0.0693 | 0.0706 | 0.0733 | +0.000 | ≈ 0 |
| 1/16 | 0.193 | 0.189 | 0.191 | 0.192 | +0.003 | ≈ 0 |
| 1/4 | 0.468 | 0.432 | 0.432 | 0.436 | +0.020 | ≈ 0 |
| 1 | 0.816 | 0.825 | 0.489 | 0.512 | **+0.118** | **+0.115** |

The data column is (0.642 − 0.576)/0.576. The +0.060 reported in round 1 used the larger of the
two side pairings, which differ slightly in the data.

**Reading.** The cylinder's covariance geometry is fully explained by the zeros. The gap at h = 1
comes from the complex L-function having a lower first zero (4.13 against 6.65). This confirms the
round-1 circularity caveat: the covariance gap is produced by zeros, so it cannot be used to
control zeros.

It also gives the cylinder a direct GRH signature. A zero at β > ½ would add a term growing like
Y^{β−½} to S_χ, and the variance at fixed h would grow without bound with Y instead of staying at
the values above.

## The class-mass link is closed (Lean, `lean/FrobMass.lean`, standard axioms only)

| Theorem | Statement |
|---|---|
| `frob_exists` | at every place with e = 1 there is a Frobenius (Mathlib `IsArithFrobAt.exists_of_isInvariant`) |
| `frob_unique` | it is unique: two differ by an inertia element, and \|inertia\| = e = 1 (Mathlib `card_inertia_eq_ramificationIdxIn`) |
| `sum_mass` | if every place over p has e = 1, then Σ_g mass g p = 1 |
| `sum_primeWeight` | then Σ_g primeWeight g⁻¹ p = dLog p = (p−1) log p/p² |

So at unramified primes the class samples add up to the rational sample. `neg_complement` and
`fees_complement` (PaintVolumes) therefore apply to the actual Frobenius classes: one class's
deficit volume is at most the rational deficit plus the other classes' excess volumes.
Ramified primes are finitely many, and they are small enough to lie outside the cap's windows.

## Round 2, continued: the spire clock and the class samples (Lean, `lean/FrobMass.lean`)

| Theorem | Statement |
|---|---|
| `orderOf_frob` | at an unramified place, **order of the Frobenius = residue degree f**. The proof: `stabilizerHom` sends the Frobenius to x ↦ x^p, it is injective because inertia is trivial, and Mathlib's `orderOf_frobeniusAlgEquivOfAlgebraic` gives the order |
| `log_card_residue` | log #(𝓞K/v) = (order of Frobenius)·log p. **Liu's residue entropy f·log p is the spire clock's order times log p.** His compensating window of log-length (f−1)·log p is therefore (clock order − 1)·log p |
| `sum_samples` | if every prime whose window contains u is unramified, Σ_g sample_g(u) = Σ_p (p−1) log p/p²·1[window] − h: the class samples add up to the rational sample. This supplies the total for `neg_complement` on the actual classes |

All seven FrobMass theorems use only [propext, Classical.choice, Quot.sound].
OpenAI items used: the definitions `mass`, `IsFrob`, `frobPlaces`, `pPlaces`, `FinPlace`, `Xval`, `dLog`,
`primeWeight`, and the lemma `sum_weight_pPlaces`. Tensor geometry: none.

## Round 3: cap-level complement and the S₃ field x³ − x − 1 (disc −23)

### Lean: `lean/CapComplement.lean` (assembled by `assemble_cap_complement.py` from PaintVolumes + FrobMass; standard axioms)

| Theorem | Statement |
|---|---|
| `neg_congr` | the deficit volume N depends only on the sample on (l, r] |
| `cap_complement` | if the primes in the windows over (l, r] are unramified, N(sample_g) ≤ N(rational sample) + Σ_{c≠g} P(sample_c) |
| `cap_fees_complement` | the same bound for the quaternion fee volume 𝒜_g = min(P_g, N_g) |

This is Liu's complement step (1199)→(1200), now stated for the cap's own Frobenius-class samples.

### GRH for the S₃ field: the readings are the explicit formula, pointwise

- **Zeros.**
  - L(s, (−23/·)): 254 zeros with |t| ≤ 150, all with |Re − ½| < 2·10⁻¹³ (W4). The lowest is at 2.871.
  - L(s, ρ): 179 zeros on the line for 0 < t ≤ 150, matching the smooth count of 178.6 (W5b). The lowest is at 5.116.
- **Chebotarev on 11.08 million primes up to 2·10⁸** (`numerics/s3_readings.py`): identity 0.1666, transposition 0.5000, 3-cycle 0.3334.
- **Pointwise test** (`numerics/s3_pointwise.py`). The test compares, for each sampled Y, the cylinder reading S_χ(Y) = √Y Σ χ(p)(p−1)log p/p² over (Ye^{−h}, Y] with
  −ν(e^{h/2} − 1) − Σ_{|γ|≤150} Y^{iγ}(1 − e^{h/2}e^{−ihγ})/(iγ − ½).
  - The first term is the prime-square term. Its coefficient ν = average of χ(g²) = 1 is the Frobenius–Schur indicator: both characters are real.
  - The second term is the zero sum, assuming GRH.

| h | χ | corr(data, pred) | RMS data | RMS residual | mean data | mean pred |
|---|---|---|---|---|---|---|
| 1/16 | sign | 0.944 | 0.55 | 0.18 | +0.004 | −0.003 |
| 1/16 | ρ | 0.907 | 0.59 | 0.25 | −0.024 | −0.019 |
| 1/4 | sign | 0.978 | 0.89 | 0.18 | −0.057 | −0.059 |
| 1/4 | ρ | 0.972 | 1.02 | 0.24 | −0.130 | −0.120 |
| 1 | sign | 0.989 | 1.64 | 0.23 | −0.658 | −0.664 |
| 1 | ρ | 0.957 | 1.20 | 0.31 | −0.570 | −0.535 |
| 2 | sign | 0.976 | 2.24 | 0.36 | −1.492 | −1.479 |
| 2 | ρ | 0.966 | 2.44 | 0.45 | −1.711 | −1.652 |

The residual is the predicted contribution of the zeros above 150. At h = 1 the tail estimate (1+eʰ)/π·(d(log(T/2π)+1) + log q)/T gives RMS 0.24 for the sign character (d = 1) and 0.30 for ρ (d = 2). The measured residuals are 0.23 and 0.31.

**Reading.**
- Each reading of the S₃ cylinder is reproduced, sample by sample, from the zeros on the line.
- The means are not noise. They are −ν(e^{h/2} − 1), the Frobenius–Schur indicator showing up through prime squares, which is the cylinder's version of Chebyshev's bias.
- A zero off the line would add a term of size Y^{β−½} that the zeros on the line cannot reproduce. The residual would then grow with Y, so this pointwise residual is the cylinder's GRH test statistic.

### The four-point test for S₃ (open, with the reason)

S₃ has three conjugacy classes, so class functions give only three points, and the pairwise readings above all commute. `collinear_gap` says commuting readings give no strict gap.

The non-commuting test needs the actual group element at each prime, not just its class. The cylinder's corner-mark path does carry that element: `path_recovered_from_one_label` and `unique_word_for_slots` in `CylinderQuaternionCorners.lean` (ERH-Local checkpoint) choose it through the orientation inherited from earlier primes. The next step is to compute that ordered path numerically and run the quaternion corner readings cornerMark(g_p·slot) through the four-point gap.

## Round 4: repainting, the nilpotent turn, and the quaternion group as a Galois group

### Lean: `lean/GaugeTurn.lean` (all 7 theorems use standard axioms only)

Nick (2026-12-23): "the prime cylinders mappings are somewhat arbitrary, since we can assign any
quaternion paint structure to any prime, including some error w^n = 0". The Lean path agrees: each
Frobenius element comes from a `Classical.choice` of places (`PrimeHornOrderedPath.chooseSexticPlaces`),
and `reverse_steps_preserves_net` shows the block net ignores flipped steps.

| Theorem | Statement |
|---|---|
| `dmul_assoc`, `gauge_inverse` | dual quaternions a + εb (ε² = 0) as pairs; 1 − εX inverts 1 + εX |
| `gauge_first_order` | repainting a reading by 1 + εX gives exactly q + ε(Xq − qX) |
| `gauge_pure` | for pure readings the ε-part is 2·(X × q). **The nilpotent part of a repainting is the turn** |
| `invariant_pure_iff` | a pure reading that no infinitesimal repainting moves is 0, so only scalar parts survive independent per-prime repainting |
| `global_gauge_dist` | one common repainting u(·)u⁻¹ of all primes keeps every ‖x − y‖², so Euclidean four-point geometry (corner gap √2 − 1) survives it |
| `zero_pair_gap` | in a pseudometric, if two of four points are at distance 0 the gap is ≤ 0 (all six pair positions) |
| `class_reading_gap` | readings through conjugacy classes, on any four S₃ elements, give gap ≤ 0 (pigeonhole over 3 classes) |

**Reading.**
- There are two kinds of repainting.
  - Independent repainting at each prime removes everything except the scalar parts. These are class readings, which commute, so they give no gap (`collinear_gap`, `class_reading_gap`).
  - One common repainting of all primes preserves the whole Euclidean geometry.
- So a strict four-point gap must come from paint that is tied across primes. Your `hidden_axis_ambiguity` and `recorded_axis_recovers` already say the axis has to be recorded. GaugeTurn shows that what an unrecorded axis loses is exactly the turn, at first order through the nilpotent part.
- **Idle nilpotent work found locally (to develop, not discard):**
  - `tmp/xi-git/verification/liu-cylinder/research/hankel/NilpotentCutoff.{md,lean}`: the dual-number reading H(u+εv) = H(u) + εL with min{H(u±v)} = D − |L|. This is the join/fee identity with |L| as the fee.
  - `PairGap.md` / `PairGapRecurrence.lean`: a nilpotent shift with N^{2n+1} = 0.
  - `work/lean-night/quaternion/forward/GreenDualZero.lean`.

  The ε-part in NilpotentCutoff is the same object as the ε-part in `gauge_first_order`: a first-order cross term whose absolute value is the price of the worse orientation.

### Q₈, the quaternion group, as a Galois group: f = x⁸ − 12x⁶ + 36x⁴ − 36x² + 9

- **Identification** (W6 `wolfram/q8_check.wls` and the GPU run).
  - f is irreducible, with disc(f) = 2²⁴·3¹⁴.
  - Over 50.8 million primes up to 10⁹, the Frobenius frequencies are: identity 0.1250, central −1 0.1250, order 4 0.7500.
  - So the group has order 8, one involution and six elements of order 4. That is Q₈.
- **Readings** (`numerics/q8_readings.py`, torch on the RTX 4070 Ti SUPER, 124 s up to 10⁹).
  - The 2-dimensional representation is quaternionic, with Frobenius–Schur indicator ν = −1.
  - The prime-square term therefore flips Chebyshev's bias: mean S_χ → +(e^{h/2} − 1) if L(½, ρ) ≠ 0. Each zero at s = ½ subtracts 2(e^{h/2} − 1).
- **Data at h = 1.** The prediction with no central zero is +0.65; with a simple central zero it is −0.65.
  - Means over twelve quarter-decade bins from 10⁶ to 10⁹ swing between −2.1 and +5.2, which points to low-lying zeros.
  - The three-decade average is about +1.0, and the last decade's average is +2.2.
  - The sign so far favors no central zero. This is **not decisive**: the low zeros of L(s, ρ) dominate at these scales.
- **Next.** Compute the Artin conductor of ρ at 2 and 3 and the root number. Then compute the zeros with the W5 method and run the pointwise test, as was done for S₃.

## Round 5: synthesis and the Q₈ answer

- `lean/SuperZetaGauge.lean` (8 theorems, standard axioms):
  - The Super Zeta readout D = jQk − kQj is invariant exactly under turns about i.
  - The Dottie return at L* = i e^{−sin d} is such a turn and leaves D unchanged.
- Q₈ (Dedekind's field, conductor 2304):
  - W(ρ) = +1 and L(½, ρ) = 0.7088 ≠ 0. The lowest zero is at t = 1.5045.
  - The cylinder readings match the explicit formula built from 13 low zeros (correlation 0.931; bin means within about 0.25; residual 1.02 against a predicted tail of 1.04).
- See `SYNTHESIS.md` for the combined answer.

## Round 6: the criterion (Lean, `lean/CrossingGap.lean`, 5 theorems, standard axioms)

- `crossing_gap_pos` / `crossing_gap_nonneg`: crossing diagonals in any inner-product space give a gap > 0 when non-degenerate, and ≥ 0 in general.
- `class_address_gap_pos`: class-address distances √(c_i + c_j) give a strict gap when the centralizer orders satisfy a < b ≤ c < d.
- S₄ is the first group checked that satisfies this (gap 0.087). C₄, S₃, Q₈, D₄ and A₄ do not (`numerics/class_address_gap.py`).
- S₄ classes come straight from primes (W8).
- See SYNTHESIS.md, "The established answer".

## Round 7: admissibility status

- `class_address_not_star` (Lean): the class-address metric is not a star metric, so it is not a quantum-functional distance.
- `numerics/class_address_planarity.py`: the metric is Euclidean (Gram eigenvalues 4, 9, 28) but not planar (squared 3-volume 28).
- By Liu's Theorem 50.4, an admissible F with this strict gap is equivalent in strength to Input 32.1. See SYNTHESIS.md, "Admissibility in Liu's sense".
