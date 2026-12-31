# Part VI — short intervals and local prime sums

This supplement tracks Rows.tex 233–294 and Cells.tex 674–713 from the frozen continuous edition. It supersedes only the short-interval status in Coverage.md when there is a successful run below. The earlier eight accepted modules and their indices are unchanged.

## Prior work and method

Night prior BrunTitchmarsh and the engine search led to the archived GlobalTheory.Lin.brun_titchmarsh_const, described in Coverage.md. That source belongs to 4.33.1. No use was made of its artifacts. Mathlib 4.37.0 NumberTheory/SelbergSieve.lean has an abstract quadratic identity. Sieve.lean instead derives a specialized identity from the arithmetic functions and harmonic bounds in the shared Mathlib.

The unnormalized weights are g(k) = μ(k)/k and w(d) = d ∑_{d∣k≤z} μ(k/d) g(k). Thus w(1) = G = ∑ μ(k)²/k. This differs from the paper's normalized φ-weight. Divisor inversion and the totient expansion of gcd bound the main form by G. The harmonic estimate follows by writing n = d² k with squarefree k and bounding the reciprocal-square sum by two. For a translated interval (x,x+h] of natural endpoints the multiples error is at most one per pair. The resulting total squared detector is at most hG + z⁴. Choosing z = ⌊√⌊√h⌋⌋ and accounting for p ≤ z separately gives an upper bound 20h/log h for any prime subset.

For the real theorem the rounding interval starts at ⌊x⌋₊ − 1 (natural subtraction) and has length ⌈KH⌉₊ + 2. Both endpoints of [x,x+H] and negative left endpoints are allowed. The comparison p ≤ X² holds eventually for p ≤ cX with any fixed c. The hypotheses K ≥ 1, X^ν ≤ KH encode H ≫ X^ν. For fixed ν > 0 this also eventually gives H ≥ 1. The finite bound is 40(K+3)H/ν. The three-window corollary allows overlaps.

## Evidence

Only logs ending exit=0 with standard printed axioms count as accepted checks. Compilation uses the shared Lean 4.37.0 gate. This is local kernel checking with the indicated imports. No separate clean replay or transitive independence audit is asserted.

- **Accepted §81.1 Rows-sieve** — Sieve.lean, Sieve5.log exit=0, nine standard reports. Mathlib only, exact imports in lines 1–7. OrbSieve30.log_G (45), invert (119), main_form (149), pair_bound (226), square_bound (253), prime_count (296), weight (337), rows_sieve (378), corners (401). Real endpoints are included. The paper's asymptotic claim is given here in explicit finite uniform form. The proof does not assert the paper's particular intermediate normalization.

## Local tent bounds and interpolation

SieveBend.lean uses Sieve and Mean (with Chain preceding Mean in the input libraries). SieveBendInputs.json records the ordered producer libraries and receipts. Each producer's source and .olean hashes and dependency list were matched before checking. SieveBend3.log is the retained successful run.

- Rows.tex 263–294, §81.2 Rows-bend and equation (317). OrbBend30.edge_mass, local_fit, global_fit and local_bound derive the tent's local affine approximation in Y starting at X. The active set is an arbitrary finite prime subset. global_fit gives |U(X)| ≤ 640X and |B(X)| ≤ 1280 for X ≥ 4. local_bound uses the exact corners of P(Y/p), including equalities. The proof continues one linear piece at Y=X, so the same estimate handles both interpolation and extrapolation. pow_control, z_bound, row_fit, bend and bend_all convert to relative span T with Y=X(1+t)^s and t∈[0,T]. The coefficients must be bounded in magnitude by K. The factor is 1+2K. Larger spans use the global bound. error_general and error_fast specialize X = aR^s, T = g/R and give the claimed two rates. The sharper rate assumes s>1 and g≥1. support handles the full p>23 sum over an arbitrary splitting predicate, with a single finite set of primes for all Y≤2X. This matches SplitWeights.tex 44–47 without needing a density theorem. These results also supply the z_m = O(1) estimate used at Rows.tex 349.
- Cells.tex 674–713, equation (352). OrbBend30.cell gives a uniform fit in y∈[0,1] on x exp(δy), with error (32000+|b|)√x δ² + 7680δ for x≥4 and 0≤δ≤1/2. It uses ν=1/2 throughout, enlarging the corner windows by √x. crossing_prime applies the existing OrbMean30.Crossing.crossing to this actual prime sum for δ>0 and d≥1. There is no affine-fit hypothesis left in crossing_prime. The normalized coordinates use a finite prime set, with the constant depending on the chosen slope b. 

## Original variables

SieveExtra.lean, SieveExtra2.log exit=0, eight standard reports. Imports SieveBend using SieveExtraInputs.json. The same source, .olean and import-order checks were applied.

- OrbBend30.rows_bend (13) recovers Rows.tex 263–294 directly for the infinite sum over p>23 with an arbitrary splitting criterion. A,R,s>0, A R^s ≥ 4, 0<ν≤1. The three points are R+tᵢ with shifts in [0,g]. The bound is (1+2K) error(s,ν,A R^s,g/R) for coefficients 1−a,a with magnitudes ≤ K. Use K=1 for interpolation. OrbBend30.separated (110) gives both bounds and the affine identity for extrapolation when g>0 and g≤K|t₁−t₀|. SieveBend.lean’s error_general and error_fast supply the two explicit rates (namespace OrbBend30).
- OrbBend30.cell_scale (40) uses δ=s log(1+1/m), m≥1 real, s>0. OrbBend30.cells_local (133) proves Cells.tex equation (352) at t_m=s log m for the infinite split-prime sum and any b. Its finite thresholds are 2s≤m, 4≤m^s. The error is at most ((32000+|b|)s²+7680s) times m^(s/2−2) for s≥2 and the same constant for s<2.
- OrbBend30.moments (78), crossing_coordinates (89), pull (170), crossing_integrals (176) establish the exact change of variables and two-coordinate bound for an arbitrary finite prime subset. The left side is the absolute integral of (1−w(dv))G divided by √d. The coordinates use the original integrals on [log x,log x+δ]. The error terms are proportional to δ³|C₀|, δ²|C₀−C₂|, and δ⁴ cellError, with explicit numerical constants. Assumptions x≥4, d≥1 and 0<δ≤1/2 cover the asymptotic cell regime. The discrepancy uses the integral of the difference, and does not assert the other projection formulas or an equivalence for the full budget.

## Full crossing discrepancy

SieveCross.lean imports SieveExtra. SieveCrossInputs.json records the full producer list. SieveCross1.log exit=0 gives one standard report. OrbBend30.cells_crossbound (8) applies the integral estimate to the full infinite split-prime tent under the same thresholds x≥4, d≥1, 0<δ≤1/2, arbitrary slope b and splitting predicate. For Cells.tex 651–663 this proves the bound on the discrepancy integral. Every strict crossing satisfies d≥1. The finite thresholds cover all sufficiently large cells for fixed s>0. Use cell_scale for the stated two regimes and fix the paper's slope for the implied constant. The surrounding equalities with projected weights and full budget consequences have separate obligations. This supplement does not upgrade the rest of Part VI.

## Manifest

SieveChecked.json lists the four new accepted modules with source and final-log digests and all 32 standard axiom reports. Together with Checked.json this gives 12 local modules and 95 reports. Earlier numbered attempts and *Draft.txt files are excluded. The number counts printed declarations, including intermediate lemmas, and is not the number of paper results.

