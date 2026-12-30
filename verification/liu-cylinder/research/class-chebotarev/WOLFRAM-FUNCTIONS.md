# Wolfram functions built from scratch: running log

This log is kept for later publication. Each entry records the script's purpose, inputs, method,
validation, outputs and status. All of it runs locally on Wolfram Engine 15.0 (`wolframscript -file <name>.wls`)
and uses no Cloud credits. **Nothing here has been published or sent anywhere.** Publication waits for Nick's go-ahead.

Conventions:
- scripts live in `wolfram/`; outputs sit next to them as `.out`/`.csv`;
- "Validated" lists only checks that were actually run.

---

## W1. `liu_mellin.wls`: Mellin multiplier of Liu's prime weight

- **Purpose.** To check Liu (arXiv 2612.04369) Lemma 115.A from the definition of his kernel. This is the weight behind the PaintLiu exchange form in `lean/PaintExchange.lean`.
- **Inputs.** None (symbolic).
- **Method.**
  1. W(y) = ∫₀^y (1 − (1−u)₊⁴)/u du, computed piecewise on (0,1] and [1,∞).
  2. F = 4 − W/y and b = y F′.
  3. M(z) = ∫ b(y) y^{−z} dy/y, assuming |Re z| < 1.
  4. The cylinder's box kernel (1 − e^{−Lz})/(Lz) is computed for comparison.
- **Validated.**
  - M(z) = 24/((1+z)²(1−z)(2−z)(3−z)) exactly (`Simplify` gives 0).
  - b ≥ 0 on (0,1] (`Resolve`).
  - μ = b dr/(4r) has mass 1. M(0) = 4 and M′(0)/M(0) = −1/6.
  - M has no zeros on |Re z| < 1. The box kernel has zeros at 2πik/L on Re z = 0.
- **Outputs.** `liu_mellin.out`.
- **Status.** Complete. F's closed forms match the Lean `PaintLiu.G` definitions after the change of variables y = eᵗ.

## W2. `count_rigidity.wls`: rigidity of prime counts in log-windows

- **Purpose.** To test cylinder Gaussianity and rigidity on prime counts beyond sieving range (Liu-bridge proposals P1 and P9).
- **Inputs.** Scale exponent (Y ≈ 10^exp, log-uniform over one factor of 2), sample count, and h ∈ {1/4096, …, 1}.
- **Method.** E_h(Y) = (log Y/√Y)·(π(Y) − π(Ye^{−h}) − (li Y − li(Ye^{−h}))). It reports the mean, the variance, Var/(h log Y) and the kurtosis. It uses `PrimePi`, which is exact.
- **Validated.**
  - At 10¹² with 1500 samples: Var/(h log Y) falls from 0.24 to 0.0018 as h goes from 1/4096 to 1. The variance is Brownian for small h and then saturates (rigid). The kurtosis is 2.45–3.11.
- **Outputs.** `count_rigidity.out`.
- **Status.** The 10¹² run is complete. The 10¹⁴ run was stopped by hand after its first line (0.209, kurtosis 2.93).
- **Known issue.** The printout wraps `NumberForm[...]` literally because `Print` was used inside a script. Cosmetic only.

## W3. `zeros_mod5.wls`: zeros of Dirichlet L-functions mod 5

- **Purpose.** GRH check for ℚ(ζ₅). The zeros feed `numerics/grh_predict.py`, which predicts the cylinder's character variances.
- **Function.** `findZeros[j, T, step]`:
  1. scan |L(½+it, χ_j)| on [−T, T];
  2. take each local minimum below 0.5 as a seed for `FindRoot` in the complex s-plane (WorkingPrecision 20);
  3. keep roots with |L| < 10⁻⁸;
  4. remove duplicates.
- **Inputs.** j (Wolfram's `DirichletCharacter[5, j, ·]`: 1 trivial; 2 and 4 the complex conjugate pair; 3 quadratic), T = 300, step 0.02.
- **Validated.**
  - 427 zeros for j = 2 and 429 rows for j = 3. One j = 3 row is the trivial zero s = 0, which `grh_predict.py` filters out.
  - Every non-trivial zero has |Re s − ½| < 4·10⁻¹³.
  - j = 4 mirrors j = 2 exactly, as conjugation requires.
- **Outputs.** `zeros_mod5_chi2.csv`, `_chi3.csv` and `_chi4.csv` (columns Re, Im).
- **Status.** Complete. Two fixes for a published version:
  - The seed filter does not reject s = 0. W4 adds |Re − ½| < 10⁻⁶.
  - The character-index comment was corrected on 2026-12-23.

## W4. `zeros_mod23.wls`: zeros of L(s, (−23/·))

- **Purpose.** To get the quadratic (sign-character) factor of the S₃ field x³ − x − 1 (disc −23), for the S₃ gap test. For the cubic field K = ℚ(α), ζ_K = ζ·L(s,ρ). For its Galois closure L (the sextic), ζ_L = ζ·L(s,χ₋₂₃)·L(s,ρ)².
- **Method.** As in W3. It picks the unique quadratic character mod 23 automatically and also requires |Re − ½| < 10⁻⁶.
- **Validated.**
  - Index j = 12; χ(2) = +1, which agrees with (−23/2) = +1 since −23 ≡ 1 mod 8.
  - 254 zeros with |t| ≤ 150, all with |Re s − ½| < 1.7·10⁻¹³. The lowest are t = 2.8713 and 4.2152.
- **Outputs.** `zeros_mod23_quad.csv` and `zeros_mod23.out`.
- **Status.** Complete.

## W5. `artin23.wls`: Artin L(s, ρ) of the S₃ field x³ − x − 1 (built from scratch)

- **Purpose.** The 2-dimensional Artin L-function of the S₃ field. Wolfram has no built-in for it. ρ is S₃ acting on the cylinder's triangle of corner marks (`CylinderQuaternionCorners.lean`), so the sextic Galois closure has ζ_L = ζ·L(s,χ₋₂₃)·L(s,ρ)², and the cubic field has ζ_K = ζ·L(s,ρ).
- **Functions.**
  - `artinCoeff[n]`: a_p = 2, 0 or −1 as x³ − x − 1 has 3, 1 or 0 roots mod p, and a₂₃ = 1. Prime powers come from the Hecke recursion a_{p^{k+1}} = a_p a_{p^k} − χ(p) a_{p^{k−1}}, and the coefficients are multiplicative.
  - `ArtinLambda[s, m]`: Λ(s) = (√23/2π)^s Γ(s) L(s), from the smoothed approximate functional equation Σ a_n (x_n^{−s} Γ(s,x_n) + x_n^{s−1} Γ(1−s,x_n)), with x_n = 2πn/√23 and root number 1.
  - `ArtinL[s]`.
- **Validated.**
  1. a_n equals the q-expansion of η(z)η(23z) for all n ≤ 400 (`True`). This is an independent check of the Frobenius coefficients against the weight-1 newform.
  2. At s = 2 the functional equation gives L(2,ρ) = 0.674799694647842. The Dirichlet series truncated at n = 2000 gives 0.674798478…, and the gap is the truncation of the series.
  3. Zeros for t < 40: 31, against a smooth count of 30.8. They match the Python finder (`numerics/artin23.py`) to below 10⁻¹¹ at low t.
- **Precision lesson (worth stating in any publication).** Each functional-equation term is about 1/t, while Λ is about e^{−πt/2}, so the evaluation needs roughly 0.68·t + 20 digits.
  - At machine precision the first version found 82 spurious "zeros" below 40.
  - The Python version (mpmath at 25 digits) drifts from about t = 36, by 1.5·10⁻³ at t = 39.7.
- **Outputs.** `artin23.out` and `artin23_zeros_t40.csv`.

## W5b. `artin23_zeros.wls T`: zeros of L(½+it, ρ) up to T at adaptive precision

- **Method.**
  1. Scan Z(t) = Re Λ(½+it)·e^{πt/2} at `Ceiling[0.7 t] + 25` digits, using m = ⌈(T+80)√23/2π⌉ terms and step 0.05 (`ParallelMap`).
  2. Refine each sign change with Brent's method.
- **Validated (T = 150).**
  - 179 zeros. The smooth Riemann–von Mangoldt count is 178.6; at T = 50 and 100 the counts are 42/42.05 and 106/106.16.
  - The smallest gap is 0.133, at t ≈ 127, compared with the step of 0.05.
  - Because the counts match, every zero up to 150 lies on the line. This is a numerical check, not a rigorous one: it uses no Turing method.
- **Outputs.** `artin23_zeros.csv` and `artin23_zeros.out`.
- **Possible improvement.** Rotating the integration contour, Λ(s) = Σ a_n (x_n^{−s} Γ(s, δx_n) + x_n^{s−1} Γ(1−s, δx_n)) with |δ| = 1, removes the cancellation (Rubinstein's method). Double precision would then suffice, so large-T runs could move to the GPU.

## W6. `q8_check.wls`: identifying a Q₈ field from factorization patterns

- **Purpose.** To confirm that f = x⁸ − 12x⁶ + 36x⁴ − 36x² + 9 has Galois group Q₈, the quaternion group, so the cylinder's quaternion paint can be tested on a field whose Galois group *is* quaternionic.
- **Method.**
  - `IrreduciblePolynomialQ`, and the factorization of the discriminant.
  - Frequencies of factorization patterns mod p (`FactorList[f, Modulus -> p]`) over 2997 unramified primes.
  - The 1⁸ frequency is 1/|G|.
- **Validated.**
  - f is irreducible, with disc = 2²⁴·3¹⁴.
  - The patterns 1⁸ : 2⁴ : 4² occur at 0.124 : 0.120 : 0.756. This gives |G| = 8, with one involution and six elements of order 4, hence Q₈. The GPU run on 50.8 million primes confirms 0.1250 : 0.1250 : 0.7500.
- **Known issues.**
  - `FactorList[f, Extension -> Root[f,1]]` returned False for "splits completely", which is wrong for a Galois octic, so it is not used.
  - `GaloisGroup` is unevaluated in Wolfram 15.0.
- **Status.** Complete as an identification. The Artin conductor and the root number of the 2-dimensional ρ are still to compute.

## W7. `q8_field.wls`: field data and conductor for Dedekind's Q₈ field

- **Purpose.** To get the inputs for L(s, ρ) of the quaternionic ρ: conductor, gamma factor, and ramified primes.
- **Method.**
  - `NumberFieldDiscriminant` and `NumberFieldSignature`.
  - The biquadratic subfield is identified from the Frobenius pattern: the Frobenius lies in {±1} exactly when (2/p) = (3/p) = 1.
  - The conductor of ρ comes from the conductor–discriminant formula d_K = 8·12·24·N(ρ)².
- **Validated.**
  - d_K = 2²⁴·3⁶ and the field is totally real (signature (8, 0)), so the gamma factor is Γ_ℝ(s)².
  - The pattern test for ℚ(√2, √3) agrees on all primes from 5 to 2741.
  - N(ρ) = 2304.
- **Used by.** `numerics/q8_lfunction.py`, which gives root number +1 and Λ(½) = 36.42.
- **Note.** A first draft of this script contained a syntax error, `NumberFieldSubfields[a]...`. It was rewritten before it was run, and the rewritten version is the one logged here.

## W8. `s4_classes.wls`: reading S₄ Frobenius classes with no place choice

- **Purpose.** To show that, for an S₄ quartic, the factorization pattern mod p identifies all five classes. The class addresses behind `CrossingGap.class_address_gap_pos` are then read straight from primes.
- **Validated.**
  - f = x⁴ − x − 1 has disc −283, which is not a square, and its cubic resolvent x³ + 4x − 1 is irreducible. So the Galois group is S₄.
  - Over 19,998 unramified primes the frequencies are 0.0402, 0.2506, 0.1252, 0.3328, 0.2512, against Chebotarev's 1/24, 1/4, 1/8, 1/3, 1/4.
- **Outputs.** `s4_classes.out`.
