# Audit of the proof of `Obstruction`: the smallest imported statement

*2026-12-23, at Nick's request: trace the proof of `RootedPrice.Obstruction` recursively, find the smallest indispensable imported theorem, classify our own candidate results, verify the θ = ½ transfer against the real bounds, and state the smallest unproved arithmetic statement. No ERH, tensor geometry, spectral height inequality or OpenAI Diagonal theorem is assumed.*

## 1. The dependency chain (read from the source and printed from the compiled library)

| Object | Exact content | Owner |
|---|---|---|
| `RootedPrice.Fit A D w` | an injective code into cylinder words; ∃ r ≤ 2^{⌊w/D⌋} **binary** terms (`Crossing.Term`, u + v ≤ w), integers \|c_i\| ≤ 2^{(2A+9)w}, with \|crossing − Σ 2^{−(A+9)w} c_i·contract_i − 2^{Aw}z\| ≤ 2^{−Aw} | Nick |
| `RootedPrice.Obstruction` | ∃ A, D > 0 such that ¬Fit A D w for infinitely many w | Nick |
| `RootedPrice.local_rule` | Fit A D w ⇒ a crossing-rule instance at (A, D, C = 2A + 9) | Nick (uses OpenAI's `Term` definition) |
| `RootedPrice.obstruction (nc : NoCrossing) : Obstruction` | by contradiction through `local_rule` | Nick |
| **`Diagonal.NoCrossing`** | class with one field `impossible : ¬CrossingRule` | **OpenAI** |
| **`Diagonal.CrossingRule`** | ∀ A, ∀ D > 0, ∃ C, for all large w: ∃ r ≤ 2^{⌊w/D⌋} terms with `Small C` (\|e\| ≤ Cw, **integer** table entries ≤ 2^{Cw}) such that ∀ labels ∃ z: \|1[x₁=x₃ ∧ x₂=x₄] − Σ 2^{e_i}·contract_i − 2^{Aw}z\| ≤ 2^{−Aw} | OpenAI (definition) |
| `Term.contract x₁ x₂ x₃ x₄` | Σ_{i,j,a,b} t₁(x₁,i,b)·t₂(x₂,i,a)·t₃(x₃,j,a)·t₄(x₄,j,b) | OpenAI (definition) |
| proof of NoCrossing | `NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep` (`AxisPriceLaws.noCrossing`), ending in `diagonal_impossible : HostDiagonal → PhaseA → PhaseB → False` | OpenAI. A circuit-diagonalization argument: panels, open lifts, sparse genus, separators, compression, Phase A, recut, scale, host |
| `Rooted.matrix_obstruction` | inlines that chain directly | Nick, on OpenAI's chain |

Nick's own `interfaces/AxisInterfaces` (README) had already made this input explicit. The packed proof becomes `NoCrossing → MirrorBound → ERH`, and removing NoCrossing drops **74** OpenAI proof modules specific to it.

**The smallest indispensable imported theorem is `NoCrossing` (= ¬CrossingRule).** Nothing smaller is imported along this path: `obstruction` uses only NoCrossing and Nick's `local_rule`.

## 2. Obstruction and NoCrossing are equivalent up to elementary conversion

- **NoCrossing ⇒ Obstruction.** This is `RootedPrice.obstruction` (Nick, in Lean).
- **Obstruction ⇒ NoCrossing.** Suppose CrossingRule. For given (A, D), apply it at (A, 2D) to get C and, for large w, r ≤ 2^{⌊w/2D⌋} integer-table terms.
  - Expand each table entry (\|entry\| ≤ 2^{Cw}) in signed binary digits (`DyadicOrder.signed_digits`, Lean). `contract` is multilinear in its four tables, so each term becomes at most (Cw + 1)⁴ binary terms with weights 2^{e + k₁ + k₂ + k₃ + k₄}.
  - Terms with weight ≥ 2^{Aw} are integer multiples of 2^{Aw} and vanish modulo 2^{Aw}ℤ.
  - Normalize the rest to the common denominator 2^{−(A+9)w} (`DyadicOrder.normalize`, Lean). The added error is ≤ 2^{w/2D}(Cw + 1)⁴·2^{2w}·2^{−(A+9)w}, below 2^{−Aw}/2 for large w. The coefficients are ≤ 2^{(2A+9)w}.
  - The count is 2^{w/2D}(Cw + 1)⁴ ≤ 2^{⌊w/D⌋} for large w. The encoding is free (any injective code, `crossing_eq`).
  - So Fit A D w holds eventually, for every (A, D), i.e. ¬Obstruction. *Status: argument written here, built from two Lean lemmas; the assembly itself is not yet one Lean theorem.*
- **The tolerance needs a check.** CrossingRule's tolerance is 2^{−Aw}, and Fit's is also 2^{−Aw} (unscaled form). The normalization adds at most half of it, so CrossingRule must be applied at tolerance 2^{−Aw−1}, i.e. with A + 1 in place of A. That only shifts constants (CrossingRule quantifies over all A).

**Consequence.** Through the bridge, the smallest unproved statement is NoCrossing at a single (A, D). Since Obstruction(A, D) ⇒ (M) at L = 4D, one pair suffices.

## 3. Exploiting the freedom in (A, D)

Making the obstruction **easier** to prove pushes toward:
- **large A:** a finer tolerance 2^{−Aw} and a larger modulus;
- **large D:** fewer allowed terms, 2^{⌊w/D⌋}.

Taking A and D huge is allowed. The bridge then gives (M) at L = 4D. **(M) is the same statement for every L** as far as the gap is concerned (any L with S_L ⋠_a T_L gives a strict-gap valuation, with Input 32.2), so nothing is lost by a large D. For comparison, Liu's Theorem 91.2 gives rate δ = 2/5, i.e. D = 3 would already suffice *if* Liu's bound were available. With complete freedom in D, the target is any exponential lower bound at all, however small the rate.

## 4. Our own results, classified against NoCrossing

> **Correction (2026-12-24).** §4 overlooked Nick's independent `verification/cylinder-crossing/` program:
> - exact equivalent forms of `Obstruction` (`BalancedCounts`, `Collisions`, `Separation`, …);
> - the cut bound in the real modulo-ℤ regime (`CylinderCut.one_cut`) and the linear bound 2w+1 < 6r (`CylinderScale.linear`);
> - exponential bounds for low-rank faces, block-factorized lists and nonnegative sums.
>
> No existing result covers dense, unrestricted lists, so the conclusion that NoCrossing is not proved independently stands. See PRICE-CHAIN-MAP.md.


| Candidate | Exact | After elementary conversion | Conditional on an extra estimate | Incompatible |
|---|---|---|---|---|
| `AxisResidue.simultaneous`/`dyadic`, `AxisFejer`, `AxisTables` | | | | **Incompatible in direction.** They *construct* fits from a price comparison (the `direct` theorem, price ⇒ fit). They are upper-bound machinery, used in the contrapositive that a tree-like price would give fits |
| `RootedPrice.local_rule`, `RecoveryPrice.forget`/`join` | | **yes**: Fit ↔ crossing-rule instance, encodings | | |
| `DyadicOrder` (`signed_digits`, `normalize`, `truncate`), `ParameterMatch`, `SectorSplit`, `MultiSector` | | **yes**: the conversions Obstruction ↔ NoCrossing ↔ (M) | | |
| NilpotentCutoff, NilpotentJoin, RecoveryJet, CommonCutoff | | | the jets map to the resource side (`jet_digits`). A lower bound would need an invariant separating crossing from pairings | real-valued as stated |
| S₃ interval calculation through 2^{79} (s3-height) | | | | **Incompatible in quantifier.** It is a finite range for a different object (the cutoff G_n). NoCrossing needs failure for infinitely many w |
| Super Zeta readout / Dottie turn / class addresses (`SuperZetaGauge`, `CrossingGap`) | | | They supply strict-gap *geometry* (E/X side). They do not bound contraction counts | |
| Supplements fixed-pairing measurement (60 against 0) | | | a candidate invariant **if** it can be shown monotone under four-cycle contractions modulo ℤ. That is unproved, and is the natural place to look | |

**No existing independent result proves NoCrossing, even at a single (A, D).** Our infrastructure supplies every conversion around it, but not the lower bound itself.

## 5. θ = ½, checked against the actual bounds

Take a Fit-form approximation at θ = 2^{−Aw}: count r, weights 2^{−(2A+9)w}c_i (scaled form), coefficients \|c_i\| ≤ 2^{(2A+9)w}, tolerance 2^{−2Aw}. Multiply by 2^{Aw−1} (`ParameterMatch.half_from_small`, Lean). Then:
- **Count:** unchanged, r. Terms whose new weight c_i·2^{−(A+9)w−1} is an integer vanish modulo ℤ (contract is integer), so the count can only fall.
- **Coefficients:** unchanged; the common denominator becomes 2^{(A+9)w+1}.
- **Tolerance:** 2^{−2Aw}·2^{Aw−1} = 2^{−Aw−1}.

So "½X_w has no approximation modulo ℤ within 2^{−Aw−1} by ≤ 2^{⌊w/D⌋} such terms" implies ¬Fit A D w. Hardness at θ = ½ demands ruling out *coarser* approximations (error 2^{−Aw−1} instead of 2^{−2Aw}), so it is the stronger statement. **θ = ½ does not weaken the target.**

## 6. The smallest unproved statement, investigated directly

> **(N)** ∃ A, D > 0, ∀ C, for infinitely many w: no family of r ≤ 2^{⌊w/D⌋} four-cycle terms with C-small integer tables approximates the crossing 1[x₁=x₃]1[x₂=x₄] modulo 2^{Aw} within 2^{−Aw}.

(N) is NoCrossing. It contains no number field, no prime and no zeta function. It is a lower bound on four-cycle tensor-network approximations of two crossing identities modulo ℤ.

**Its exact shadow modulo 2.** If an approximation were *exact* with all e_i ≥ 0, reducing modulo 2 would give an F₂-decomposition of X_w into ≤ r four-cycle terms (the terms with e_i = 0). Lower bounds on the F₂ four-cycle rank of X_w therefore refute **exact** integer fits only. They do not refute approximate fits with negative exponents, so they are evidence about a weaker shadow, not about (N).
- **Computed** (`numerics/crossing_f2.py`): at w = 1 the crossing needs exactly **2** four-cycle terms over F₂, and each pairing needs 1. The sector decomposition gives 2^w terms for every w. At w = 1 there is no compression below the sector count. w = 2 (2^{256} states) is out of reach by exhaustive search.
- The F₂ question at larger w is a clean finite-field test case: is the four-cycle rank of X_w over F₂ at least 2^{δw}? It is the natural first target. A positive answer would still not imply (N), because of the approximate, modulo-ℤ regime.
- **w = 2, settled (2026-12-24):** the exact F₂ four-cycle rank of X₂ is **4 = 2^w**. It is no smaller than at w = 1 relative to 2^w, so there is again no compression.
  - **Flattening (any field):** a (u,v) term has rank ≤ 4^v across {12|34} and ≤ 4^u across {14|23}, while X_w has rank 4^w in both. This leaves only: (2,0)+(0,2) for r = 2; and for r = 3, one (2,0), one (0,2) and a third term.
  - **z3 over F₂** (`numerics/crossing_f2_w2*.py` and their JSON outputs):
    - r ≤ 2: all unsat;
    - r = 3: (2,0)+(0,2)+(2,0) and (2,0)+(0,2)+(0,2) are unsat;
    - r = 3 mixed, (2,0)+(0,2)+(1,1): unsat for every normal form of the (2,0) matrix, ρ = 0..4. The normalization uses the GL₄(F₂)×GL₄(F₂) symmetry of X, which preserves term types.
  - **Upper bound 4:** the product of two w = 1 decompositions.
  - **Status:** exact computation, but only for the F₂, exact, integer shadow. It does not address the modulo-2^{Aw} approximate problem (N). Flattening alone gives only r ≥ 2, so the F₂ rank 2^w beats it at w = 2.
  - **Natural conjecture:** the F₂ four-cycle rank of X_w is 2^w for every w. Unproved.

## 7. Formalization status of the bridge (kept separate from the premise)

**Done: `lean/BridgeM.lean` (copy of `lean/bridge/Bridge.lean`). Every theorem passes with only propext, Classical.choice and Quot.sound, and no sorry.**

| Piece | Lean theorem |
|---|---|
| Liu's ≼_a written out (∀η>0, C′≥1, ∃m₀, ∀m≥m₀, ∀θ: ≤ e^{ηm} signed {0,±1} contractions of T_L^{⊗m}, divided by 2^{h_ν}, within e^{−C′m} modulo ℤ) | `ApproxCross L` |
| One block, any weight: T₀₁,₂₃ ⊕ T₀₃,₁₂ keeps exactly the data (i, j) ⊕ (k, b) | `block` |
| m blocks: the 2^m-sector expansion | `blocks` |
| Grouping by sector pattern W | `group` |
| Each sector is one four-cycle sum, with alphabets Pos W → Fin 2^L and Neg W → Fin 2^L | `sector_cycle`, `contr_eq` |
| Contraction size \|contr\| ≤ 2^{(2L+1)m} | `contr_bound` |
| OpenAI `Term` for (contraction ν, pattern W, low labels a, c), with u = L·\|W\| and v = L·(m−\|W\|) | `mkTerm`, `term_contract` |
| Leftover r < L bits: the low-label diagonal is a sum over (a, c) | `low_sum`, `cross_split`, `per_nu` |
| Assembly: ∀L ApproxCross ⇒ CrossingRule. Constants: L = 4D, C = A+2L+2, η = log 2, C′ = (16AD+2) log 2, truncation H = 2Aw + (2L+2)m, count ≤ 2^{2m+2r} ≤ 2^{w/D} | `crossingRule_of_approx` |
| **NoCrossing ⇒ (M)** | **`M_of_noCrossing : NoCrossing → ∃ L, 0 < L ∧ ¬ ApproxCross L`** |

The premise is OpenAI's `NoCrossing` class, imported as a **hypothesis**. The file does not use OpenAI's proof of it (`AxisPriceLaws.noCrossing`). The independent proof of the premise is still open (§6).

Still argued in prose (§2) rather than in Lean: Obstruction ⇔ NoCrossing. It is no longer needed for the bridge, because the bridge starts from NoCrossing directly.
