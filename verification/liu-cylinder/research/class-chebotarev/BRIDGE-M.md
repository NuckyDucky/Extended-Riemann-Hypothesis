# The bridge Obstruction ⇒ (M), with every constant checked

*2026-12-23. Continues ADMISSIBILITY-AUDIT.md at Nick's request: prioritize Obstruction ⇒ (M), check every constant, encoding, coefficient bound, tolerance and quantifier, and audit the bridge's dependencies separately from the existing proof of Obstruction.*

## Notation, fixed throughout

- **S ≼_a T** (Liu §32.2): T is the resource and S the target. For every η > 0 and C′ ≥ 1, at every large enough m and for every θ ∈ ℝ, at most e^{ηm} signed {0, ±1} contractions of **T^{⊗m}**, each divided by 2^{h_ν}, approximate **θ·S^{⊗m}** modulo ℤ within e^{−C′m} entrywise.
- **S_L** = T₀₂,₁₃(2^L), the crossing. **T_L** = T₀₁,₂₃(2^L) ⊕ T₀₃,₁₂(2^L), the two pairings.
- **(M)**: ∃ L ≥ 1 with S_L ⋠_a T_L.
- **Fit A D w** (`RootedPrice.Fit`, Nick's repository):
  - ∃ an injective code into cylinder words;
  - ∃ r ≤ 2^{⌊w/D⌋} binary terms t_i (OpenAI's `Diagonal.Crossing.Term` format, widths u + v ≤ w);
  - ∃ integers |c_i| ≤ 2^{(2A+9)w};
  - such that for all labels ∃ z ∈ ℤ: |crossing − Σ_i 2^{−(A+9)w} c_i·contract_i − 2^{Aw} z| ≤ 2^{−Aw}.
- **Obstruction** := ∃ A, D > 0 such that ¬Fit A D w for infinitely many w.

## The bridge

**Claim.** If Obstruction holds with exponents (A, D), then S_L ⋠_a T_L for L = 4D. In particular Obstruction ⇒ (M).

**Proof, by contraposition.** Suppose S_L ≼_a T_L with L = 4D. Fix A and take η = log 2, C′ = (16AD + 1)·log 2. For a width w write w = Lm + r with 0 ≤ r < L, and take θ = 2^{−Aw}.

| Step | What it produces | Source | Status |
|---|---|---|---|
| 1. ≼_a at power m | J ≤ e^{ηm} = 2^m contractions of T_L^{⊗m}, weights 2^{−h_ν}, within e^{−C′m} of θ·S_L^{⊗m} modulo ℤ, for all m ≥ m₀ | the hypothesis | — |
| 2. sector expansion | at most J·2^{m+2r} ≤ 2^{2m+2L} four-cycle summands of Liu's form (182) approximating θX_w with the same error; alphabets (l, w − l) with l = L·\|W\| and the r extra bits added | Liu, Lemma 32.3 (elementary; no tensor geometry) | cited; count read from the OCR as J·2^{m+2r} |
| 3. format match | each summand is `Term.contract` (Liu's cycle x₀–i–x₁–b–x₂–j–x₃–k–x₀ equals tr((T₂ᵀT₁)(T₄ᵀT₃))). Target 1[x₀ = x₂ ∧ x₁ = x₃] = Fit's crossing after `CylinderWire.crossing_eq` with any injective code | `CylinderShop.around`, `RootedPrice.local_rule` | checked by reading the source |
| 4. truncation | drop terms with h_ν ≥ H, where H = (2A+2)w + 1 + 2m + 2L; added error ≤ 2^{2m+2L}·2^{2w}·2^{−H} = 2^{−2Aw−1}, using the entry bound B ≤ 2^{2w} | `DyadicOrder.truncate` | **Lean** |
| 5. common denominator | remaining weights 2^{−h_ν} = 2^{−K}·c_ν with natural c_ν = 2^{K−h_ν} ≤ 2^K and error ε + J·B·2^{−K} (steps 4 and 5 in one theorem); K = (2A+9)w is admissible since H ≤ (2A+9)w | `DyadicOrder.normalize` + `ParameterMatch.denominator_fits` (w ≥ 8D + 1) | **Lean** |
| 6. count | 2m + 2L ≤ ⌊w/D⌋ | `ParameterMatch.count_fits` (w ≥ 16D²) | **Lean** |
| 7. error | e^{−C′m} = 2^{−(16AD+1)m} ≤ 2^{−2Aw−1}; total error ≤ 2^{−2Aw}, which is Fit's tolerance after dividing by 2^{Aw} | `ParameterMatch.error_fits` (m ≥ 1) | **Lean** |
| 8. quantifiers | steps 1–7 hold for every w ≥ max(L(m₀ + 1), 16D², 8D + 1). So Fit A D w holds eventually, contradicting "infinitely many w with ¬Fit" | — | elementary |

**Dependency audit of the bridge.**
- **Uses:** Liu's Lemma 32.3 (sector expansion, elementary); our Lean files DyadicOrder and ParameterMatch (standard axioms); Nick's `CylinderShop.around`, `CylinderWire.crossing_eq` and `RootedPrice.local_rule`.
- **Uses OpenAI's `Term` data structure.** This is definitional: the table format for one four-cycle term. *[OpenAI mark: definition only, not an argument.]*
- **Does not use:** `matrix_obstruction`, `Recovery.matrix_obstruction`, OpenAI's Diagonal proof modules (PatchFinish, PhaseA, Host, Final), Input 32.2, or any spectral or height inequality.
- **Not yet in Lean:** step 2 beyond one block, plus steps 3 (format match) and 8 (assembly). The one-block core of step 2 is now `SectorSplit.sector_split` (Lean, standard axioms): a contraction of T₀₁,₂₃ ⊕ T₀₃,₁₂ with arbitrary matrices is exactly one four-cycle term per sector, because mixed sectors vanish. The m-block decomposition into 2^m sectors is now `MultiSector.sector_sum` (Lean): for any contraction weight, Σ_y T^{⊗m}(y)·G(y) = Σ_W Σ_{y with all sector patterns = W} T^{⊗m}(y)·G(y), and `split_T_mixed` shows T₀₁,₂₃ ⊕ T₀₃,₁₂ satisfies the hypothesis. Still to formalize: identifying each sector's term as a (182) summand with alphabets L·|W| and L·(m − |W|), the r extra bits, and the assembly. Steps 4–7 are now Lean theorems (`normalize`, `count_fits`, `denominator_fits`, `error_fits`). That would need Liu's ≼_a and the sector expansion formalized over tensors. The constants are the part formalized so far.

So the reduction is independent of how Obstruction is proved. The repository's current proof of Obstruction (TensorRoute.md §3) runs through OpenAI's Diagonal modules. **The smallest premise lacking an independent arithmetic proof is `Obstruction` itself, at one pair (A, D).** Through the bridge, that single pair already gives (M) at L = 4D.

## Is (M) weaker than Obstruction?

- **Summand family: no essential difference.** The ⊕ tags the sector inside every leg index, so a contraction matrix acts independently on each sector. Splitting an internal alphabet turns any general summand into at most 2^L structured ones. The shared-matrix correlation is illusory (agreed and discarded).
- **Denominators: no difference.** Truncation gives one common denominator 2^{O(w)} for free (`truncate`). That is the regime Fit already imposes.
- **Exactness: not available either way.** The truncation resolution is finer than the tolerance by a factor of at least J·B (`resolution_lt_tolerance`), so the mod-2 shadow argument does not apply. Fit already works with approximate congruence, so the bridge does not need exactness.
- **θ: (M) chooses θ, while Fit fixes θ = 2^{−Aw}.** By `half_from_small`, any approximation at θ = 2^{−Aw} becomes one at θ = ½ with error multiplied by 2^{Aw−1}; terms with integer weight vanish modulo ℤ. So **hardness at θ = ½ implies hardness at θ = 2^{−Aw}**. θ = ½ is the *stronger* target and does not make (M) easier. Among dyadic θ, the small ones (Liu's and Fit's choice) are the weakest targets. Whether a non-dyadic θ could be genuinely easier remains open.
- **Accuracy C′, rate η and block length L are free in (M).** The bridge uses L = 4D and C′ = (16AD + 1) log 2. Whether (M) at some other (L, η, C′) is strictly weaker than Obstruction is open. No converse (M) ⇒ Obstruction is claimed.

## The nilpotent coefficient, revisited at the coefficient level

- **Signed digits** (`signed_digits`, Lean). An integer coefficient vector is a dyadic combination of signed {−1, 0, 1} vectors.
- **Jets as contractions** (`jet_digits`, Lean). For a dyadic matrix M, the bilinear reading uᵀMv of digit-expanded vectors equals Σ_{k,l} 2^{k+l}·s_kᵀ M t_l, a dyadic-weighted sum of signed 2-leg contractions. That is the form ≼_a uses.
- **Where jets land.** A product of two such readings is a contraction of a product of two 2-leg tensors, i.e. of a **pairing**, the resource side T. Nilpotent jets therefore describe *approximants*. A lower bound needs an invariant separating S from T, which the jets do not supply.
- **What is lost modulo ℤ** (`reflect_loses`, `jet_keeps`, Lean). The reflected difference 4B determines B only modulo ¼ℤ. The nilpotent coefficient 2B determines it modulo ½ℤ, one bit more. This is the precise sense in which the jet retains information the reflected difference loses.
- **Caveat.** NilpotentCutoff's form H has real entries (gamma and logarithm terms), so the dyadic statements apply to a dyadic-valued M only. A dyadic realization of the cutoff form at the coefficient level is a separate open step and is not assumed.

## Status

| Statement | Status |
|---|---|
| E ⇒ (M) (any strict-gap valuation forces (M)) | Lean (AdmissibleSkeleton), axioms as named hypotheses |
| Obstruction (A, D) ⇒ (M) at L = 4D | constants in Lean (DyadicOrder, ParameterMatch); sector expansion and format match cited; not yet a single Lean theorem |
| (M) + Input 32.2 ⇒ E | Liu, Prop. 32.4 argument; not formalized |
| Input 32.1 ⇒ (M) | Liu, Lemma 32.3; not formalized |
| (M) ⇒ Obstruction, or (M) ⇔ Input 32.1 | **not established**; not claimed |
| θ = ½ gives a weaker obstruction | **no**: it is stronger (`half_from_small`) |
| Obstruction independently of the tensor geometry | **open**: the smallest premise to target |


## Final assembly (2026-12-23)

`lean/BridgeM.lean` proves **`M_of_noCrossing : NoCrossing → ∃ L > 0, ¬ ApproxCross L`** using only the standard axioms. ApproxCross is Liu's §32.2 approximate order S_L ≼_a T_L, written out with signed {0,±1} contractions. The sector expansion, the leftover-bits step and every constant are in Lean; OBSTRUCTION-AUDIT.md §7 has the table. The premise NoCrossing is a hypothesis; its independent proof is still open.
