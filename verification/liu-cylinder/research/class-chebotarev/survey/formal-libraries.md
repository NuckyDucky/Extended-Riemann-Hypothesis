# Formal libraries for the per-class Chebotarev route (survey, 2026-12-23)

Route steps: (1) Deuring reduction to K/E, E = K^<g>; (2) characters of <g>; (3) Artin reciprocity,
Frobenius <-> Hecke characters; (4) Hecke continuation and growth; (5) factorization of zeta_K and
zero transfer; (6) contour shift.

Search-path root means the folder that contains the top-level namespace folder.
Everything here was read only. No Lean was run.

---

## Headline

1. **Ready-made Frobenius <-> Hecke matching for any given abelian extension (step 3), in two independent forms:**
   - Yamaguchi CFT, compiled under Lean 4.37: `normConductorArtin K L`, `normConductorArtin_surjective`, `normConductorArtin_prime`, `normConductorRayClassModulus_unramifiedOutside` and `arithmeticPrimeArtin_eq_arithmeticFrobeniusAt`. These hold for **every** abelian `L/K`, and together they give every field of `FiniteAbelianReciprocityData K L`. No theorem packages them into that structure; that would be about 10 lines of glue. Frobenius here is Mathlib's `arithFrobAt`.
   - OpenAI `Transcendence.Arith.CFT.Reciprocity` (the `Match χ ψ` relation for each Galois character χ of a number field K ⊆ ℂ), plus `OAI...Primes.frobExpansion`. That theorem writes `primeWeight g` exactly as a combination of Hecke characters of the cyclic fixed field. The project's own `FieldTarget.OrbitReciprocity.reciprocity : CFT.Reciprocity` and `analytic : FrobAnalytic L` prove this with axioms `[propext, Classical.choice, Quot.sound]` only. **These are compiled only under Lean 4.35** (`RESULTS\erh-verification-20261212\channel-analysis\positive-scales\lib`), not 4.37.
2. **Deuring fiber counts (step 1):** TauCeti `fixedField_frobenius_fiber_card`, `..._inertiaDeg_eq_one_card_mul` and `..._pow_fiber_card`, plus the exact identity `primeTheta_fixedField_eq_mul_frobeniusTheta`. **None of these is compiled anywhere on disk.** The 4.35 batch recorded `blocked-dependency`. The 4.37-rc1 source (`L37\liu\.lake\packages\TauCeti`) has no build. The only TauCeti Chebotarev oleans are `Crossing/CrossingConstant` and `Crossing/TaggedCount`.
3. **Hecke continuation (step 4):** OAI `Thesis.LTheory` (proved by `Thesis.assemblyStepLTheory`) is compiled under 4.37 in `L37\day19\unified20\lib`. It gives a meromorphic continuation to ℂ, analyticity everywhere for ψ ≠ 1, a simple pole at 1 for ψ = 1, the Euler product for Re s > 1, and nonvanishing for Re s > 1. **No vertical-strip growth bound for Hecke L-functions exists in OAI or grh-compact.** TauCeti has a general Phragmén–Lindelöf convexity bound for "analytic L-function records" (`Continued/Convexity.lean`), but no general-K Hecke continuation: its `heckeLFunctionC` is "the continuation if one exists, else 0".
4. **Contour shift (step 6):** TauCeti `rieszSum_eq_residue_add_contour` (Riesz/Contour.lean:61) is a finite-height Perron–Riesz contour shift for any Dirichlet series with a continuation on a rectangle. TauCeti also has an explicit truncated Perron formula. It is uncompiled 4.37-rc1 source.

---

## (A) TauCeti Chebotarev

- **Sources.** Identical copies in two places:
  - `ERH-Local\RESULTS\liu-native-recovery-20261210-011435\source\TauCeti\...`, pin `3a7022b9`;
  - `ERH-Local\L37\liu\.lake\packages\TauCeti\TauCeti\...`, same pin.
  - The second copy has `lean-toolchain = leanprover/lean4:v4.37.0-rc1` and holds more modules: `PrimeCounting/*`, `GaloisCharacter/Nonvanishing`, LFunctions, Perron and Riesz.
  - `cmp` confirms FiberCount, Weight, Orthogonality, PrimeSum, Density/Abelian and Density/Chebotarev are byte-identical in both.
- **Credit.** `Copyright (c) 2026 The Tau Ceti contributors ... Apache 2.0 ... Authors: The Tau Ceti contributors`. FiberCount cites Birkbeck–Brasca `chebotarev-density` (commit 55a89985). Density/Abelian cites AINTLIB `Chebotarev.chebotarev_abelian`.
- **Compiled.** No.
  - The recovery environment was `Lean 4.35.0 (eb6cafb7)` with Mathlib `56a00585` (environment.json).
  - Its receipts: `FixedField/FiberCount.json` is `"status": "blocked-dependency"` (failed deps: FrobeniusPrimeSet, NumberField.Frobenius.FiberCount, FixedField.Fiber). Weight, Abelian and Chebotarev are also blocked.
  - Searching all of ERH-Local and the other given folders for `FiberCount.olean` or Chebotarev `Weight.olean` found nothing.
  - TauCeti Chebotarev oleans exist only for `Crossing/CrossingConstant` and `Crossing/TaggedCount`, in 11 copies (e.g. `L37\day19\unified20\lib\TauCeti`, `L37\native18\lib\TauCeti`).
- **Axiom/sorry status.** Not checked; nothing was built.

### Deuring fiber counts (step 1)

File: `TauCeti/NumberTheory/Chebotarev/FixedField/FiberCount.lean`, namespace `NumberField.Chebotarev`.

- `:408`
```lean
theorem fixedField_frobenius_fiber_card
    (C : ConjClasses (L ≃ₐ[K] L)) (sigma : L ≃ₐ[K] L) (hsigma : sigma ∈ C.carrier)
    (p : HeightOneSpectrum (𝓞 K)) (hp : p ∈ frobeniusPrimeSet K L C) :
    Nat.card {P : HeightOneSpectrum (𝓞 ↥(fixedField (Subgroup.zpowers sigma))) //
      P.under (𝓞 K) = p ∧
        P ∈ frobeniusPrimeSet ↥(fixedField (Subgroup.zpowers sigma)) L
          (ConjClasses.mk sigma.toFixedFieldAlgEquiv)} =
      Nat.card (L ≃ₐ[K] L) / (Nat.card C.carrier * orderOf sigma)
```
- `:336`
```lean
theorem fixedField_frobenius_fiber_inertiaDeg_eq_one_card_mul
    (C : ConjClasses (L ≃ₐ[K] L)) (σ : L ≃ₐ[K] L)
    (τ : L ≃ₐ[↥(fixedField (Subgroup.zpowers σ))] L)
    (hτ : AlgEquiv.restrictScalars K τ ∈ C.carrier)
    (p : HeightOneSpectrum (𝓞 K)) (hp : p ∈ frobeniusPrimeSet K L C) :
    Nat.card {P : HeightOneSpectrum (𝓞 ↥(fixedField (Subgroup.zpowers σ))) //
      P.under (𝓞 K) = p ∧ P.asIdeal.inertiaDeg (𝓞 K) = 1 ∧
        P ∈ frobeniusPrimeSet ↥(fixedField (Subgroup.zpowers σ)) L (ConjClasses.mk τ)} *
        (Nat.card C.carrier * orderOf σ) = Nat.card (L ≃ₐ[K] L)
```
- `:541`
```lean
theorem fixedField_frobenius_pow_fiber_card
    (C : ConjClasses (L ≃ₐ[K] L)) (σ : L ≃ₐ[K] L) (m : ℕ)
    (p : HeightOneSpectrum (𝓞 K)) (hp : p ∈ frobeniusPrimeSet K L C) :
    Nat.card {P : HeightOneSpectrum (𝓞 ↥(fixedField (Subgroup.zpowers σ))) //
      P.under (𝓞 K) = p ∧ P.asIdeal.inertiaDeg (𝓞 K) = 1 ∧
        ∃ τ : L ≃ₐ[↥(fixedField (Subgroup.zpowers σ))] L, τ ^ m = σ.toFixedFieldAlgEquiv ∧
          P ∈ frobeniusPrimeSet ↥(fixedField (Subgroup.zpowers σ)) L (ConjClasses.mk τ)} =
      Nat.card {w : L ≃ₐ[K] L // w ∈ C.carrier ∧ w ∈ Subgroup.zpowers σ ∧ w ^ m = σ} *
        Nat.card (L ≃ₐ[K] L) / (Nat.card C.carrier * orderOf σ)
```
  The `_mul` form is at `:508`. The docstring warns that for m ≥ 2 the ψ-transfer is only asymptotic.
- Also in the file: `fixedField_frobenius_fiber_eq_image` (`:167`) and `inertiaDeg_eq_one_iff_under_mem_frobeniusPrimeSet` (`:216`).
- The 4.37-rc1 copy only: `Chebotarev/PrimeCounting/FixedFieldContraction.lean:120` gives the exact Deuring identity for θ, with no error term:
```lean
theorem primeTheta_fixedField_eq_mul_frobeniusTheta (C : ConjClasses (L ≃ₐ[K] L))
    (sigma : L ≃ₐ[K] L) (hsigma : sigma ∈ C.carrier) (x : ℝ) :
    primeTheta ↥(fixedField (Subgroup.zpowers sigma))
        {P | P ∈ frobeniusPrimeSet ↥(fixedField (Subgroup.zpowers sigma)) L
            (ConjClasses.mk sigma.toFixedFieldAlgEquiv) ∧
          P ∉ primesAboveRamifiedPrimes K L ↥(fixedField (Subgroup.zpowers sigma)) ∧
          P.asIdeal.inertiaDeg (𝓞 K) = 1} x =
      ((Nat.card (L ≃ₐ[K] L) / (Nat.card C.carrier * orderOf sigma) : ℕ) : ℝ) *
        frobeniusTheta K L C x
```
  Related: `frobeniusPsi_fixedField_sub_mul_frobeniusPsi_isLittleO` (`:165`) and `frobeniusPsi_asymptotic_of_fixedField` (`:244`).
- **Definitions.**
  - `frobeniusPrimeSet K L C = {𝔭 | ∃ hur, artinSymbol 𝔭.asIdeal hur = C}` (FrobeniusPrimeSet.lean:91).
  - `artinSymbol` (NumberField/ArtinSymbol.lean:57) is a ConjClasses value built from a chosen prime above 𝔭. The fiber proofs use Mathlib `IsArithFrobAt`.
  - `frobeniusTheta K L C x = primeTheta K (frobeniusPrimeSet K L C) x` (PrimeCounting/VonMangoldt.lean:169).

### Galois characters (step 2)

- `GaloisCharacter/Weight.lean:193`: `noncomputable def galoisCharacterWeight (χ : (L ≃ₐ[K] L) →* ℂˣ) : TauCeti.MultiplicativeIdealWeight K`. It is completely multiplicative, equals χ(Frob 𝔭) at unramified 𝔭 and 0 at ramified 𝔭, and needs only `[IsGalois K L]`.
  - Lemmas: `galoisCharacterWeight_apply_of_unramified` (:211), `_apply_eq_zero_iff` (:228), `badPrimes_galoisCharacterWeight` (:236), `_one` (:246), `_mul` (:266), `galoisCharacterUnitaryWeight` (:285), `summable_idealTerm_galoisCharacterWeight` (:309).
- `GaloisCharacter/Orthogonality.lean:130` (and the j-th power version at :95):
```lean
theorem sum_inv_mul_galoisCharacterWeight_apply_of_unramified [IsMulCommutative (L ≃ₐ[K] L)]
    (σ : L ≃ₐ[K] L) (𝔭 : HeightOneSpectrum (𝓞 K))
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) :
    haveI : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
    ∑ χ : (L ≃ₐ[K] L) →* ℂˣ,
          (((χ σ)⁻¹ : ℂˣ) : ℂ) * MonoidHom.galoisCharacterWeight (L := L) χ 𝔭.asIdeal =
      if (artinSymbol (L := L) 𝔭.asIdeal hur).out = σ then (Nat.card (L ≃ₐ[K] L) : ℂ) else 0
```
- `GaloisCharacter/PrimeSum.lean`:
  - `:61` `sum_inv_mul_galoisCharacterWeight_apply_eq_ite`: the same identity at every prime, with the conclusion `if P ∈ frobeniusPrimeSet K L (ConjClasses.mk σ) then #G else 0`.
  - `:80`
```lean
theorem natCard_mul_primeIdealZetaSum_frobeniusPrimeSet [IsMulCommutative (L ≃ₐ[K] L)]
    (σ : L ≃ₐ[K] L) {t : ℝ} (ht : 1 < t) :
    (Nat.card (L ≃ₐ[K] L) : ℂ) *
        ((frobeniusPrimeSet K L (ConjClasses.mk σ)).primeIdealZetaSum t : ℂ) =
      ∑ χ : (L ≃ₐ[K] L) →* ℂˣ,
        (((χ σ)⁻¹ : ℂˣ) : ℂ) * (MonoidHom.galoisCharacterWeight (L := L) χ).primeSum t
```
- 4.37-rc1 copy only, `PrimeCounting/CharacterExpansion.lean:191`. This is the von Mangoldt series as a character sum of log-derivatives, valid for Re s > 1:
```lean
theorem LSeries_frobeniusVonMangoldtCoeff_eq_sum_logDeriv [IsMulCommutative (L ≃ₐ[K] L)]
    (σ : L ≃ₐ[K] L) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (frobeniusVonMangoldtCoeff K L (ConjClasses.mk σ) n : ℂ)) s =
      (Nat.card (L ≃ₐ[K] L) : ℂ)⁻¹ * ∑ χ : (L ≃ₐ[K] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) *
        -logDeriv (LSeries (normCoeff K
          (MonoidHom.galoisCharacterWeight (L := L) χ).toIdealArithmeticFunction)) s
```
- `GaloisCharacter/Nonvanishing.lean`: nonvanishing on Re s = 1, given a continuation as a hypothesis.

### How the abelian density is proved

By the **cyclotomic crossing trick, not CFT**:
- Density/Abelian.lean:108 `hasDirichletDensity_abelianFrobenius`.
- PrimeCounting/Chebotarev.lean:181 `frobeniusPsi_asymptotic_of_mul_comm`: cross with L(μ_q) for an auxiliary prime q, use the cyclotomic weighted theorem over the fixed fields, and saturate against ψ_K(x) = x + o(x).
- The general class then follows by `frobeniusPsi_asymptotic` (:211), which states ψ_C(x) = (#C/#G)x + o(x) through the cyclic fixed-field contraction.
- **There is no error term.** It is o(x) only.

### Other TauCeti material relevant to (E), all uncompiled 4.37-rc1 source

- `Analysis/Complex/PhragmenLindelof/{VerticalStrip,Polynomial,PolynomialEdge}.lean`: finite-order Phragmén–Lindelöf on strips, e.g. `vertical_strip_of_isFiniteOrder` (VerticalStrip:229) and `exists_norm_le_mul_rpow_interp_of_isFiniteOrder` (Polynomial:632).
- `NumberTheory/LFunctions/Continued/Convexity.lean`: the convexity bound for continued "analytic L-function records", via PL (e.g. `exists_norm_continuedL_le_analyticConductorAt_rpow`).
- `NumberTheory/LFunctions/DedekindZeta/Growth.lean`: an order-one bound `exp(C(1+‖s‖)log(2+‖s‖))` for the entire extension of s(s−1)Λ_K(s).
- `NumberTheory/LFunctions/Hecke/Basic.lean:74`: `def heckeLFunctionC (χ : RayClassCharacter 𝔪) : ℂ → ℂ := meromorphicContinuation 1 (LSeries ...)`. This is "0 if no continuation exists". No general-K existence theorem was found (Grossencharacter/Theta and MellinKernel are infrastructure). Only the ℚ/Dirichlet case is connected.
- `ArithmeticDirichletSeries/Riesz/Contour.lean:61`:
```lean
theorem rieszSum_eq_residue_add_contour {a : ℕ → ℂ} {F : ℂ → ℂ} {y σ c T : ℝ}
    (hy : 0 ≤ y) (hσ : 0 < σ) (hσ₁ : σ < 1) (hc : 1 < c) (hT : 0 < T)
    (ha : LSeriesSummable a c) (hFc : ContinuousOn F (Icc σ c ×ℂ Icc (-T) T))
    (hFd : DifferentiableOn ℂ F (Ioo σ c ×ℂ Ioo (-T) T))
    (hline : ∀ t : ℝ, LSeries a (c + t * I) = F (c + t * I)) :
    rieszSum a y = F 1 * y + ((2 * π : ℝ) : ℂ)⁻¹ *
      ((∫ t in {t : ℝ | T < |t|}, F (c + t * I) * perronRieszKernel y c t) +
        (∫ t in (-T)..T, F (σ + t * I) * perronRieszKernel y σ t) +
        ((∫ x in σ..c, F (x + T * I) * perronRieszKernel y x T) -
          (∫ x in σ..c, F (x - T * I) * perronRieszKernel y x (-T))) / I)
```
- `Perron/{Basic,Explicit,Formula,Ideal,Horizontal,Vertical,ZeroSum,DyadicZeros,HalfInterval}.lean`: explicit truncated Perron with explicit constants, a Perron formula for ideal sums, and the IK Thm 5.27-style zero sums.

---

## (B) Yamaguchi class-field-theory library

- **Sources and oleans.**
  - Sources sit next to oleans in `ERH-Local\L37\fast\ClassFieldTheory\...`.
  - **Search-path root: `ERH-Local\L37\fast`**, which also contains `GaloisCohomology`, `ValuedFieldTheory`, `ProCGroups` and `DedekindZetaZeroFree`.
  - Vendor copy: `L37\cft-stage18\vendor\class-field-theory\Lean4\{ClassFieldTheory,GaloisCohomology,ValuedFieldTheory}`.
- **Toolchain.** `L37\fast\lean-toolchain = leanprover/lean4:v4.37.0`.
- **Credit.** `Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729) ... Apache 2.0 ... Authors: Naganori Yamaguchi (assisted by OpenAI Codex)`.
- **Axiom/sorry evidence.**
  - `L37\cft-audit18\replay.log` ends with `IMPORT_AUDIT 7358 modules, 12996 public theorems` and `KERNEL_REPLAY 1030 modules, 29166 declarations`.
  - `L37\cft18-live.log` ends `Final 1030 []`, with every module `PASS`, including `MathlibGlobalReciprocity`, `RayClassFieldReciprocity` and `KroneckerWeber.Core`.
  - The run scripts `cft18run.py` and `cft18resume.py` fail on `sorryAx` or `uses 'sorry'`. `cft18stage.py` flags `sorry|admit|axiom|unsafe|native_decide`.
  - `rg "^axiom"` over the sources gives no hits. The "ClassFieldAxiom" names are module names (the mathematical class-field axiom), not Lean axioms.
  - `theorems.txt` lists `normConductorArtin_prime`, `arithmeticPrimeArtin_eq_arithmeticFrobeniusAt` and `rayClassSubgroup_existence`.
- **Step:** 3.

### The structure (Definitions/GlobalClassFieldTheory/FiniteAbelianReciprocityData.lean:36)

```lean
structure FiniteAbelianReciprocityData
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] where
  modulus : RayClassModulus K
  unramifiedOutsideModulus : IsUnramifiedOutsideModulus K L modulus
  artin : RayClassGroup modulus →* (L ≃ₐ[K] L)
  artin_surjective : Function.Surjective artin
  artin_frobenius :
    ∀ (v : HeightOneSpectrum (𝓞 K))
      (hv : v ∉ modulus.finitePart.support)
      (w : HeightOneSpectrum (𝓞 L)),
      w.asIdeal.LiesOver v.asIdeal →
        artin (rayClassOfFinitePrime modulus v hv) =
          arithmeticFrobeniusAt (K := K) w
```

Frobenius used (Definitions/FrobeniusAndHilbertClassFields/ArithmeticFrobeniusAt.lean:38). This is **Mathlib's `arithFrobAt`**:
```lean
def arithmeticFrobeniusAt ... [IsAbelianGalois K L]
    (w : HeightOneSpectrum (𝓞 L)) : L ≃ₐ[K] L :=
  arithFrobAt (𝓞 K) (L ≃ₐ[K] L) w.asIdeal
```

**No theorem constructs `FiniteAbelianReciprocityData K L`.** The only consumer is `FiniteAbelianReciprocityQuotientEquiv.lean:40`.

### Theorems for a GIVEN abelian L/K

All of these have `K L : Type`, i.e. universe 0. They are in `GlobalClassFieldTheory/GlobalClassFields/MathlibGlobalReciprocity.lean`, namespace `ClassFieldTheory.GlobalClassFieldComparison`:

- `:118` `noncomputable def normConductorRayClassModulus (K L : Type) ... [IsAbelianGalois K L] : RayClassModulus K`. Its finite part is the actual narrow norm conductor; its infinite part is all real places.
- `:147` `theorem normConductorRayClassModulus_unramifiedOutside ... : IsUnramifiedOutsideModulus K L (normConductorRayClassModulus K L)`
- `:212` `noncomputable def normConductorArtin ... : RayClassGroup (normConductorRayClassModulus K L) →* (L ≃ₐ[K] L)`
- `:230` `theorem normConductorArtin_surjective ... : Function.Surjective (normConductorArtin K L)`
- `:247`
```lean
theorem normConductorArtin_prime (K L : Type) ... [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ (normConductorRayClassModulus K L).finitePart.support) :
    normConductorArtin K L
        (rayClassOfFinitePrime (normConductorRayClassModulus K L) v hv) =
      GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v
```
- `:304` `theorem finiteAbelianGlobalReciprocity ... [FiniteDimensional K L] [IsAbelianGalois K L] : Nonempty ((IdeleClassGroup K ⧸ (_root_.ideleClassNorm K L).range) ≃ₜ* (L ≃ₐ[K] L))`
- `:317` `maximalAbelianGlobalReciprocity`

The bridge to Mathlib Frobenius is in `GlobalClassFields/MathlibFrobeniusHilbertComparison.lean:358`:
```lean
theorem arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v =
      arithmeticFrobeniusAt (K := K) w
```

**Conclusion.** For every abelian L/K the five fields of `FiniteAbelianReciprocityData K L` are compiled:
- `hunram` comes from `normConductorRayClassModulus_unramifiedOutside`;
- `artin_frobenius` is `normConductorArtin_prime` followed by `arithmeticPrimeArtin_eq_arithmeticFrobeniusAt`.

PublicRayClassComparison.lean:560-590 uses exactly this chain for ray class fields.

Existence-only results, for ray class fields:
- `Theorems/ConductorsAndRayClassFields/RayClassSubgroupExistence.lean:37`: `theorem rayClassSubgroup_existence (K : Type) ... (m : RayClassModulus K) (H : Subgroup (RayClassGroup m)) : Nonempty (RayClassSubgroupRealization K m H)`
- `RayClassFieldReciprocity.lean:34`: `theorem rayClassField_reciprocity ... : Nonempty (RayClassFieldRealization K m)`
- `FiniteAbelianClassFieldContainment.lean:775,796`: `nonempty_algHom_iff_ideleClassNorm_range_le` and `nonempty_algEquiv_iff_ideleClassNorm_range_eq` (containment by norm groups).

There are **no L-functions in this library.**

---

## (C) grh-compact (lsernau/grh-lean subset)

- **Locations.**
  - Sources: `ERH-Local\tmp\xi-git\vendor\grh-compact\src\Lib\...`
  - Oleans: `ERH-Local\L37\day19\unified20\lib\Lib\ClassField\{Global,HeckeL,...}`
  - **Search-path root: `ERH-Local\L37\day19\unified20\lib`**
- **Toolchain.** unified20 has no lean-toolchain file; it is in the L37 (4.37) tree. Its audit replay driver says "Batch version of LeanChecker.replayFromImports from Lean 4.35.0", ported.
- **Audit evidence.** `unified20\audit-1797740579767448100\import.log` reports `JOINTLY IMPORTED 15750`, and `replay.log` has `REPLAYED ...` lines. No per-theorem axiom list was read.
- **Credit.**
  - `ATTRIBUTION.md`: "Each declaration below adapts or closely follows ... Mathlib (Apache License, Version 2.0) ... commit 56a00585".
  - File headers say "Known result; ... Source: J. Tate ...", with no named author line.
- **Framework.** It does not use Mathlib's Galois/Frobenius API. It uses a profinite Γ acting on Ω, `EmbeddedNumberField`, `FinPlace`, and Frobenius as `IsFrob A q σ` on valuation subrings (Places/GaloisDefs.lean:76).
- **Statements.**
  - `Global/AlbertBrauerHasseNoether.lean:64` `lemma second_inequality L [...] [IsGalois K L] (h : W.IsOpen) (h' : ∀ x, IsTotallyPositive x.1 → principalIdele (x : Kˣ) ∈ W) (h₁ : ∀ y, .map (adeleNorm K L) y ∈ W) : FiniteIndex W ∧ W.index ≤ finrank K L ∧ ∀ a, ∃ᶠ v in .cofinite, v.q.Prime ∧ locIdele v (uniformizer v) / a ∈ W`
  - `:204` `@[simp] lemma abelianLift_artinMap_adeleNorm y : abelianLift χ (artinMap Γ (.map (adeleNorm K L) y)) = 1`
  - `Global/NormTheorems.lean:17` `lemma artinMap_surjective : Surjective (artinMap Γ)`
  - `Global/ArtinReciprocity.lean:66` `artin_reciprocity` (on principal finite ideles, via cyclotomic characters)
  - **Frobenius ↔ uniformizer link** at `Local/ArtinMapAtPlace.lean:132`: `lemma exists_frob_inv_eq_localArtin {x} (hx : v x.1 = exp (-1)) : ∃ s : decompGroup Γ A, IsFrob A w.q s.1 ∧ localArtin Γ A w x = s⁻¹`. Together with `artinMap_locIdele v x : artinMap Γ (locIdele v x) = artinAt Γ v x` (AlbertBrauerHasseNoether:162), this matches characters χ∘artinMap with Galois characters through Frobenius at unramified places. It works in Γ, not as a ray-class-character dictionary for a named finite L/K.
  - `HeckeL/HeckeContinuation.lean:107` `lemma exists_analyticAt_one_eulerProd (h0 : ψ ≠ 1) : ∃ F, AnalyticAt ℝ F 1 ∧ ∀ᶠ s in nhds 1, 1 < s → F s = eulerProd (heckeCoeff ψ S) s`. Per its header: **real s only, continuation only to a neighbourhood of s = 1.**
  - `:167` `exists_hasPrimeDensity` and `:184` `eulerProd_ne_zero`.
- **Use for the route.** Step 3 (partially). Useless for steps 4 and 6.

---

## (D) OpenAI Transcendence.Arith / ExtendedRiemannHypothesis.Primes

- **Locations.**
  - Sources and oleans together under 4.37: `ERH-Local\L37\port-source\work\OAI\NumberTheory\Transcendence\Arith\{CFT,Thesis,...}`. **Search-path root: `ERH-Local\L37\port-source\work`.**
  - The same oleans are in **`ERH-Local\L37\day19\unified20\lib`** (root containing `OAI\`).
  - Present under 4.37: CFT/{Char,Dual,Hecke,HeckeExt,HeckeFinite}; Thesis/{Continuation,Functional,Growth,L,LTheory,Mellin,Mero,Nonvanishing,Poisson,Zeta,...}; Primes/{Hecke,Frob,FrobAPI,Chebotarev,Dirichlet,...}.
  - **Not present under 4.37:** `CFT/Reciprocity`, `CFT/Spec`, `CFT/Lower`, `Cyclo/Auxiliary`, `Primes/FrobExpansion`, `PeriodRelations/Frobenius/CharacterSums`. These exist compiled only in `RESULTS\erh-verification-20261212\channel-analysis\positive-scales\lib` and `...\external-comparison\lib`, under Lean 4.35.0 (their logs cite `leanprover--lean4---v4.35.0`). Sources: `positive-scales\repro1\src\OAI\...`.
- **Credit.** There is no per-file header. The project modules cite "OpenAI math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0)", with the license at `external-comparison\original\lean\LICENSE`.

### Statements

- Hecke characters: `CFT/Hecke.lean:26` `structure Hecke extends Char (Idele K) where principal : ∀ x, toChar (Idele.diag x) = 1`. These are finite order with open kernel. `euler v := if ψ.Unramified v then ψ.component (fin v) v.uniformizer else 0` (:137).
- `Thesis/L.lean`:
  - `:35` `structure IsL (f : ℂ → ℂ) : Prop where nf : MeromorphicNFOn f univ; euler : ∀ s : ℂ, 1 < s.re → HasProd (fun v => if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹) (f s)`
  - `:41` `def L : ℂ → ℂ := if h : ∃ f, ψ.IsL S f then h.choose else 0`
  - `:44` `structure LProperties` with fields:
    - `isL`
    - `excise (S) (s) : ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s`
    - `analytic (S) (s) : (ψ = 1 → s ≠ 1) → AnalyticAt ℂ (ψ.L S) s` (**entire for ψ ≠ 1**)
    - `ne (S) (s) : 1 < s.re → ψ.L S s ≠ 0`
    - `order (S) : meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then -1 else 0`
    - `ne_special`
    - `den_ne`
  - `:89` `class Thesis.LTheory : Prop where properties : ∀ {K} [Field K] [NumberField K] (ψ : CFT.Hecke K), ψ.LProperties`
  - `Thesis/LTheory.lean:64` `theorem Thesis.assemblyStepLTheory : Thesis.LTheory`. **Compiled under 4.37.**
- **Growth bounds: none.** `Thesis/Growth.lean` is "Adelic growth and summability" (test-function decay). No vertical-strip or PL bound for `ψ.L` was found.
- `Primes/Hecke.lean`:
  - `:199` `public theorem hecke_hasResidues : HasResidues (fun p => weight χ p * dLog p) (fun s => -((meromorphicOrderAt (χ.L ∅) s).untop₀ : ℂ))`. `HasResidues` (Primes/Dirichlet.lean:31) asks for a continuation with simple poles on **Re z > 1/2** and the HasSum on Re z > 1.
  - `:216` `hecke_residue`.
- `CFT/Spec.lean` (4.35 only):
  - `:29`
```lean
def Match (χ : GalChar K) (ψ : Hecke K) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : GK K), IsGeoFrobK K ι g⁻¹ →
    ∀ x, (finPlace K ι).ord x = 1 → χ g = ψ.component (fin (finPlace K ι)) x
```
  - `:50` `structure ReciprocityAt K` with fields `unique_left`, `unique_right`, `exists_match (χ : GalChar K) : ∃ ψ, Match χ ψ`, `fin_loc`, `arch_loc`.
  - `:59` `class Reciprocity : Prop where atField (K : IntermediateField ℚ ℂ) [NumberField K] : ReciprocityAt K`
- `Primes/FrobExpansion.lean:97` (4.35 only):
```lean
public theorem frobExpansion [CFT.Reciprocity] (g : Gal(K/ℚ)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L)
      (I : Type) (_ : Fintype I) (χ : I → CFT.Hecke L) (c : I → ℂ),
      (∑ i, if χ i = 1 then c i else 0) = 1 ∧
      ∀ᶠ p : Nat.Primes in cofinite,
        ∑ i, c i * CharacterSums.weight (χ i) p = finrank ℚ K * (mass g p : ℂ)
```
  Here `L` is the fixed field of `<g>` (header: "take the cyclic fixed field L and all characters i of Gal(K/L) ... weighted by its value at the inverse of g"). `CharacterSums.weight χ p = ∑ v ∈ ones K p, χ.euler v` sums over the degree-one places of L above p. **This is Deuring plus characters plus reciprocity in one theorem, for base ℚ.**
- **Steps:** 3, 4 (continuation only) and 1+2+3 via frobExpansion.

---

## (E) Other formal results found

- **Chebotarev with an error term:** none found. TauCeti stops at o(x). OAI `Primes.Chebotarev` (structure at Chebotarev.lean:24) is a band/density statement:
  - `band (g) (B : Band) {c} : c < B.logLength / finrank ℚ K → ∀ᶠ s in 𝓝[>] 0, c ≤ B.weight s (primeWeight g)`
  - plus `auxPrime`.
- **Deuring:** TauCeti (A) and OAI frobExpansion (D). `L37\fast\DedekindCyclicEulerFactors` and `DedekindCyclicZetaLocal` give the Artin–Brauer-style cyclic-subgroup Euler factor identity (see below).
- **PL / convexity:** TauCeti (A), uncompiled. Also TauCeti `NumberTheory/LSeries/RiemannZeta/Growth.lean` and `LFunctions/Theta/Mellin/Growth.lean`.
- **Perron / contour shift for general Dirichlet series:** TauCeti Riesz/Contour and Perron/* (A), uncompiled. The project's own GreenGrid chain was skipped as instructed.

---

## Cylinder <-> per-class route

Compiled column: `fast` means `ERH-Local\L37\fast` (a 4.37 search-path root; olean next to source). `unified20` means `L37\day19\unified20\lib`. `native18` means `L37\native18\lib`.

| module | source | compiled | what it encodes | route step |
|---|---|---|---|---|
| CylinderWeilTrace | fast/CylinderWeilTrace.lean | fast | `def powerMark (g : RootPerm) (r : ZMod 12) (k : ℕ) : ℤ := if r^k = 1 then -8*s3StandardTrace (g^k) else 0` (:14); `relative_trace` (:19) splits it into the degree-8 base and degree-24 upper regular traces, per Frobenius power `g^k`, with residue r mod 12 | 2 (S3 × (ℤ/12)ˣ class marks), explicit |
| CylinderPrimePowerInversion | fast | fast | Möbius inversion of the prime-power marks: `siftedPowerMark_eq` (:95), `moebius_siftedPowerMark` (:117) | ψ→θ removal of prime powers (cf. TauCeti pow fibres) |
| CylinderPaintedPrimeWindows | fast | fast | finite numeric windows 821–852 | none |
| CylinderRouteLibrary | fast | fast | `ordered_pair_trace` and `adams_trace` over Perm3, plus mass identities | 2 (character identities on S3) |
| LiuFrobeniusReturn | fast | fast | group-theoretic Frobenius returns over `π : J →* G` | 1 (fibre group theory) |
| LiuClassSum | fast | fast | `group_by_class (r : ConjClasses G → ℂ) : ∑ C ∈ classes G, (size C : ℂ) * r C = ∑ g : G, r (ConjClasses.mk g)` (:18); `powered` (:26) | 1–2 (class partition after powering) |
| LiuFixedClassTwist | fast | fast | `twist (χ : C →* Rˣ)` on the group algebra, `evaluate_twist` (:44), `normDeletion_twist` (:70): **character twists of class arrays commute with Euler deletion** | 2, 5 (local) |
| LiuAverageCharacter | fast | fast | `twist_extends` (:68): continuation of `(1+b s) * rational` using `LFunction χ` for a nonprincipal Dirichlet χ, given `LFunction χ (1+z) ≠ 0` on the rectangle | 4 for Dirichlet χ over ℚ only (**continuation of a twisted series**) |
| AngularHecke73 | fast | fast | `angularFour z = (z/‖z‖)^4`; `finite_character_ne_angular73` (:74): this Hecke angular character is not of finite order | 3 (an infinite-order Hecke example) |
| DottieAngularEuler73 | fast | fast | the local Euler polynomial at 73 for the quadratic twist; `originalDen73_exact` (:125) | 5 (single local factor) |
| GaussianAngularNormGrouping | fast | fast | Gaussian theta grouped by norm shells: `lattice_gaussian_eq_grouped` (:97) | 4 for Q(i) theta (continuation input) |
| ArchivedGaussianIdealCharacter | fast | fast | `archivedIdealCharacter : Ideal GaussianInt →* ℤ` (:60), descended from generators | 3 (ideal character of Q(i)) |
| QuarticCharacterTotal | fast | fast | `total w = (ζ(w) L(AB,w) + L(A,w) L(B,w))/2` from Mathlib Dirichlet L-functions | 5 (factorization into Dirichlet L) |
| RelativeQuarticNormCharacter | fast | fast | rational norm-sign reciprocity at split p | 3 (quadratic reciprocity instance) |
| Step5CharacterFilter | fast | fast | `residue_one_weight_sum (q) (s) (w) : (q.totient : ℂ) * (∑ p ∈ s.filter (fun p ↦ (p : ZMod q) = 1), w p) = ∑ χ : DirichletCharacter ℂ q, ∑ p ∈ s, χ (p : ZMod q) * w p` (:8) | 2 (orthogonality, cyclotomic class) |
| DedekindCyclicEulerFactors | fast | fast | `exists_weighted_unramified_local_factor_product` (:92): ∃ integer weights `a : CyclicSubgroups Gal(L/K) → ℤ` so that the product over H of fixed-field local factors to the power `a H` equals `u 1 ^ #G` | 5 (Artin–Brauer-type local factorization over cyclic fixed fields) |
| DedekindCyclicZetaLocal | fast | fast | `exists_weighted_unramified_dedekind_local_product` (:112): the same as complex Dedekind Euler factors, for Re w > 0 | 5 |
| DedekindUnramifiedFrobenius | fast | fast | `frobenius_pow_mem_fixingSubgroup_iff` (:44): for `IsArithFrobAt (𝓞 K) σ P`, `σ ^ n ∈ E.fixingSubgroup ↔ Q.asIdeal.inertiaDeg (𝓞 K) ∣ n` | 1 (residue degree in a fixed field = Frobenius orbit, the Deuring core) |
| OrbitFrobChebotarev | revision-work\...\comparison\source | unified20, native18 (also RESULTS\...\cross) | `normalized` (:30) uses `PrimeAnalytic (primeWeight g) r d`; `chebotarev (h : FrobAnalytic K) : Chebotarev K` (:94) | 6-type density from per-g analytic input |
| OrbitChebotarev | same | RESULTS\...\cross only (4.35) | band inequality variant | as above |
| FrobeniusConjugacy | same | unified20 | `primeWeight_conj` (:59), `frobAnalytic_equiv` (:73) | transport |
| NonidentityResidues | same | not found compiled | the sum over nonidentity g of residues equals the vanishing order | 5 (zero transfer) |
| **OrbitReciprocity** | same | positive-scales\lib (4.35), RESULTS\...\cross | `reciprocity : CFT.Reciprocity` (:41), `over_complex` (:46) via `frobExpansion`, `analytic (L) [IsGalois ℚ L] : FrobAnalytic L` (:76). Axioms `[propext, Classical.choice, Quot.sound]` (logs/OrbitReciprocity.build.log, AXIOM_ALLOWLIST_PASS 5) | **3+4: per-class prime weight through cyclic Hecke characters, with continuation to Re > 1/2** |

### Answers

- **Which express class weights or `primeWeight g` through characters of a cyclic group?**
  - OrbitReciprocity.over_complex, through OAI `frobExpansion`. This is the exact one, over the cyclic fixed field of `<g>`, for base ℚ.
  - Also, for the abelian or cyclotomic case: Step5CharacterFilter (Dirichlet characters), LiuFixedClassTwist (group-algebra twists) and CylinderWeilTrace/RouteLibrary (S3 and ZMod 12 trace characters).
  - `primeWeight g := mass g p * dLog p`, with `mass g p = ∑ v ∈ frobPlaces g p, v.place.weight` (OAI Primes/Frob.lean:39,43).
- **Which give continuation or growth of a twisted series?**
  - Continuation: OrbitReciprocity.analytic, via `hecke_hasResidues` on Re > 1/2, using `Thesis.LTheory`. LiuAverageCharacter.twist_extends covers Dirichlet χ over ℚ. GaussianAngularNormGrouping is theta input only.
  - **Growth: none** of the cylinder modules. Vertical growth for Hecke L is missing everywhere except TauCeti's uncompiled abstract convexity theorem.
- **Which are compiled, and where?**
  - All `fast` modules are compiled in `L37\fast`.
  - OrbitFrobChebotarev and FrobeniusConjugacy are compiled in `L37\day19\unified20\lib`.
  - OrbitReciprocity is compiled only under 4.35 in `RESULTS\erh-verification-20261212\channel-analysis\positive-scales\lib`. NonidentityResidues has no olean found.

### Gap for a 4.37 per-class bound with error term

- **Port to 4.37:** OAI CFT.Reciprocity/Spec/Lower/Cyclo.Auxiliary, FrobExpansion, CharacterSums and OrbitReciprocity.
- **Or rebuild from 4.37 Yamaguchi `normConductorArtin_*`:** this would cover general base K, but needs a Hecke-character dictionary from ray class characters to OAI `CFT.Hecke`.
- **Prove vertical growth for `ψ.L ∅`:** OAI's `Thesis/Functional` (completed L) plus PL is a natural route, and the TauCeti PL files could be ported.
- **Build TauCeti FiberCount:** only needed if the base is general K rather than ℚ.
