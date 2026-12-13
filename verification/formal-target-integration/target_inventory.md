# ERH integration — Step 1: exact formal target inventory

**Status:** source inspection only. No theorem is accepted and no Lean elaboration or kernel replay has been performed. No GitHub repository change.

Input: `statements_only.tar.gz`  
SHA-256: `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`

The archive contains **41 root statements, 110 outermost clauses, 7,424 source lines, 1,191 lexically indexed declarations, and 621 explicit `Prop` definitions**. Each exact outermost clause and its local defining proposition is listed below. The JSON registry additionally retains all indexed declarations and source spans, including supporting propositions and definitions.

The quantified ERH clause and EffectiveFaltings shared-function witness are preserved together. Nested quantifiers, hypotheses, and explicit numerical constants are not distributed, weakened, or replaced. The supplied `theorem statement : Statement := sorry` declarations are not included in the source-only modules.

## File index

| Source file | Outer clauses | Explicit Prop definitions | Lines |
|---|---:|---:|---:|
| `AbcInequalityFields.lean` | 3 | 5 | 89 |
| `AbcInequalityRationals.lean` | 1 | 3 | 51 |
| `AbcInequalityRelative.lean` | 2 | 10 | 72 |
| `ArtinHolomorphy.lean` | 1 | 4 | 62 |
| `BogomolovMiyaokaYau.lean` | 7 | 20 | 331 |
| `BombieriLangConjecture.lean` | 2 | 23 | 228 |
| `BombieriLangHeights.lean` | 3 | 48 | 428 |
| `BombieriLangHypersurface.lean` | 3 | 18 | 194 |
| `ClassGroupsAndFields.lean` | 2 | 15 | 142 |
| `DedekindConjecture.lean` | 2 | 3 | 26 |
| `EffectiveFaltings.lean` | 2 | 7 | 124 |
| `EffectiveFaltingsCosets.lean` | 3 | 29 | 433 |
| `EffectiveMordell.lean` | 2 | 7 | 123 |
| `EffectiveMordellSharp.lean` | 2 | 12 | 126 |
| `EffectiveRidout.lean` | 1 | 4 | 55 |
| `EffectiveRoth.lean` | 1 | 2 | 29 |
| `EffectiveShafarevich.lean` | 1 | 5 | 104 |
| `EffectiveSubspace.lean` | 1 | 3 | 77 |
| `ErdosSzemeredi.lean` | 2 | 5 | 65 |
| `ExtendedRiemannHypothesis.lean` | 1 | 1 | 16 |
| `FourTermEquation.lean` | 1 | 4 | 39 |
| `FueterPolyaConjecture.lean` | 2 | 9 | 284 |
| `FueterPolyaExplicit.lean` | 1 | 2 | 21 |
| `HeightConjecture.lean` | 5 | 21 | 312 |
| `LangSilvermanConjecture.lean` | 3 | 22 | 381 |
| `MordellPlaneCurves.lean` | 1 | 4 | 72 |
| `PolynomialValues.lean` | 2 | 7 | 58 |
| `SerreUniformityQuestion.lean` | 4 | 8 | 113 |
| `ShafarevichVarieties.lean` | 2 | 22 | 245 |
| `SharpMordellConjecture.lean` | 8 | 95 | 787 |
| `SkolemPositivity.lean` | 10 | 26 | 215 |
| `SkolemProblem.lean` | 7 | 16 | 183 |
| `SzpiroConjecture.lean` | 3 | 14 | 195 |
| `SzpiroConjectureSharp.lean` | 2 | 15 | 255 |
| `TorsionConjecture.lean` | 2 | 5 | 90 |
| `UniformBombieriLang.lean` | 3 | 11 | 104 |
| `UniformMordellCount.lean` | 1 | 2 | 75 |
| `UniformMordellCountSharp.lean` | 2 | 6 | 118 |
| `VojtaConjecture.lean` | 2 | 28 | 390 |
| `ZilberPinkConjecture.lean` | 4 | 40 | 315 |
| `ZilberPinkHeights.lean` | 3 | 40 | 397 |

## Exact targets and local defining propositions

Line numbers refer to the original archive members. A displayed predicate is its source declaration, not an assertion that it is provable. Unfolded definitions remain in their original namespaces, parameter scopes and context.

### AbcInequalityFields

Original member: `statements_only/AbcInequalityFields.lean`; SHA-256 `6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9`. Root statement at lines 82–85.

```lean
def Statement : Prop :=
  AbcStatement.SharpInequalityAllDegrees ∧
  Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧
  Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree
```

#### AbcInequalityFields.01

```lean
AbcStatement.SharpInequalityAllDegrees
```

Definition `AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees`, lines 57–58:

```lean
def SharpInequalityAllDegrees : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)
```

#### AbcInequalityFields.02

```lean
Arithmetic.FixedDegree.SharpInequalityFixedDegree
```

Definition `AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree`, lines 68–68:

```lean
def SharpInequalityFixedDegree : Prop := ∀ d n : ℕ, SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)
```

#### AbcInequalityFields.03

```lean
Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree
```

Definition `AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree`, lines 76–78:

```lean
def InequalityFixedDegree : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  absoluteLogHeight x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x + (tower 2 (2 ^ 16 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2)))
```


### AbcInequalityRationals

Original member: `statements_only/AbcInequalityRationals.lean`; SHA-256 `3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af`. Root statement at lines 46–47.

```lean
def Statement : Prop :=
  AbcStatement.AbcInequality
```

#### AbcInequalityRationals.01

```lean
AbcStatement.AbcInequality
```

Definition `AbcInequalityRationals.AbcStatement.AbcInequality`, lines 40–40:

```lean
def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)
```


### AbcInequalityRelative

Original member: `statements_only/AbcInequalityRelative.lean`; SHA-256 `1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185`. Root statement at lines 67–68.

```lean
def Statement : Prop :=
  RelativeForm ∧ AllDegrees
```

#### AbcInequalityRelative.01

```lean
RelativeForm
```

Definition `AbcInequalityRelative.RelativeForm`, lines 61–62:

```lean
def RelativeForm : Prop :=
  Arithmetic.FixedDegree.AbcRelativeFixedDegree
```

#### AbcInequalityRelative.02

```lean
AllDegrees
```

Definition `AbcInequalityRelative.AllDegrees`, lines 64–65:

```lean
def AllDegrees : Prop :=
  Arithmetic.ConstantSlope.SlopeTwoExplicit ∧ Arithmetic.ConstantSlope.SlopeOneExplicit
```


### ArtinHolomorphy

Original member: `statements_only/ArtinHolomorphy.lean`; SHA-256 `0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84`. Root statement at lines 57–58.

```lean
def Statement : Prop :=
  ArtinLSeries.ArtinConjecture
```

#### ArtinHolomorphy.01

```lean
ArtinLSeries.ArtinConjecture
```

Definition `ArtinHolomorphy.ArtinLSeries.ArtinConjecture`, lines 42–51:

```lean
def ArtinConjecture : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nontrivial V →
    (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∃ g, ρ g ≠ 1) →
    (∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P) ∧
    ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)
```


### BogomolovMiyaokaYau

Original member: `statements_only/BogomolovMiyaokaYau.lean`; SHA-256 `260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70`. Root statement at lines 320–327.

```lean
def Statement : Prop :=
  Arithmetic.Parshin.SchemeSetting.ComputableBounds ∧
  Arithmetic.Parshin.SchemeSetting.SectionIdentities ∧
  Arithmetic.Parshin.SchemeSetting.DegreeIdentities ∧
  Arithmetic.Parshin.SchemeSetting.NodeIdentities ∧
  Arithmetic.Parshin.SchemeSetting.RankEq ∧
  Arithmetic.Parshin.SchemeSetting.FibreIdentities ∧
  Arithmetic.Parshin.SchemeSetting.GlobalModel
```

#### BogomolovMiyaokaYau.01

```lean
Arithmetic.Parshin.SchemeSetting.ComputableBounds
```

Definition `BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds`, lines 313–314:

```lean
def ComputableBounds : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 1 / (n + 1) ≤ ε →
  BoundsWith g d ε (A (g, d, n))
```

#### BogomolovMiyaokaYau.02

```lean
Arithmetic.Parshin.SchemeSetting.SectionIdentities
```

Definition `BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities`, lines 194–199:

```lean
def SectionIdentities : Prop := ForModels fun {E} _ _ C {𝒳} f i m =>
  (∀ U δ, IsChart f U δ → U ≠ ⊥ → ∃ h, Function.Injective (restrict C i U h) ∧ ∃! ϑ : Ω[C.field⁄E],
    ∀ a, D E C.field (restrict C i U h a) = restrict C i U h (δ a) • ϑ) ∧
  (∀ ω, ω ∈ GlobalSections C f i m ↔ ∀ U h ϑ, IsGenerator C f i U h ϑ → ∃ a, ω = restrict C i U h a • power E m ϑ) ∧
  (∀ ω, ω ∈ GlobalSections C f i m ↔ ∀ y : 𝒳, ∃ U h ϑ a, y ∈ U ∧ IsGenerator C f i U h ϑ ∧ ω = restrict C i U h a • power E m ϑ) ∧
  Module.Finite (𝓞 E) (GlobalSections C f i m) ∧ Submodule.span E (GlobalSections C f i m : Set _) = C.pluriforms ∅ m
```

#### BogomolovMiyaokaYau.03

```lean
Arithmetic.Parshin.SchemeSetting.DegreeIdentities
```

Definition `BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities`, lines 201–209:

```lean
def DegreeIdentities : Prop := ForModels fun {E} _ _ C _ f i m =>
  (∀ t, Transcendental E t → ∃ (n : ℕ) (ξ : Fin n → GlobalSections C f i m) (s : Fin n → C.field), IsFrame C f i m ξ s t) ∧
  ∀ (n : ℕ) (ξ : Fin n → GlobalSections C f i m) s t (a : ℝ≥0), IsFrame C f i m ξ s t → 0 < a →
    wedgeIndex (𝓞 E) ξ ≠ 0 ∧ wedgeIndex (𝓞 E) ξ = Nat.card (GlobalSections C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) ∧
    (∀ σ, 0 < wedgeNorm C a σ m s t ∧ wedgeNorm C a σ m s t < ⊤ ∧
      ∀ c ≠ 0, 0 < integral C a σ m s t c ∧ integral C a σ m s t c < ⊤) ∧
    (∀ σ (c : Fin n → E), integral C a σ m s t (fun j => σ (c j)) = a * C.mass σ m (∑ j, c j • s j) t) ∧
    ∀ (ξ' : Fin n → GlobalSections C f i m) s' t', IsFrame C f i m ξ' s' t' →
      detDegree C 1 ξ' s' t' = detDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)
```

#### BogomolovMiyaokaYau.04

```lean
Arithmetic.Parshin.SchemeSetting.NodeIdentities
```

Definition `BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities`, lines 229–234:

```lean
def NodeIdentities : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : SmoothCurve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), IsModel C f i →
    (∀ y, (¬(f.stalkMap y).hom.FormallySmooth ↔ ∃ m, IsThick f (f y).asIdeal y m) ∧
      ∀ m, IsThick f (f y).asIdeal y m → 0 < m ∧ (∀ m', IsThick f (f y).asIdeal y m' → m' = m) ∧
        ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → IsNode f y (π ^ m)) ∧
    Finite (Σ P : PrimeSpectrum A, Node f P.asIdeal)
```

#### BogomolovMiyaokaYau.05

```lean
Arithmetic.Parshin.SchemeSetting.RankEq
```

Definition `BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq`, lines 271–272:

```lean
def RankEq : Prop := ForCurves fun {_ E} _ _ _ _ _ C C' _ f i => IsModel C' f i → 2 ≤ C.genus →
  finrank (𝓞 E) (GlobalSections C' f i 1) = C.genus ∧ ∀ m ≥ 2, finrank (𝓞 E) (GlobalSections C' f i m) = (2 * m - 1) * (C.genus - 1)
```

#### BogomolovMiyaokaYau.06

```lean
Arithmetic.Parshin.SchemeSetting.FibreIdentities
```

Definition `BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities`, lines 274–278:

```lean
def FibreIdentities : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : SmoothCurve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), IsModel C f i ↔
    IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap A E))) ∧ IsProper f ∧ Flat f ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
        ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode (Limits.pullback.snd f o) y 0
```

#### BogomolovMiyaokaYau.07

```lean
Arithmetic.Parshin.SchemeSetting.GlobalModel
```

Definition `BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel`, lines 300–301:

```lean
def GlobalModel : Prop := ∃ (C : SmoothCurve ℚ) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ 𝒳),
  2 ≤ C.genus ∧ IsStable C f i
```


### BombieriLangConjecture

Original member: `statements_only/BombieriLangConjecture.lean`; SHA-256 `9ce019f156c1238c39ead5dfc1f3d694288314fb43ce786f49dcdb7d1b4f16be`. Root statement at lines 223–224.

```lean
def Statement : Prop :=
  BombieriLangBound ∧ LangVojtaFiniteness
```

#### BombieriLangConjecture.01

```lean
BombieriLangBound
```

Definition `BombieriLangConjecture.BombieriLangBound`, lines 217–218:

```lean
def BombieriLangBound : Prop :=
  Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ∧ Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith fun g => ack 17 (g + 5)
```

#### BombieriLangConjecture.02

```lean
LangVojtaFiniteness
```

Definition `BombieriLangConjecture.LangVojtaFiniteness`, lines 220–221:

```lean
def LangVojtaFiniteness : Prop :=
  Arithmetic.Hyperbolic.Log.LangVojtaGenerated ∧ Arithmetic.Hyperbolic.HyperbolicFinite
```


### BombieriLangHeights

Original member: `statements_only/BombieriLangHeights.lean`; SHA-256 `4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d`. Root statement at lines 424–424.

```lean
def Statement : Prop := WithForms ∧ FromEquations ∧ ExplicitlyComputed
```

#### BombieriLangHeights.01

```lean
WithForms
```

Definition `BombieriLangHeights.WithForms`, lines 415–416:

```lean
def WithForms : Prop :=
  (Arithmetic.DivisorialModels.LangVojtaWith fun g => ack 17 (g + 5)) ∧ LogFormsAreDivisorial
```

#### BombieriLangHeights.02

```lean
FromEquations
```

Definition `BombieriLangHeights.FromEquations`, lines 418–420:

```lean
def FromEquations : Prop :=
  Arithmetic.ProjectiveHeights.Level ∧ Arithmetic.ProjectiveHeights.General ∧ Arithmetic.ProjectiveHeights.Special ∧ Arithmetic.ProjectiveHeights.Hyperbolic ∧
    Arithmetic.LogarithmicHeights.General ∧ Arithmetic.LogarithmicHeights.Special ∧ Arithmetic.LogarithmicHeights.Hyperbolic
```

#### BombieriLangHeights.03

```lean
ExplicitlyComputed
```

Definition `BombieriLangHeights.ExplicitlyComputed`, lines 422–422:

```lean
def ExplicitlyComputed : Prop := Arithmetic.SearchHeights.HyperbolicAlgorithm
```


### BombieriLangHypersurface

Original member: `statements_only/BombieriLangHypersurface.lean`; SHA-256 `656d1e474e1d75ad4d2750290beeb145f9e67e87819948add4e20e280a4d5e2b`. Root statement at lines 190–190.

```lean
def Statement : Prop := WithForms ∧ FromEquations ∧ Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist
```

#### BombieriLangHypersurface.01

```lean
WithForms
```

Definition `BombieriLangHypersurface.WithForms`, lines 184–184:

```lean
def WithForms : Prop := Arithmetic.DivisorialModels.OneHypersurface fun g => ack 17 (g + 5)
```

#### BombieriLangHypersurface.02

```lean
FromEquations
```

Definition `BombieriLangHypersurface.FromEquations`, lines 186–188:

```lean
def FromEquations : Prop :=
  (Arithmetic.ProjectiveHeights.GeneralOver fun g => ack 19 (g + 6)) ∧
    Arithmetic.ProjectiveHeights.OneHypersurfaceOver fun g => ack 19 (g + 6)
```

#### BombieriLangHypersurface.03

```lean
Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist
```

Definition `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist`, lines 173–180:

```lean
def SizedDataExist : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ), IsGeneralType k V.functionField n →
    ∃ (θ : k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (m : ℕ) (T : Fin n → Fin (V.M + 1))
      (f : Fin (n + 1) → V.functionField) (g₀ : ℕ), ∀ g, g₀ ≤ g →
      let w := indeterminateValues V θ hb
      let t := fun l => w (some (T l))
      IntermediateField.adjoin ℚ {θ} = ⊤ ∧ V.M + m ≤ g ∧ AlgebraicIndependent ℚ t ∧ (∀ o, EffectiveForm.AlgOfSize g t (w o)) ∧
        (∀ i, EffectiveForm.QuotOfSize g w (f i)) ∧ BigDivisorial k m t f
```


### ClassGroupsAndFields

Original member: `statements_only/ClassGroupsAndFields.lean`; SHA-256 `f9639ab93cd0eabaa42d1cdc0296d9b809e9c266a888864785048431947370af`. Root statement at lines 137–138.

```lean
def Statement : Prop :=
  ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials ∧ ExplicitBounds.CountingFieldsBounds.TowerConstants.countsSixExponentials
```

#### ClassGroupsAndFields.01

```lean
ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials
```

Definition `ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials`, lines 131–133:

```lean
def CountsFiveExponentials : Prop := UnramifiedOutsideWith fiveExponentialsConstant ∧
  DiscriminantMultiplicityWith fiveExponentialsConstant ∧ NearlyLinearWith fiveExponentialsConstant ∧ MalleUpperWith fiveExponentialsConstant ∧
      ClassGroupTorsionWith fun d l g => fiveExponentialsConstant ((d + 1) * l) g
```

#### ClassGroupsAndFields.02

```lean
ExplicitBounds.CountingFieldsBounds.TowerConstants.countsSixExponentials
```

Definition `ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.countsSixExponentials`, lines 96–96:

```lean
def countsSixExponentials : Prop := CountingFieldsBounds.AllCountsWith towerConst
```


### DedekindConjecture

Original member: `statements_only/DedekindConjecture.lean`; SHA-256 `80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4`. Root statement at lines 22–22.

```lean
def Statement : Prop := Quotient ∧ Compositum
```

#### DedekindConjecture.01

```lean
Quotient
```

Definition `DedekindConjecture.Quotient`, lines 10–13:

```lean
def Quotient : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * dedekindZeta k s = dedekindZeta K s
```

#### DedekindConjecture.02

```lean
Compositum
```

Definition `DedekindConjecture.Compositum`, lines 15–20:

```lean
def Compositum : Prop :=
  ∀ (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField M]
    [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re →
        g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s
```


### EffectiveFaltings

Original member: `statements_only/EffectiveFaltings.lean`; SHA-256 `ae802dc4960fcbc48abc505a0fdb9defbc25b37186034dfa04fb6fdc0ddf3d5e`. Root statement at lines 119–120.

```lean
def Statement : Prop :=
  (∃ a : ℕ → ℕ, StatementWith a) ∧ AbelianSetting.AdditionLawsExist
```

#### EffectiveFaltings.01

```lean
(∃ a : ℕ → ℕ, StatementWith a)
```

Definition `EffectiveFaltings.StatementWith`, lines 116–117:

```lean
def StatementWith (a : ℕ → ℕ) : Prop :=
  Computable a ∧ (AbelianSetting.OffCosetsWith a fun g d => a (g + d)) ∧ ∀ b, a b ≤ ack 17 (b + 5)
```

a : ℕ → ℕ; the enclosing existential remains part of the original clause.

#### EffectiveFaltings.02

```lean
AbelianSetting.AdditionLawsExist
```

Definition `EffectiveFaltings.AbelianSetting.AdditionLawsExist`, lines 107–112:

```lean
def AdditionLawsExist : Prop :=
  ∀ (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left),
    IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ ∧
      (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
        ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) ∧ c.IsLawOn X law
```


### EffectiveFaltingsCosets

Original member: `statements_only/EffectiveFaltingsCosets.lean`; SHA-256 `51fd4eed0ad55569f90d76bbef394f6541ec0a6194cb39dc4c743f999685a3cb`. Root statement at lines 428–429.

```lean
def Statement : Prop :=
  ExplicitWith Arithmetic.VojtaEffective.vojtaConst ∧ AckermannBounds ∧ CutOutInWeight
```

#### EffectiveFaltingsCosets.01

```lean
ExplicitWith Arithmetic.VojtaEffective.vojtaConst
```

Definition `EffectiveFaltingsCosets.ExplicitWith`, lines 412–418:

```lean
def ExplicitWith (V : ℕ → ℕ) : Prop :=
  (∀ j : ℕ, Computable (Arithmetic.VojtaInequality.EffectiveForm.jump^[j] V)) ∧
  (∀ j b : ℕ, Arithmetic.VojtaInequality.EffectiveForm.jump^[j] V b ≤ ack (12 + j) (b + 5)) ∧
  AbelianSetting.AdditionLawsExist ∧
  (AbelianSetting.OffCosetsWith (Arithmetic.VojtaInequality.EffectiveForm.jump^[5] V) fun g d => Arithmetic.VojtaInequality.EffectiveForm.jump^[5] V (g + d)) ∧
  (Corollaries.LogCotangent.CosetsUniform (Arithmetic.VojtaInequality.EffectiveForm.jump^[4] V) fun g d => Arithmetic.VojtaInequality.EffectiveForm.jump^[4] V (g + d)) ∧
  Corollaries.LogCotangent.CosetListWith (Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V) fun g d => Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V (g + d)
```

#### EffectiveFaltingsCosets.02

```lean
AckermannBounds
```

Definition `EffectiveFaltingsCosets.AckermannBounds`, lines 420–422:

```lean
def AckermannBounds : Prop :=
  (AbelianSetting.OffCosetsWith (fun g => ack 17 (g + 5)) fun g d => ack 17 (g + d + 5)) ∧
  Corollaries.LogCotangent.CosetListWith (fun g => ack 18 (g + 5)) fun g d => ack 18 (g + d + 5)
```

#### EffectiveFaltingsCosets.03

```lean
CutOutInWeight
```

Definition `EffectiveFaltingsCosets.CutOutInWeight`, lines 424–426:

```lean
def CutOutInWeight : Prop :=
  AbelianSetting.OffCutCosetsWith (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))
    fun g => (g + 2) ^ (2 * (g + 2) ^ 2)
```


### EffectiveMordell

Original member: `statements_only/EffectiveMordell.lean`; SHA-256 `ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a`. Root statement at lines 106–107.

```lean
def Statement : Prop :=
  Arithmetic.CurveHeights.Plane ∧ Arithmetic.SmoothCurve.PlaneGenus
```

#### EffectiveMordell.01

```lean
Arithmetic.CurveHeights.Plane
```

Definition `EffectiveMordell.Arithmetic.CurveHeights.Plane`, lines 47–52:

```lean
def Plane : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.AlgebraicNumbers)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    PlaneModel.HasLargeHeight (MvPolynomial.map i G) → (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      AbcStatement.absoluteLogHeight (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)
```

#### EffectiveMordell.02

```lean
Arithmetic.SmoothCurve.PlaneGenus
```

Definition `EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus`, lines 101–102:

```lean
def PlaneGenus : Prop := ∀ G : MvPolynomial (Fin 2) AlgebraicNumbers, HasLargeHeight G ↔ Irreducible G ∧
  ∃ (C : SmoothCurve AlgebraicNumbers) (x y : C.field), Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus
```

#### Additional explicitly named proposition (not a conjunct of `Statement`)

`EffectiveMordell.JointStatement`, lines 114–119:

```lean
def JointStatement : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Arithmetic.PlaneModel.AlgebraicNumbers)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    HasModel (MvPolynomial.map i G) → (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      AbcStatement.absoluteLogHeight (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)
```


### EffectiveMordellSharp

Original member: `statements_only/EffectiveMordellSharp.lean`; SHA-256 `4f9466274fd650396006e1d18a877d755c09e73ea7d721bc511311e0a1590566`. Root statement at lines 121–122.

```lean
def Statement : Prop :=
  Special ∧ AllDegrees
```

#### EffectiveMordellSharp.01

```lean
Special
```

Definition `EffectiveMordellSharp.Special`, lines 115–116:

```lean
def Special : Prop :=
  Arithmetic.CurveHeights.SmoothPlane ∧ Arithmetic.CurveHeights.Superelliptic
```

#### EffectiveMordellSharp.02

```lean
AllDegrees
```

Definition `EffectiveMordellSharp.AllDegrees`, lines 118–119:

```lean
def AllDegrees : Prop :=
  Arithmetic.IntegralPoints.AllDegrees.Mordell ∧ Arithmetic.IntegralPoints.AllDegrees.Siegel
```


### EffectiveRidout

Original member: `statements_only/EffectiveRidout.lean`; SHA-256 `ce500f6345c95ab8eecc511ab8f7e1187b9ef841be0f943d21fb9b71f4e27a2d`. Root statement at lines 50–51.

```lean
def Statement : Prop :=
  Arithmetic.Roth.ridoutWith_explicit
```

#### EffectiveRidout.01

```lean
Arithmetic.Roth.ridoutWith_explicit
```

Definition `EffectiveRidout.Arithmetic.Roth.ridoutWith_explicit`, lines 46–46:

```lean
def ridoutWith_explicit : Prop := RidoutWith ridoutExplicit
```


### EffectiveRoth

Original member: `statements_only/EffectiveRoth.lean`; SHA-256 `c7f5da17aac794d893f722db38bf2534de79d57581eecdd2e53d6f3cf576f548`. Root statement at lines 24–25.

```lean
def Statement : Prop :=
  ExplicitBounds.RothTheorem.rpow_lt_abs_sub_of_rothExplicitThreshold
```

#### EffectiveRoth.01

```lean
ExplicitBounds.RothTheorem.rpow_lt_abs_sub_of_rothExplicitThreshold
```

Definition `EffectiveRoth.ExplicitBounds.RothTheorem.rpow_lt_abs_sub_of_rothExplicitThreshold`, lines 15–20:

```lean
def rpow_lt_abs_sub_of_rothExplicitThreshold : Prop := ∀ (n : ℕ) (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (hy : 0 < y)
    (hC : rothExplicitThreshold f.natDegree n * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤
      Real.log y),
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y|
```


### EffectiveShafarevich

Original member: `statements_only/EffectiveShafarevich.lean`; SHA-256 `6db94726324e3b09d3a19411c5a3735c53e7ee6b5bfbd566e4d5012b16be32dd`. Root statement at lines 99–100.

```lean
def Statement : Prop :=
  Arithmetic.SmoothCurve.SmallModel (fun b => ack 28 (b + 5))
```

#### EffectiveShafarevich.01

```lean
Arithmetic.SmoothCurve.SmallModel (fun b => ack 28 (b + 5))
```

Definition `EffectiveShafarevich.Arithmetic.SmoothCurve.SmallModel`, lines 93–95:

```lean
def SmallModel (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F)
  (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ C.genus → C.IsGoodOutside S →
    HasPlaneModel F C.field (8 * C.genus - 8) (A (C.genus + finrank ℚ F) * conductorSize F S)
```


### EffectiveSubspace

Original member: `statements_only/EffectiveSubspace.lean`; SHA-256 `6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7`. Root statement at lines 72–73.

```lean
def Statement : Prop :=
  ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound
```

#### EffectiveSubspace.01

```lean
ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound
```

Definition `EffectiveSubspace.ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound`, lines 61–68:

```lean
def exists_hyperplane_of_singleBound : Prop := ∀ (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin r → Fin R)
    (fF : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : Frames L T fI fF) (x : Fin r → K)
    (hx : x ≠ 0)
    (hle : leftHandSide L T fI fF x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x))
    (hlt : singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x),
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)
```


### ErdosSzemeredi

Original member: `statements_only/ErdosSzemeredi.lean`; SHA-256 `2d5088decf56c641885be63a178bd882cf7690d654696a39921437ce50d12384`. Root statement at lines 60–61.

```lean
def Statement : Prop :=
  Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets ∧ Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms
```

#### ErdosSzemeredi.01

```lean
Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets
```

Definition `ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets`, lines 52–52:

```lean
def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)
```

#### ErdosSzemeredi.02

```lean
Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms
```

Definition `ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms`, lines 54–54:

```lean
def ManyTerms : Prop := ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)
```


### ExtendedRiemannHypothesis

Original member: `statements_only/ExtendedRiemannHypothesis.lean`; SHA-256 `babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f`. Root statement at lines 8–12.

```lean
def Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)
```

#### ExtendedRiemannHypothesis.01

```lean
∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)
```

For each F, one function Z must satisfy all three conditions.

Linked conditions within the same existential witness:

```lean
Differentiable ℂ Z
(∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s)
(∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)
```


### FourTermEquation

Original member: `statements_only/FourTermEquation.lean`; SHA-256 `d3f2dd28ba65e089b505f5f7b7d706464e4b41dcfa8828cb2b170cd33820ca2e`. Root statement at lines 34–35.

```lean
def Statement : Prop :=
  Bound
```

#### FourTermEquation.01

```lean
Bound
```

Definition `FourTermEquation.Bound`, lines 31–32:

```lean
def Bound : Prop :=
  Arithmetic.PlaneOctic.OffLines
```


### FueterPolyaConjecture

Original member: `statements_only/FueterPolyaConjecture.lean`; SHA-256 `6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92`. Root statement at lines 279–280.

```lean
def Statement : Prop :=
  IntegerStatement ∧ RationalCase
```

#### FueterPolyaConjecture.01

```lean
IntegerStatement
```

Definition `FueterPolyaConjecture.IntegerStatement`, lines 267–270:

```lean
def IntegerStatement : Prop :=
  Arithmetic.Deduction.BinaryValues.PairingUnique ∧
  Arithmetic.Deduction.BinaryValues.NotOntoNat ∧
  Arithmetic.Deduction.BinaryValues.NoIntPairing
```

#### FueterPolyaConjecture.02

```lean
RationalCase
```

Definition `FueterPolyaConjecture.RationalCase`, lines 276–277:

```lean
def RationalCase : Prop :=
  RationalStatement Arithmetic.Deduction.RationalValues.termsConst
```


### FueterPolyaExplicit

Original member: `statements_only/FueterPolyaExplicit.lean`; SHA-256 `86a32ddbafe5c734f6c135d3c512ee8f8b90f5101b6bbc52ee867118e7df6849`. Root statement at lines 16–17.

```lean
def Statement : Prop :=
  Arithmetic.Deduction.RationalValues.InjectiveFrom 421
```

#### FueterPolyaExplicit.01

```lean
Arithmetic.Deduction.RationalValues.InjectiveFrom 421
```

Definition `FueterPolyaExplicit.Arithmetic.Deduction.RationalValues.InjectiveFrom`, lines 11–12:

```lean
def InjectiveFrom (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n
```


### HeightConjecture

Original member: `statements_only/HeightConjecture.lean`; SHA-256 `0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1`. Root statement at lines 303–308.

```lean
def Statement : Prop :=
  Arithmetic.AbelianHeights.Semiabelian.StableHeightWith (fun g n d => ack 28 (g + n + d + 5)) ∧
  Arithmetic.AbelianHeights.Dual.StableNeronHeightWith (fun g n d => ack 28 (g + n + d + 5)) ∧
  Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable ∧
  Arithmetic.AbelianHeights.Semiabelian.SlopeSharp ∧
  Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies
```

#### HeightConjecture.01

```lean
Arithmetic.AbelianHeights.Semiabelian.StableHeightWith (fun g n d => ack 28 (g + n + d + 5))
```

Definition `HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.StableHeightWith`, lines 291–292:

```lean
def StableHeightWith (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ForAllVarieties C fun _ _ _ _ m H => IsGLB (bounds m) (stableHeight m) ∧ stableHeight m ≤ H
```

#### HeightConjecture.02

```lean
Arithmetic.AbelianHeights.Dual.StableNeronHeightWith (fun g n d => ack 28 (g + n + d + 5))
```

Definition `HeightConjecture.Arithmetic.AbelianHeights.Dual.StableNeronHeightWith`, lines 225–230:

```lean
def StableNeronHeightWith (C : ℕ → ℕ → ℕ → ℕ) : Prop := ForAllVarieties C fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : AbelianVariety L') [Algebra A.functionField A'.functionField],
    IsCompositum (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.functionField A'.functionField) →
      ∀ 𝒩 : SmoothModel A' (𝓞 L'), 𝒩.IsNeron ∨ IsProper 𝒩.hom →
        DegreeBelow m (𝒩.multipliers (m.formIn L' A'.functionField)) H
```

#### HeightConjecture.03

```lean
Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable
```

Definition `HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable`, lines 284–289:

```lean
def DegreeIsStable : Prop := ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L]
  (A : AbelianVariety K) (m : TopFormModel K A.functionField A.dim) (b : K →+* L) (A' : AbelianVariety L)
  [Algebra A.functionField A'.functionField], m.Regular →
  IsCompositum b (algebraMap K _) (algebraMap L _) (algebraMap A.functionField A'.functionField) →
    ∀ 𝒢 𝒩 : SmoothModel A' (𝓞 L), HasSemiabelianReduction 𝒢 → 𝒩.IsNeron ∨ 𝒩 = 𝒢 →
      ∀ H, DegreeBelow m (𝒩.multipliers (m.formIn L A'.functionField)) H ↔ stableHeight m ≤ H
```

#### HeightConjecture.04

```lean
Arithmetic.AbelianHeights.Semiabelian.SlopeSharp
```

Definition `HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.SlopeSharp`, lines 294–297:

```lean
def SlopeSharp : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (g : ℕ) (a C : ℝ),
  0 < g → a < g / 2 → ∃ (A : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (m : TopFormModel K A.functionField A.dim), A.dim = g ∧ (∀ w ∉ S, A.HasGoodReductionAt w) ∧ m.Regular ∧
      a * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) + C < stableHeight m
```

#### HeightConjecture.05

```lean
Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies
```

Definition `HeightConjecture.Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies`, lines 232–236:

```lean
def AllVarietiesOccurInFamilies : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K),
    (∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.HasGoodReductionAt w) ∧
    ∃ m : TopFormModel K A.functionField A.dim, m.Regular ∧ ∀ m' : TopFormModel K A.functionField A.dim,
      m'.Regular ↔ ∃ a : K, m'.formIn K A.functionField = algebraMap K A.functionField a • m.formIn K A.functionField
```


### LangSilvermanConjecture

Original member: `statements_only/LangSilvermanConjecture.lean`; SHA-256 `2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1`. Root statement at lines 376–377.

```lean
def Statement : Prop :=
  CanonicalHeights.PolynomialBounds.LangSilverman ∧ CanonicalHeights.PolynomialBounds.OverGround ∧ CanonicalHeights.PolynomialBounds.HeightGap
```

#### LangSilvermanConjecture.01

```lean
CanonicalHeights.PolynomialBounds.LangSilverman
```

Definition `LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.LangSilverman`, lines 355–355:

```lean
def LangSilverman : Prop := ForAllData fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, Generates {P} → Below A (B * c.canon P)
```

#### LangSilvermanConjecture.02

```lean
CanonicalHeights.PolynomialBounds.OverGround
```

Definition `LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.OverGround`, lines 370–372:

```lean
def OverGround : Prop := ForAllData fun {_ _ A _} c B => A.dim ≠ 0 → (∀ P, Generates {P} → Over A (B * c.canon P)) ∧
  (∀ t, Generates {P | c.canon P ≤ t} → Over A (B * t)) ∧ ∀ (r : ℕ) (P : Fin r → RationalPoint A), LinearIndependent ℤ P →
    Generates (Set.range P) → Over A ((B * r) ^ r * c.reg P)
```

#### LangSilvermanConjecture.03

```lean
CanonicalHeights.PolynomialBounds.HeightGap
```

Definition `LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.HeightGap`, lines 357–359:

```lean
def HeightGap : Prop := ForAllData fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.canon P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (RationalPoint A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.canon P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)
```


### MordellPlaneCurves

Original member: `statements_only/MordellPlaneCurves.lean`; SHA-256 `c13055d5ae5ec9e3734edc6b80d12c4aab876976b381642a136bb65ffc3b9b47`. Root statement at lines 67–68.

```lean
def Statement : Prop :=
  ExplicitBounds.CurveHeights.mordell_height_max_le
```

#### MordellPlaneCurves.01

```lean
ExplicitBounds.CurveHeights.mordell_height_max_le
```

Definition `MordellPlaneCurves.ExplicitBounds.CurveHeights.mordell_height_max_le`, lines 57–63:

```lean
def mordell_height_max_le : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (η : ℝ) (hδ : G.totalDegree ≤ δ)
    (hG : PlaneModel.HasLargeHeight (MvPolynomial.map i G)) (hη : ∀ m, absoluteLogHeight (G.coeff m) ≤ η) (x y : K)
    (h : MvPolynomial.eval ![x, y] G = 0),
    max (absoluteLogHeight x) (absoluteLogHeight y) ≤ (15 * δ * finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * finrank ℚ K) *
      (1 + η + Real.log |(discr K : ℝ)|) +
        (15 * δ * finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * finrank ℚ K)
```


### PolynomialValues

Original member: `statements_only/PolynomialValues.lean`; SHA-256 `d354dfbd3fbecd32f074da5291bb9b642f463c50a55f3ad24ce0c7504d61107a`. Root statement at lines 53–54.

```lean
def Statement : Prop :=
  FewValues ∧ Sectors
```

#### PolynomialValues.01

```lean
FewValues
```

Definition `PolynomialValues.FewValues`, lines 47–48:

```lean
def FewValues : Prop :=
  Arithmetic.Deduction.BinaryValues.FewIfBelow
```

#### PolynomialValues.02

```lean
Sectors
```

Definition `PolynomialValues.Sectors`, lines 50–51:

```lean
def Sectors : Prop :=
  Arithmetic.Deduction.AnySector.DegreeTwo ∧ Arithmetic.Deduction.SectorPacking.SectorPacking
```


### SerreUniformityQuestion

Original member: `statements_only/SerreUniformityQuestion.lean`; SHA-256 `3b3654d52d7d8096451c355c56aec2aa982cf050ce5f8dd8384aad0d6473f8cc`. Root statement at lines 105–109.

```lean
def Statement : Prop :=
  LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧
  StrongUniformity ∧
  SerreUniformity ∧
  SerreUniformityRatAbove (2 ^ 2 ^ 161)
```

#### SerreUniformityQuestion.01

```lean
LargeImageAbove (2 ^ 2 ^ 2 ^ 20)
```

Definition `SerreUniformityQuestion.LargeImageAbove`, lines 101–103:

```lean
def LargeImageAbove (c : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic], WithoutComplexMultiplication W → ∀ p : ℕ, p.Prime →
    c * finrank ℚ F ^ 4 < p → ContainsSpecialLinear W p ∧ (¬(p : ℤ) ∣ discr F → Full W p)
```

#### SerreUniformityQuestion.02

```lean
StrongUniformity
```

Definition `SerreUniformityQuestion.StrongUniformity`, lines 47–57:

```lean
def StrongUniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ 2 ^ (360 * finrank ℚ F ^ 2 + 13) < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 ∨ ¬ (p : ℤ) ∣ discr F →
          ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
            Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
              e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)
```

#### SerreUniformityQuestion.03

```lean
SerreUniformity
```

Definition `SerreUniformityQuestion.SerreUniformity`, lines 67–77:

```lean
def SerreUniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) * (2 + Nat.log 2 (discr F).natAbs) ^ 120 < p →
    ¬ (p : ℤ) ∣ discr F →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)
```

#### SerreUniformityQuestion.04

```lean
SerreUniformityRatAbove (2 ^ 2 ^ 161)
```

Definition `SerreUniformityQuestion.SerreUniformityRatAbove`, lines 87–96:

```lean
def SerreUniformityRatAbove (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : ℚ →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → B < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)
```


### ShafarevichVarieties

Original member: `statements_only/ShafarevichVarieties.lean`; SHA-256 `a753bc1bb1db405210164e92c3853bb2bdc9b36cba8c22ea7befaa2a34f4ca43`. Root statement at lines 240–241.

```lean
def Statement : Prop :=
  Hypersurfaces ∧ Varieties
```

#### ShafarevichVarieties.01

```lean
Hypersurfaces
```

Definition `ShafarevichVarieties.Hypersurfaces`, lines 234–235:

```lean
def Hypersurfaces : Prop :=
  SmoothHypersurfaces.EffectiveCase.Count ∧ SmoothHypersurfaces.EffectiveCase.Szpiro
```

#### ShafarevichVarieties.02

```lean
Varieties
```

Definition `ShafarevichVarieties.Varieties`, lines 237–238:

```lean
def Varieties : Prop :=
  ProjectiveVarieties.GeneralCase.General
```


### SharpMordellConjecture

Original member: `statements_only/SharpMordellConjecture.lean`; SHA-256 `2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283`. Root statement at lines 782–783.

```lean
def Statement : Prop :=
  ExplicitInequalities ∧ SharpInequality ∧ Comparisons ∧ ExplicitConstantsForm ∧ AckermannBounds ∧ AuxiliaryInequalities ∧ Families ∧ Rings
```

#### SharpMordellConjecture.01

```lean
ExplicitInequalities
```

Definition `SharpMordellConjecture.ExplicitInequalities`, lines 748–750:

```lean
def ExplicitInequalities : Prop :=
  (Arithmetic.SmoothCurve.SharpMordellExplicit fun s => ack 19 (s + 5)) ∧
    Arithmetic.SmoothCurve.SharpMordellAllWith fun s => ack 19 (s + 5)
```

#### SharpMordellConjecture.02

```lean
SharpInequality
```

Definition `SharpMordellConjecture.SharpInequality`, lines 752–753:

```lean
def SharpInequality : Prop :=
  Arithmetic.SmoothCurve.PsiExists ∧ Arithmetic.SmoothCurve.SharpMordellAll ∧ Arithmetic.SmoothCurve.FiniteBad
```

#### SharpMordellConjecture.03

```lean
Comparisons
```

Definition `SharpMordellConjecture.Comparisons`, lines 755–757:

```lean
def Comparisons : Prop :=
  Arithmetic.SmoothCurve.Complete ∧ Arithmetic.SmoothCurve.Comparable ∧ Arithmetic.SmoothCurve.PsiOfOne ∧
    Arithmetic.SmoothCurve.SharpMordellAllWith (Arithmetic.MilnorWood.nestedBound 24)
```

#### SharpMordellConjecture.04

```lean
ExplicitConstantsForm
```

Definition `SharpMordellConjecture.ExplicitConstantsForm`, lines 762–764:

```lean
def ExplicitConstantsForm : Prop :=
  Arithmetic.SmoothCurve.DiscIsPsi ∧ Arithmetic.SmoothCurve.SharpMordellDisc (Arithmetic.MilnorWood.nestedBound 24) ∧
    Arithmetic.SmoothCurve.DiscsOfWeil ∧ Least
```

#### SharpMordellConjecture.05

```lean
AckermannBounds
```

Definition `SharpMordellConjecture.AckermannBounds`, lines 766–769:

```lean
def AckermannBounds : Prop :=
  (Arithmetic.SmoothCurve.SharpMordellWith fun s => ack 19 (s + 5)) ∧
  (Arithmetic.SmoothCurve.DiscMordell fun s => ack 19 (s + 5)) ∧
  Arithmetic.SmoothCurve.HeightAckermannBounds ∧ Arithmetic.SmoothCurve.CanonicalAckermannBounds ∧ Arithmetic.SmoothCurve.DivisorAckermannBounds
```

#### SharpMordellConjecture.06

```lean
AuxiliaryInequalities
```

Definition `SharpMordellConjecture.AuxiliaryInequalities`, lines 771–772:

```lean
def AuxiliaryInequalities : Prop :=
  Arithmetic.SmoothCurve.WeilOfDiscs ∧ Arithmetic.SmoothCurve.PsiFibre ∧ Arithmetic.SmoothCurve.SharpMordell
```

#### SharpMordellConjecture.07

```lean
Families
```

Definition `SharpMordellConjecture.Families`, lines 774–777:

```lean
def Families : Prop :=
  (∀ g n : ℕ, 2 < 2 * g + n → Arithmetic.SmoothCurve.PointedHeight g n) ∧
  Arithmetic.SmoothCurve.DivisorForms ∧
  Arithmetic.SmoothCurve.SplittingProperties
```

#### SharpMordellConjecture.08

```lean
Rings
```

Definition `SharpMordellConjecture.Rings`, lines 779–780:

```lean
def Rings : Prop :=
  Arithmetic.MilnorWood.PointHeightDiagonal ∧ Arithmetic.MilnorWood.PairHeightDiagonal
```


### SkolemPositivity

Original member: `statements_only/SkolemPositivity.lean`; SHA-256 `f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7`. Root statement at lines 201–211.

```lean
def Statement : Prop :=
  Arithmetic.Roth.Positivity.ClassFormExists ∧
  Arithmetic.Roth.Positivity.ClassFormCount ∧
  Arithmetic.Roth.Positivity.SignThresholdEffective ∧
  Arithmetic.Roth.Positivity.PositivityStableOrOscillating ∧
  Arithmetic.Roth.Positivity.PositivityTame ∧
  Arithmetic.Roth.Positivity.PositivitySimpleDominant ∧
  Arithmetic.Roth.Positivity.PositivityOrderFive ∧
  Arithmetic.Roth.Positivity.simpleListDominant ∧
  Arithmetic.Roth.Positivity.positivitySimple ∧
  Arithmetic.Roth.Positivity.ultimatePositivitySimple
```

#### SkolemPositivity.01

```lean
Arithmetic.Roth.Positivity.ClassFormExists
```

Definition `SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists`, lines 116–118:

```lean
def ClassFormExists : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q
```

#### SkolemPositivity.02

```lean
Arithmetic.Roth.Positivity.ClassFormCount
```

Definition `SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount`, lines 120–123:

```lean
def ClassFormCount : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (skolemPeriod k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k
```

#### SkolemPositivity.03

```lean
Arithmetic.Roth.Positivity.SignThresholdEffective
```

Definition `SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdEffective`, lines 131–131:

```lean
def SignThresholdEffective : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ SignThresholdWith N
```

#### SkolemPositivity.04

```lean
Arithmetic.Roth.Positivity.PositivityStableOrOscillating
```

Definition `SkolemPositivity.Arithmetic.Roth.Positivity.PositivityStableOrOscillating`, lines 155–158:

```lean
def PositivityStableOrOscillating : Prop :=
  ClassDichotomyEffective (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) ∧
    PositivityDecisionOn (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q) ∧
      UltimatePositivityDecisionOn (fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q)
```

#### SkolemPositivity.05

```lean
Arithmetic.Roth.Positivity.PositivityTame
```

Definition `SkolemPositivity.Arithmetic.Roth.Positivity.PositivityTame`, lines 164–167:

```lean
def PositivityTame : Prop :=
  ClassDichotomyEffective (fun _ β Q => IsTameClass β Q) ∧
    PositivityDecisionOn (fun _ β Q => IsTameClass β Q) ∧
      UltimatePositivityDecisionOn (fun _ β Q => IsTameClass β Q)
```

#### SkolemPositivity.06

```lean
Arithmetic.Roth.Positivity.PositivitySimpleDominant
```

Definition `SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant`, lines 160–162:

```lean
def PositivitySimpleDominant : Prop :=
  PositivityDecisionOn (fun _ β Q => dominantDegree β Q = 0) ∧
    UltimatePositivityDecisionOn (fun _ β Q => dominantDegree β Q = 0)
```

#### SkolemPositivity.07

```lean
Arithmetic.Roth.Positivity.PositivityOrderFive
```

Definition `SkolemPositivity.Arithmetic.Roth.Positivity.PositivityOrderFive`, lines 169–173:

```lean
def PositivityOrderFive : Prop :=
  ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
    ∀ a init : List ℤ, IsRecList a init → a.length ≤ 5 →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m) ∧
        (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m)
```

#### SkolemPositivity.08

```lean
Arithmetic.Roth.Positivity.simpleListDominant
```

Definition `SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant`, lines 185–187:

```lean
def simpleListDominant : Prop :=
    ∀ a init : List ℤ, IsSimpleList a init → IsRecList a init ∧
      ClassesSatisfy (fun _ β Q => dominantDegree β Q = 0) a.length (listRecurrence a init)
```

#### SkolemPositivity.09

```lean
Arithmetic.Roth.Positivity.positivitySimple
```

Definition `SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple`, lines 189–191:

```lean
def positivitySimple : Prop :=
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)
```

#### SkolemPositivity.10

```lean
Arithmetic.Roth.Positivity.ultimatePositivitySimple
```

Definition `SkolemPositivity.Arithmetic.Roth.Positivity.ultimatePositivitySimple`, lines 193–195:

```lean
def ultimatePositivitySimple : Prop :=
    ∃ g : List ℤ × List ℤ → Bool, Computable g ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence a init m)
```


### SkolemProblem

Original member: `statements_only/SkolemProblem.lean`; SHA-256 `5f819c7d08826e7ef3391ecaaf0547d56b1f05c4b093e170213f497bba86a19b`. Root statement at lines 172–179.

```lean
def Statement : Prop :=
  Arithmetic.Roth.Subspace.SkolemDecidable ∧
  Arithmetic.Roth.Subspace.SkolemZeroSet ∧
  Arithmetic.Roth.Subspace.skolemBound_explicit ∧
  Arithmetic.Roth.Subspace.computable_skolemExplicit ∧
  Arithmetic.Roth.Subspace.positivityDecision ∧
  Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit ∧
  Arithmetic.Roth.Subspace.positivity_explicit
```

#### SkolemProblem.01

```lean
Arithmetic.Roth.Subspace.SkolemDecidable
```

Definition `SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable`, lines 33–33:

```lean
def SkolemDecidable : Prop := ComputablePred fun p : List ℤ × List ℤ => ∃ k, recSeqList p.1 p.2 k = 0
```

#### SkolemProblem.02

```lean
Arithmetic.Roth.Subspace.SkolemZeroSet
```

Definition `SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet`, lines 35–37:

```lean
def SkolemZeroSet : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧ ∀ (p : List ℤ × List ℤ) (k : ℕ),
    recSeqList p.1 p.2 k = 0 ↔ k ∈ (Z p).1 ∨ ∃ progression ∈ (Z p).2, progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2
```

#### SkolemProblem.03

```lean
Arithmetic.Roth.Subspace.skolemBound_explicit
```

Definition `SkolemProblem.Arithmetic.Roth.Subspace.skolemBound_explicit`, lines 102–102:

```lean
def skolemBound_explicit : Prop := SkolemBound skolemExplicit
```

#### SkolemProblem.04

```lean
Arithmetic.Roth.Subspace.computable_skolemExplicit
```

Definition `SkolemProblem.Arithmetic.Roth.Subspace.computable_skolemExplicit`, lines 108–108:

```lean
def computable_skolemExplicit : Prop := Computable₂ skolemExplicit
```

#### SkolemProblem.05

```lean
Arithmetic.Roth.Subspace.positivityDecision
```

Definition `SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision`, lines 156–158:

```lean
def positivityDecision : Prop :=
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)
```

#### SkolemProblem.06

```lean
Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit
```

Definition `SkolemProblem.Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit`, lines 114–114:

```lean
def skolemZerosPeriodic_explicit : Prop := SkolemZerosPeriodic skolemPeriod skolemExplicit
```

#### SkolemProblem.07

```lean
Arithmetic.Roth.Subspace.positivity_explicit
```

Definition `SkolemProblem.Arithmetic.Roth.Subspace.positivity_explicit`, lines 168–168:

```lean
def positivity_explicit : Prop := PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit
```


### SzpiroConjecture

Original member: `statements_only/SzpiroConjecture.lean`; SHA-256 `5b263260bd27c4c5df723b5ad31f7bdfaf741e150e8454b59d168a8b76e0c77d`. Root statement at lines 188–191.

```lean
def Statement : Prop :=
  OverField ∧
  ConstantComputable ∧
  OverRationals
```

#### SzpiroConjecture.01

```lean
OverField
```

Definition `SzpiroConjecture.OverField`, lines 175–176:

```lean
def OverField : Prop :=
  Corollaries.SzpiroFieldSharpWith (Corollaries.szpiroFieldSharpConst Arithmetic.ExplicitConstantsForm.sharpConstant)
```

#### SzpiroConjecture.02

```lean
ConstantComputable
```

Definition `SzpiroConjecture.ConstantComputable`, lines 178–179:

```lean
def ConstantComputable : Prop :=
  Computable₂ (Corollaries.szpiroFieldSharpConst Arithmetic.ExplicitConstantsForm.sharpConstant)
```

#### SzpiroConjecture.03

```lean
OverRationals
```

Definition `SzpiroConjecture.OverRationals`, lines 182–186:

```lean
def OverRationals : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (_hΔ : W.Δ ≠ 0) (_hW : IsGloballyMinimal W)
    (B : ℝ) (_hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (conductor (W.baseChange ℚ))),
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12
```


### SzpiroConjectureSharp

Original member: `statements_only/SzpiroConjectureSharp.lean`; SHA-256 `b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9`. Root statement at lines 249–251.

```lean
def Statement : Prop :=
  OverField ∧
  OverRationals
```

#### SzpiroConjectureSharp.01

```lean
OverField
```

Definition `SzpiroConjectureSharp.OverField`, lines 237–239:

```lean
def OverField : Prop :=
  ∀ C, (C = fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) →
    SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C
```

#### SzpiroConjectureSharp.02

```lean
OverRationals
```

Definition `SzpiroConjectureSharp.OverRationals`, lines 242–247:

```lean
def OverRationals : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (_hΔ : W.Δ ≠ 0) (_hW : IsGloballyMinimal W)
    (B : ℝ) (_hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (conductor (W.baseChange ℚ))),
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧ faltingsHeightInt W ≤ log B ∧
      ∀ k : ℕ, 1 ≤ k → (tamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ)
```


### TorsionConjecture

Original member: `statements_only/TorsionConjecture.lean`; SHA-256 `0fe297372b47e1874fa39ea69fc89ba00b86e05dd263e9aecac934272276f353`. Root statement at lines 85–86.

```lean
def Statement : Prop :=
  Torsion ∧ TorsionPoints.CMFieldProperties
```

#### TorsionConjecture.01

```lean
Torsion
```

Definition `TorsionConjecture.Torsion`, lines 82–83:

```lean
def Torsion : Prop := ∀ g d (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.dimension ≤ g →
  TorsionPoints.TorsionCM (TorsionPoints.bound g d) A
```

#### TorsionConjecture.02

```lean
TorsionPoints.CMFieldProperties
```

Definition `TorsionConjecture.TorsionPoints.CMFieldProperties`, lines 74–75:

```lean
def CMFieldProperties : Prop := (∀ ζ, IsOfFinOrder ζ → IsCM ζ) ∧ ∀ (F : Ground) [NumberField F],
  IsTotallyReal F ∨ IsCMField F → ∀ x ∈ F, IsCM x
```


### UniformBombieriLang

Original member: `statements_only/UniformBombieriLang.lean`; SHA-256 `67d4daeeba9253703487c9841615dcdecb04a47f4baf911fb9728593e371ede4`. Root statement at lines 99–100.

```lean
def Statement : Prop :=
  UniformPoints.PointBounds.Uniform ∧ UniformPoints.PointBounds.Lang ∧ UniformPoints.PointBounds.Count
```

#### UniformBombieriLang.01

```lean
UniformPoints.PointBounds.Uniform
```

Definition `UniformBombieriLang.UniformPoints.PointBounds.Uniform`, lines 90–90:

```lean
def Uniform : Prop := Uniformly fun B K X => (∃ e, Dominates e X) → ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points K X, eval x P = 0
```

#### UniformBombieriLang.02

```lean
UniformPoints.PointBounds.Lang
```

Definition `UniformBombieriLang.UniformPoints.PointBounds.Lang`, lines 92–92:

```lean
def Lang : Prop := Uniformly fun B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ∀ e, ¬ Dominates e Z
```

#### UniformBombieriLang.03

```lean
UniformPoints.PointBounds.Count
```

Definition `UniformBombieriLang.UniformPoints.PointBounds.Count`, lines 94–95:

```lean
def Count : Prop := Uniformly fun {k _ N} B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType k (adjoin k (range ξ))) → (points K X).encard ≤ B
```


### UniformMordellCount

Original member: `statements_only/UniformMordellCount.lean`; SHA-256 `9bc7b753e1190f9dcc3cfccf39de4b6b8d20393c76bd3db34edeb5b2646d1166`. Root statement at lines 70–71.

```lean
def Statement : Prop :=
  Arithmetic.SmoothCurve.UniformPoints Arithmetic.CurveBounds.degreeBound
```

#### UniformMordellCount.01

```lean
Arithmetic.SmoothCurve.UniformPoints Arithmetic.CurveBounds.degreeBound
```

Definition `UniformMordellCount.Arithmetic.SmoothCurve.UniformPoints`, lines 62–63:

```lean
def UniformPoints (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
  ENat.card C.Point ≤ G (C.genus + finrank ℚ F)
```


### UniformMordellCountSharp

Original member: `statements_only/UniformMordellCountSharp.lean`; SHA-256 `1db181196e4639ca695b149fec110603ae04a3df9f9116caba7b37e355166a19`. Root statement at lines 113–114.

```lean
def Statement : Prop :=
  Count ∧ Model
```

#### UniformMordellCountSharp.01

```lean
Count
```

Definition `UniformMordellCountSharp.Count`, lines 107–108:

```lean
def Count : Prop :=
  Arithmetic.SmoothCurve.UniformPoints fun b => ack 11 (b + 5)
```

#### UniformMordellCountSharp.02

```lean
Model
```

Definition `UniformMordellCountSharp.Model`, lines 110–111:

```lean
def Model : Prop :=
  Arithmetic.SmoothCurve.UniformModel Arithmetic.CurveBounds.strongBound
```


### VojtaConjecture

Original member: `statements_only/VojtaConjecture.lean`; SHA-256 `85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd`. Root statement at lines 384–386.

```lean
def Statement : Prop :=
  Arithmetic.TowerBounds.vojtaExplicit ∧
  Arithmetic.TowerBounds.vojtaBothDegrees
```

#### VojtaConjecture.01

```lean
Arithmetic.TowerBounds.vojtaExplicit
```

Definition `VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit`, lines 376–376:

```lean
def vojtaExplicit : Prop := VojtaExplicitWith fiveExponentials threeFold
```

#### VojtaConjecture.02

```lean
Arithmetic.TowerBounds.vojtaBothDegrees
```

Definition `VojtaConjecture.Arithmetic.TowerBounds.vojtaBothDegrees`, lines 378–378:

```lean
def vojtaBothDegrees : Prop := VojtaBothDegrees
```


### ZilberPinkConjecture

Original member: `statements_only/ZilberPinkConjecture.lean`; SHA-256 `5f195ecbe9696f46b7e5f3d3a29296116d61c6ecaa4e0591ff724a464e274749`. Root statement at lines 310–311.

```lean
def Statement : Prop :=
  PureShimura.ZilberPink ∧ MixedShimura.ZilberPink ∧ PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound
```

#### ZilberPinkConjecture.01

```lean
PureShimura.ZilberPink
```

Definition `ZilberPinkConjecture.PureShimura.ZilberPink`, lines 103–106:

```lean
def ZilberPink : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
    J₀ ∈ periodPoints L → Arithmetic L J₀ Γ →
      WellDefined L J₀ Γ ∧ (∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite) ∧ AtypFinite L J₀ Γ
```

#### ZilberPinkConjecture.02

```lean
MixedShimura.ZilberPink
```

Definition `ZilberPinkConjecture.MixedShimura.ZilberPink`, lines 241–243:

```lean
def ZilberPink : Prop :=
  ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ periodPoints D → Arithmetic D μ₀ Γ →
    OptimalSubvarieties.ZilberPinkHolds (hermitianDomain D μ₀) (forms D μ₀ Γ) (Special D μ₀ Γ) (OrbitEquivalent D Γ) (complexDimension D μ₀ - Module.finrank ℚ D.u)
```

#### ZilberPinkConjecture.03

```lean
PureShimuraBounds.EffectiveBound
```

Definition `ZilberPinkConjecture.PureShimuraBounds.EffectiveBound`, lines 268–269:

```lean
def EffectiveBound : Prop := ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ periodPoints L → Small L s → Index L J₀ Γ s → OptimalBound L J₀ Γ fun δ => ack 22 (δ + s + 1)
```

#### ZilberPinkConjecture.04

```lean
MixedShimuraBounds.EffectiveBound
```

Definition `ZilberPinkConjecture.MixedShimuraBounds.EffectiveBound`, lines 305–306:

```lean
def EffectiveBound : Prop := ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  μ₀ ∈ MixedShimura.periodPoints D → Small D s → Index D μ₀ Γ s → OptimalBound D μ₀ Γ fun δ => ack 26 (δ + s + 1)
```


### ZilberPinkHeights

Original member: `statements_only/ZilberPinkHeights.lean`; SHA-256 `0afd981ec05554a46e72ee968bbe6fb37c12c1820c3668d79bf3634ffbb1bf66`. Root statement at lines 392–393.

```lean
def Statement : Prop :=
  PureShimuraBounds.ModelHeights ∧ PureShimuraBounds.AnyModelBounds ∧ MixedShimuraBounds.Models.Heights
```

#### ZilberPinkHeights.01

```lean
PureShimuraBounds.ModelHeights
```

Definition `ZilberPinkHeights.PureShimuraBounds.ModelHeights`, lines 310–312:

```lean
def ModelHeights : Prop := ForAllData fun {n} L J₀ M s => ∀ Γ, Index L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ,
  ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ζ ∧ ModelBound L J₀ θ Γ ζ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) ∧
    OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)
```

#### ZilberPinkHeights.02

```lean
PureShimuraBounds.AnyModelBounds
```

Definition `ZilberPinkHeights.PureShimuraBounds.AnyModelBounds`, lines 320–323:

```lean
def AnyModelBounds : Prop := ForAllData fun {n} L J₀ M s => ∀ Γ, Index L J₀ Γ s → ∀ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ) ζ,
  ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) s ζ → ∃ ξ, ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ξ ∧
    ModelBound L J₀ θ Γ ξ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) ∧
      OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)
```

#### ZilberPinkHeights.03

```lean
MixedShimuraBounds.Models.Heights
```

Definition `ZilberPinkHeights.MixedShimuraBounds.Models.Heights`, lines 385–388:

```lean
def Heights : Prop := ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (N s : ℕ), μ₀ ∈ MixedShimura.periodPoints D → Small D s → 0 < N → N ≤ s →
  ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ), Index D μ₀ Λ (ackermannBound s) ∧
    (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧ Model D μ₀ Λ θ (ackermannBound s) ∧
      Eqns D μ₀ Λ θ (fun ω => ackermannBound (ω + s)) ∧ HeightsAtMost D μ₀ Λ θ fun b => ackermannBound (b + s)
```


## Verification boundary

This inventory is source-locked, not kernel-verified. The supplied files were examined individually; the numbered clauses are tracking identifiers, not new Lean theorem definitions. The sanitized copies preserve every original target and helper definition. No placeholder theorem is available from them. The next integration step must elaborate the exact targets and let Lean identify the actual missing obligations.
