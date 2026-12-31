# Calibration31

[Back to the index](../README.md)

Current source · `d4f53d543ec0b6a353aa10c5c019c1de34bb9511f5eb8923ef30d59b9f4f34cd`

17 source declarations · 12 axiom reports per check

## Producer checks

* [review-session/growing/calibration/Calibration31.lean](../../review-session/growing/calibration/Calibration31.lean) · latest for this path
  * [Log](../../review-session/growing/calibration/Check2.log) · 0 warnings
  * Receipt SHA256 `b810d3ab9508d008b70521a4f0a7f1220e6706467e880a8e485bfa6060acc20a`
  * Object SHA256 `af9f3fb31b5885f7d976e828bad1589ca5adc784943ca4edfdd0f1eddffe1662`

## Direct imports

* [Join31](Join31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.UnitGrid31.site`

[line 9](../../review-session/growing/calibration/Calibration31.lean#L9)

```lean
def site (j : ℕ) : ℂ := (node 1 j)⁻¹
```

### `SuperZeta.UnitGrid31.jump`

[line 11](../../review-session/growing/calibration/Calibration31.lean#L11)

```lean
def jump (Y : ℂ → ℂ) (ρ σ : ℝ) : ℂ :=
  Real.circleAverage Y 0 ρ - Real.circleAverage Y 0 σ
```

### `SuperZeta.UnitGrid31.delayed`

[line 14](../../review-session/growing/calibration/Calibration31.lean#L14)

```lean
def delayed (Y : ℂ → ℂ) (q : ℂ) : ℂ := q * Y q
```

### `SuperZeta.UnitGrid31.responseAt`

[line 16](../../review-session/growing/calibration/Calibration31.lean#L16)

```lean
def responseAt (Y : ℂ → ℂ) (ρ σ : ℝ) : ℂ :=
  jump (delayed Y) ρ σ / jump Y ρ σ
```

### `SuperZeta.UnitGrid31.radius_lt_one`

[line 19](../../review-session/growing/calibration/Calibration31.lean#L19) · printed

```lean
theorem radius_lt_one {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) : ρ < 1
```

### `SuperZeta.UnitGrid31.analytic_restrict`

[line 22](../../review-session/growing/calibration/Calibration31.lean#L22) · printed

```lean
theorem analytic_restrict {A : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) : DiffContOnCl ℂ A (ball 0 |ρ|)
```

### `SuperZeta.UnitGrid31.on_sphere`

[line 28](../../review-session/growing/calibration/Calibration31.lean#L28) · printed

```lean
theorem on_sphere {A : ℂ → ℂ} {ρ : ℝ} (hp : 0 < ρ)
    (ha : DiffContOnCl ℂ A (ball 0 |ρ|)) : ContinuousOn A (sphere 0 ρ)
```

### `SuperZeta.UnitGrid31.weighted_pole`

[line 34](../../review-session/growing/calibration/Calibration31.lean#L34) · printed

```lean
theorem weighted_pole {A : ℂ → ℂ} {ρ : ℝ} (hp : 0 < ρ)
    (ha : DiffContOnCl ℂ A (ball 0 |ρ|)) {j : ℕ} (hj : 1 < ρ * ‖node 1 j‖) :
    Real.circleAverage (fun q => A q * polePiece j q) 0 ρ =
      amplitude j * (A 0 - A (site j))
```

### `SuperZeta.UnitGrid31.weighted_mean`

[line 77](../../review-session/growing/calibration/Calibration31.lean#L77) · printed

```lean
theorem weighted_mean {A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    Real.circleAverage (fun q => A q * H q + B q) 0 ρ =
      A 0 * data 0 + B 0 - ∑ j ∈ Finset.range r, amplitude j * A (site j)
```

### `SuperZeta.UnitGrid31.through`

[line 128](../../review-session/growing/calibration/Calibration31.lean#L128)

```lean
def through (Y A B : ℂ → ℂ) : Prop :=
  MeromorphicOn Y (ball 0 1) ∧
    ∀ᶠ q : ℂ in 𝓝 0, Y q = A q * (∑' k, data k * q^k) + B q
```

### `SuperZeta.UnitGrid31.through_exists`

[line 132](../../review-session/growing/calibration/Calibration31.lean#L132) · printed

```lean
theorem through_exists {A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) :
    through (fun q => A q * H q + B q) A B
```

### `SuperZeta.UnitGrid31.filtered_mean`

[line 139](../../review-session/growing/calibration/Calibration31.lean#L139) · printed

```lean
theorem filtered_mean {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    Real.circleAverage Y 0 ρ =
      A 0 * data 0 + B 0 - ∑ j ∈ Finset.range r, amplitude j * A (site j)
```

### `SuperZeta.UnitGrid31.filtered_jump`

[line 155](../../review-session/growing/calibration/Calibration31.lean#L155) · printed

```lean
theorem filtered_jump {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    jump Y ρ σ = amplitude r * A (site r)
```

### `SuperZeta.UnitGrid31.delayed_jump`

[line 162](../../review-session/growing/calibration/Calibration31.lean#L162) · printed

```lean
theorem delayed_jump {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    jump (delayed Y) ρ σ = site r * jump Y ρ σ
```

### `SuperZeta.UnitGrid31.erased_iff`

[line 175](../../review-session/growing/calibration/Calibration31.lean#L175) · printed

```lean
theorem erased_iff {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    jump Y ρ σ = 0 ↔ A (site r) = 0
```

### `SuperZeta.UnitGrid31.recover_site`

[line 182](../../review-session/growing/calibration/Calibration31.lean#L182) · printed

```lean
theorem recover_site {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ)
    (hne : jump Y ρ σ ≠ 0) : responseAt Y ρ σ = site r
```

### `SuperZeta.UnitGrid31.uncalibrated_sequence`

[line 188](../../review-session/growing/calibration/Calibration31.lean#L188) · printed

```lean
theorem uncalibrated_sequence :
    ∃ R : ℕ → ℝ, StrictMono R ∧ Tendsto R atTop (𝓝 1) ∧ (∀ j, 0 < R j ∧ R j < 1) ∧
    ∀ Y A B : ℂ → ℂ, AnalyticOnNhd ℂ A (ball 0 1) → AnalyticOnNhd ℂ B (ball 0 1) →
      through Y A B → ∀ j, jump Y (R j) (R (j+1)) ≠ 0 →
        decode j (responseAt Y (R j) (R (j+1)))⁻¹ = upper j
```
