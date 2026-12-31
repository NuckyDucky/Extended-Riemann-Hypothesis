# Measurement31

[Back to the index](../README.md)

Current source · `de3163d3236250e62c38a92c77a5c022cfb3c603255a156b3d60bc0cb18e96d5`

12 source declarations · 7 axiom reports per check

## Producer checks

* [review-session/growing/measurement/Measurement31.lean](../../review-session/growing/measurement/Measurement31.lean) · latest for this path
  * [Log](../../review-session/growing/measurement/Check1.log) · 0 warnings
  * Receipt SHA256 `c16544bfdae44500fbb2af4ae0bec963a6f1a570c1f0b25fffe727982bca253d`
  * Object SHA256 `cfe4057fc257e534a9ab6aa6ff8adb028edfbf37fa63beaceae31cb5e157c9c1`

## Direct imports

* [Calibration31](Calibration31.md)
* [RadialContinuous31](RadialContinuous31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.UnitGrid31.measuredRoot`

[line 10](../../review-session/growing/measurement/Measurement31.lean#L10)

```lean
def measuredRoot (Y : ℂ → ℂ) (ρ σ : ℝ) : ℂ :=
  Radial31.decode ‖responseAt Y ρ σ‖
```

### `SuperZeta.UnitGrid31.measuredGain`

[line 13](../../review-session/growing/measurement/Measurement31.lean#L13)

```lean
def measuredGain (Y : ℂ → ℂ) (ρ σ : ℝ) : ℂ :=
  jump Y ρ σ / (measuredRoot Y ρ σ)^(-2*quarter 0)
```

### `SuperZeta.UnitGrid31.Sole`

[line 17](../../review-session/growing/measurement/Measurement31.lean#L17)

```lean
def Sole (A : ℂ → ℂ) (i k j : ℕ) : Prop :=
  i ≤ j ∧ j < k ∧ A (site j) ≠ 0 ∧
    ∀ l ∈ Finset.Ico i k, l ≠ j → A (site l) = 0
```

### `SuperZeta.UnitGrid31.band_sum`

[line 21](../../review-session/growing/measurement/Measurement31.lean#L21) · printed

```lean
theorem band_sum {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {i k : ℕ} {ρ σ : ℝ} (h : Annulus i ρ) (g : Annulus k σ) (hik : i ≤ k) :
    jump Y ρ σ = ∑ j ∈ Finset.Ico i k, amplitude j * A (site j)
```

### `SuperZeta.UnitGrid31.single_band`

[line 29](../../review-session/growing/measurement/Measurement31.lean#L29) · printed

```lean
theorem single_band {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {i k j : ℕ} {ρ σ : ℝ} (h : Annulus i ρ) (g : Annulus k σ) (hs : Sole A i k j) :
    jump Y ρ σ = amplitude j * A (site j)
```

### `SuperZeta.UnitGrid31.single_response`

[line 38](../../review-session/growing/measurement/Measurement31.lean#L38) · printed

```lean
theorem single_response {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {i k j : ℕ} {ρ σ : ℝ} (h : Annulus i ρ) (g : Annulus k σ) (hs : Sole A i k j) :
    jump Y ρ σ ≠ 0 ∧ responseAt Y ρ σ = site j
```

### `SuperZeta.UnitGrid31.unlabelled`

[line 60](../../review-session/growing/measurement/Measurement31.lean#L60) · printed

```lean
theorem unlabelled {Y A B : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (ball 0 1))
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {i k j : ℕ} {ρ σ : ℝ} (h : Annulus i ρ) (g : Annulus k σ) (hs : Sole A i k j) :
    measuredRoot Y ρ σ = upper j ∧ measuredGain Y ρ σ = A (site j)
```

### `SuperZeta.UnitGrid31.direct_sequence`

[line 71](../../review-session/growing/measurement/Measurement31.lean#L71) · printed

```lean
theorem direct_sequence :
    ∃ R : ℕ → ℝ, StrictMono R ∧ Tendsto R atTop (𝓝 1) ∧ (∀ j, 0 < R j ∧ R j < 1) ∧
    ∀ Y A B : ℂ → ℂ, AnalyticOnNhd ℂ A (ball 0 1) → AnalyticOnNhd ℂ B (ball 0 1) →
      through Y A B → ∀ i k j, Sole A i k j →
        measuredRoot Y (R i) (R k) = upper j ∧ measuredGain Y (R i) (R k) = A (site j)
```

### `SuperZeta.UnitGrid31.site_injective`

[line 81](../../review-session/growing/measurement/Measurement31.lean#L81) · printed

```lean
theorem site_injective : Function.Injective site
```

### `SuperZeta.UnitGrid31.fitLine`

[line 87](../../review-session/growing/measurement/Measurement31.lean#L87)

```lean
def fitLine (x y u v q : ℂ) := ((y-q)*u + (q-x)*v)/(y-x)
```

### `SuperZeta.UnitGrid31.estimatedFilter`

[line 89](../../review-session/growing/measurement/Measurement31.lean#L89)

```lean
def estimatedFilter (Y : ℂ → ℂ) (a b c d : ℝ) (q : ℂ) : ℂ :=
  fitLine (responseAt Y a b) (responseAt Y c d)
    (measuredGain Y a b) (measuredGain Y c d) q
```

### `SuperZeta.UnitGrid31.affine_recovery`

[line 93](../../review-session/growing/measurement/Measurement31.lean#L93) · printed

```lean
theorem affine_recovery {Y A B : ℂ → ℂ} {α β : ℂ} (hA : ∀ q, A q = α + β*q)
    (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {i k j l n m : ℕ} {a b c d : ℝ}
    (hi : Annulus i a) (hk : Annulus k b) (hs : Sole A i k j)
    (hl : Annulus l c) (hn : Annulus n d) (ht : Sole A l n m) (hne : j ≠ m) :
    estimatedFilter Y a b c d = A
```
