# Join31

[Back to the index](../README.md)

Current source · `bf66a575bf2cfedc97ed54fa33c7347970c2df3c24a8d340660c33fec9755520`

6 source declarations · 6 axiom reports per check

## Producer checks

* [review-session/growing/join/Join31.lean](../../review-session/growing/join/Join31.lean) · latest for this path
  * [Log](../../review-session/growing/join/Check1.log) · 0 warnings
  * Receipt SHA256 `82547463f08bc6544858159e231c6e87b30908c848a15df180a2807414dda2df`
  * Object SHA256 `dc9fc13c56bde542918509635e36ba245eade41dd466dc52346bef50239139ff`

## Direct imports

* [Unique31](Unique31.md)
* [UnitDisk31](UnitDisk31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.UnitGrid31.H_meromorphic`

[line 9](../../review-session/growing/join/Join31.lean#L9) · printed

```lean
theorem H_meromorphic : MeromorphicOn H (ball 0 1)
```

### `SuperZeta.UnitGrid31.germ_from_hasSum`

[line 19](../../review-session/growing/join/Join31.lean#L19) · printed

```lean
theorem germ_from_hasSum {K : ℂ → ℂ}
    (h : ∀ᶠ q : ℂ in 𝓝 0, HasSum (fun k : ℕ => data k * q^k) (K q)) :
    K =ᶠ[𝓝 0] (fun q : ℂ => ∑' k : ℕ, data k * q^k)
```

### `SuperZeta.UnitGrid31.canonical_mean`

[line 25](../../review-session/growing/join/Join31.lean#L25) · printed

```lean
theorem canonical_mean {K : ℂ → ℂ} (hm : MeromorphicOn K (ball 0 1))
    (hs : ∀ᶠ q : ℂ in 𝓝 0, HasSum (fun k : ℕ => data k * q^k) (K q))
    {ρ : ℝ} (hp : 0 < ρ) (hu : ρ < 1) :
    Real.circleAverage K 0 ρ = Real.circleAverage H 0 ρ
```

### `SuperZeta.UnitGrid31.radius_sequence`

[line 36](../../review-session/growing/join/Join31.lean#L36) · printed

```lean
theorem radius_sequence :
    ∃ R : ℕ → ℝ, StrictMono R ∧ Tendsto R atTop (𝓝 1) ∧
      ∀ j, 0 < R j ∧ R j < 1 ∧ Annulus j (R j)
```

### `SuperZeta.UnitGrid31.meromorphic_recovery`

[line 59](../../review-session/growing/join/Join31.lean#L59) · printed

```lean
theorem meromorphic_recovery :
    ∃ F : ℂ → ℂ, MeromorphicOn F (ball 0 1) ∧
      (∀ᶠ q : ℂ in 𝓝 0, HasSum (fun k : ℕ => data k * q^k) (F q)) ∧
      ∀ j : ℕ, ∃ ρ σ : ℝ, 0 < ρ ∧ ρ < σ ∧ σ < 1 ∧
        ∀ K : ℂ → ℂ, MeromorphicOn K (ball 0 1) →
          (∀ᶠ q : ℂ in 𝓝 0, HasSum (fun k : ℕ => data k * q^k) (K q)) →
          (Real.circleAverage K 0 ρ - Real.circleAverage K 0 σ)^(-2:ℤ) = upper j
```

### `SuperZeta.UnitGrid31.meromorphic_sequence`

[line 71](../../review-session/growing/join/Join31.lean#L71) · printed

```lean
theorem meromorphic_sequence :
    ∃ R : ℕ → ℝ, StrictMono R ∧ Tendsto R atTop (𝓝 1) ∧
      (∀ j, 0 < R j ∧ R j < 1) ∧
      ∀ K : ℂ → ℂ, MeromorphicOn K (ball 0 1) →
        (∀ᶠ q : ℂ in 𝓝 0, HasSum (fun k : ℕ => data k * q^k) (K q)) →
        ∀ j : ℕ, (Real.circleAverage K 0 (R j) -
          Real.circleAverage K 0 (R (j+1)))^(-2:ℤ) = upper j
```
