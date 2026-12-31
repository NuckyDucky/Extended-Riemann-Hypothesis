# Unique31

[Back to the index](../README.md)

Current source · `2a9e2e862cbc388c1d7c4c050d50a08319d38c237a590da73f728c66cb6498df`

8 source declarations · 8 axiom reports per check

## Producer checks

* [review-session/growing/unique/Unique31.lean](../../review-session/growing/unique/Unique31.lean) · latest for this path
  * [Log](../../review-session/growing/unique/Check1.log) · 0 warnings
  * Receipt SHA256 `c99420d21de8f9ced82319d68c8c206c3d42848b0ff7ab7a6ff4493e050b8b63`
  * Object SHA256 `b379bbbb3e5a87edb746786daa1f3405529e72aaba870a3cc18d7667dfff457c`

## Direct imports

* [Observed31](Observed31.md)
* `Mathlib.Analysis.Meromorphic.Order`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.UnitGrid31.mean_unique_on`

[line 9](../../review-session/growing/unique/Unique31.lean#L9) · printed

```lean
theorem mean_unique_on {F K : ℂ → ℂ} {U : Set ℂ} (hf : MeromorphicOn F U)
    (hk : MeromorphicOn K U) (hu : IsPreconnected U) {a : ℂ} (ha : a ∈ U)
    (he : F =ᶠ[𝓝[≠] a] K) {c : ℂ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (hs : sphere c |ρ| ⊆ U) :
    Real.circleAverage F c ρ = Real.circleAverage K c ρ
```

### `SuperZeta.UnitGrid31.G_meromorphic_disk`

[line 25](../../review-session/growing/unique/Unique31.lean#L25) · printed

```lean
theorem G_meromorphic_disk (r : ℕ) {R : ℝ} (hR : 0 < R) (hu : R * ‖node 1 r‖ < 1) :
    MeromorphicOn (G r) (ball 0 R)
```

### `SuperZeta.UnitGrid31.G_germ`

[line 39](../../review-session/growing/unique/Unique31.lean#L39) · printed

```lean
theorem G_germ (r : ℕ) :
    G r =ᶠ[𝓝 0] (fun q : ℂ => ∑' k : ℕ, data k * q^k)
```

### `SuperZeta.UnitGrid31.node_ge_one`

[line 47](../../review-session/growing/unique/Unique31.lean#L47) · printed

```lean
theorem node_ge_one (r : ℕ) : 1 ≤ ‖node 1 r‖
```

### `SuperZeta.UnitGrid31.continuation_mean`

[line 53](../../review-session/growing/unique/Unique31.lean#L53) · printed

```lean
theorem continuation_mean {H : ℂ → ℂ} (hH : MeromorphicOn H (ball 0 1))
    (h0 : H =ᶠ[𝓝 0] (fun q : ℂ => ∑' k : ℕ, data k * q^k))
    {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    Real.circleAverage H 0 ρ = Real.circleAverage (G r) 0 ρ
```

### `SuperZeta.UnitGrid31.continuation_difference`

[line 69](../../review-session/growing/unique/Unique31.lean#L69) · printed

```lean
theorem continuation_difference {H : ℂ → ℂ} (hH : MeromorphicOn H (ball 0 1))
    (h0 : H =ᶠ[𝓝 0] (fun q : ℂ => ∑' k : ℕ, data k * q^k))
    {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    Real.circleAverage H 0 ρ - Real.circleAverage H 0 σ = amplitude r
```

### `SuperZeta.UnitGrid31.continuation_root`

[line 75](../../review-session/growing/unique/Unique31.lean#L75) · printed

```lean
theorem continuation_root {H : ℂ → ℂ} (hH : MeromorphicOn H (ball 0 1))
    (h0 : H =ᶠ[𝓝 0] (fun q : ℂ => ∑' k : ℕ, data k * q^k))
    {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    (Real.circleAverage H 0 ρ - Real.circleAverage H 0 σ)^(-2:ℤ) = upper r
```

### `SuperZeta.UnitGrid31.continuation_two_circles`

[line 81](../../review-session/growing/unique/Unique31.lean#L81) · printed

```lean
theorem continuation_two_circles (r : ℕ) :
    ∃ ρ σ : ℝ, 0 < ρ ∧ ρ < σ ∧ σ < 1 ∧ Annulus r ρ ∧ Annulus (r+1) σ ∧
      ∀ H : ℂ → ℂ, MeromorphicOn H (ball 0 1) →
      H =ᶠ[𝓝 0] (fun q : ℂ => ∑' k : ℕ, data k * q^k) →
      (Real.circleAverage H 0 ρ - Real.circleAverage H 0 σ)^(-2:ℤ) = upper r
```
