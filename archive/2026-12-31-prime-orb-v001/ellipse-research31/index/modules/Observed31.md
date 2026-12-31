# Observed31

[Back to the index](../README.md)

Current source · `e4de73f78735842940c14a04711c312f703de3279235bbe7d3407cef2c02ffa2`

5 source declarations · 4 axiom reports per check

## Producer checks

* [review-session/growing/mean/Observed31.lean](../../review-session/growing/mean/Observed31.lean) · latest for this path
  * [Log](../../review-session/growing/mean/Obs1.log) · 0 warnings
  * Receipt SHA256 `1ffd25ff1c21130120603cb6549f1e39f723e5baea0781ecb4df793f66b6914e`
  * Object SHA256 `b807d5a24861c86332fbeb6513a070f429eface97dc4b1eb5124c3447911f5fb`

## Direct imports

* [Cumulative31](Cumulative31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.UnitGrid31.observedG`

[line 7](../../review-session/growing/mean/Observed31.lean#L7)

```lean
def observedG (e : ℕ → ℂ) (r : ℕ) (q : ℂ) : ℂ :=
  G r q + ∑' k, e k * q^k
```

### `SuperZeta.UnitGrid31.G_integrable`

[line 10](../../review-session/growing/mean/Observed31.lean#L10) · printed

```lean
theorem G_integrable {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    CircleIntegrable (G r) 0 ρ
```

### `SuperZeta.UnitGrid31.observed_mean`

[line 27](../../review-session/growing/mean/Observed31.lean#L27) · printed

```lean
theorem observed_mean {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) (e : ℕ → ℂ)
    (he : Summable (fun k => ‖e k‖ * ρ^k)) :
    Real.circleAverage (observedG e r) 0 ρ = Real.circleAverage (G r) 0 ρ + e 0
```

### `SuperZeta.UnitGrid31.observed_difference`

[line 34](../../review-session/growing/mean/Observed31.lean#L34) · printed

```lean
theorem observed_difference {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ)
    (e : ℕ → ℂ) (he : Summable (fun k => ‖e k‖ * σ^k)) :
    Real.circleAverage (observedG e r) 0 ρ -
      Real.circleAverage (observedG e (r+1)) 0 σ = amplitude r
```

### `SuperZeta.UnitGrid31.observed_root`

[line 46](../../review-session/growing/mean/Observed31.lean#L46) · printed

```lean
theorem observed_root {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ)
    (e : ℕ → ℂ) (he : Summable (fun k => ‖e k‖ * σ^k)) :
    (Real.circleAverage (observedG e r) 0 ρ -
      Real.circleAverage (observedG e (r+1)) 0 σ)^(-2:ℤ) = upper r
```
