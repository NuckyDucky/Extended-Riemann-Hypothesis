# CircleMean31

[Back to the index](../README.md)

Current source · `6ca9a7bd42c95495307b0b00d041d3ac0bf9178da4212a6bc051b20237c71a7a`

7 source declarations · 7 axiom reports per check

## Producer checks

* [review-session/growing/circle/CircleMean31.lean](../../review-session/growing/circle/CircleMean31.lean) · latest for this path
  * [Log](../../review-session/growing/circle/Check3.log) · 0 warnings
  * Receipt SHA256 `a2c16ab0989e69cc42b16f1d219d96012430270322633faf44c80f22e08ab7f5`
  * Object SHA256 `fac07af7370b4754db9c94bd5284c76cb71e43dbd2fda1b86d2650a51be81167`

## Direct imports

* `Mathlib.Analysis.Complex.MeanValue`
* `Mathlib.Analysis.Complex.LocallyUniformLimit`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.CircleMean.outside_continuous`

[line 8](../../review-session/growing/circle/CircleMean31.lean#L8) · printed

```lean
theorem outside_continuous {ρ : ℝ} (_hρ : 0 < ρ) {z : ℂ} (hz : 1 < ρ * ‖z‖) :
    ContinuousOn (fun q : ℂ => (1-q*z)⁻¹) (sphere 0 ρ)
```

### `E31.CircleMean.outside`

[line 19](../../review-session/growing/circle/CircleMean31.lean#L19) · printed

```lean
theorem outside {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : 1 < ρ * ‖z‖) :
    Real.circleAverage (fun q : ℂ => (1-q*z)⁻¹) 0 ρ = 0
```

### `E31.CircleMean.term_bound`

[line 48](../../review-session/growing/circle/CircleMean31.lean#L48) · printed

```lean
theorem term_bound {ρ : ℝ} (a : ℕ → ℂ) (k : ℕ) (q : ℂ) (hq : q ∈ closedBall (0:ℂ) ρ) :
    ‖a k * q^k‖ ≤ ‖a k‖ * ρ^k
```

### `E31.CircleMean.series_closed`

[line 54](../../review-session/growing/circle/CircleMean31.lean#L54) · printed

```lean
theorem series_closed {ρ : ℝ} {a : ℕ → ℂ} (ha : Summable (fun k => ‖a k‖ * ρ^k)) :
    ContinuousOn (fun q : ℂ => ∑' k, a k * q^k) (closedBall 0 ρ)
```

### `E31.CircleMean.series_continuous`

[line 58](../../review-session/growing/circle/CircleMean31.lean#L58) · printed

```lean
theorem series_continuous {ρ : ℝ} (_hρ : 0 < ρ) {a : ℕ → ℂ}
    (ha : Summable (fun k => ‖a k‖ * ρ^k)) :
    ContinuousOn (fun q : ℂ => ∑' k, a k * q^k) (sphere 0 ρ)
```

### `E31.CircleMean.series_diff`

[line 63](../../review-session/growing/circle/CircleMean31.lean#L63) · printed

```lean
theorem series_diff {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℂ}
    (ha : Summable (fun k => ‖a k‖ * ρ^k)) :
    DiffContOnCl ℂ (fun q : ℂ => ∑' k, a k * q^k) (ball 0 |ρ|)
```

### `E31.CircleMean.series`

[line 73](../../review-session/growing/circle/CircleMean31.lean#L73) · printed

```lean
theorem series {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℂ}
    (ha : Summable (fun k => ‖a k‖ * ρ^k)) :
    Real.circleAverage (fun q : ℂ => ∑' k, a k * q^k) 0 ρ = a 0
```
