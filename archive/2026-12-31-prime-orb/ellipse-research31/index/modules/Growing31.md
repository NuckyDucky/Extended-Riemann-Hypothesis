# Growing31

[Back to the index](../README.md)

Current source · `0a0fd096f7a9ccbad7a2f058acec76c53fc5e516fac036ec7ac27d85ba9db4f8`

12 source declarations · 9 axiom reports per check

## Producer checks

* [review-session/growing/lean/Growing31.lean](../../review-session/growing/lean/Growing31.lean) · latest for this path
  * [Log](../../review-session/growing/lean/Check3.log) · 0 warnings
  * Receipt SHA256 `2b3a8c99e790702a601bc116bf468eefc1399b1ba04c4bcb8ce465d1c397d8c1`
  * Object SHA256 `d1d61c95547c10b07ca4b8691a1682d35f7d6def177080e823a0acf1526e6e34`

## Direct imports

* `UnitGrid31`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.UnitGrid31.act`

[line 8](../../review-session/growing/lean/Growing31.lean#L8)

```lean
def act (P : Polynomial ℂ) (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (P.natDegree+1), P.coeff i * f (k+i)
```

### `SuperZeta.UnitGrid31.term`

[line 11](../../review-session/growing/lean/Growing31.lean#L11)

```lean
def term (P : Polynomial ℂ) (ρ : ℝ) (k : ℕ) : ℝ :=
  (ρ^k * ‖act P data k‖)^2
```

### `SuperZeta.UnitGrid31.act_mode`

[line 14](../../review-session/growing/lean/Growing31.lean#L14) · printed

```lean
theorem act_mode (P : Polynomial ℂ) (j k : ℕ) :
    act P (fun l => mode j l) k = mode j k * P.eval (node 1 j)
```

### `SuperZeta.UnitGrid31.act_residual`

[line 23](../../review-session/growing/lean/Growing31.lean#L23) · printed

```lean
theorem act_residual (P : Polynomial ℂ) (r : ℕ)
    (hz : ∀ j < r, P.eval (node 1 j) = 0) (k : ℕ) :
    act P data k = act P (fun l => residual r l) k
```

### `SuperZeta.UnitGrid31.act_limit`

[line 35](../../review-session/growing/lean/Growing31.lean#L35) · printed

```lean
theorem act_limit (P : Polynomial ℂ) (r : ℕ)
    (hz : ∀ j < r, P.eval (node 1 j) = 0) :
    Tendsto (fun k : ℕ => act P data k / mode r k) atTop (𝓝 (P.eval (node 1 r)))
```

### `SuperZeta.UnitGrid31.scaleSq`

[line 47](../../review-session/growing/lean/Growing31.lean#L47)

```lean
def scaleSq (P : Polynomial ℂ) (r k : ℕ) : ℝ :=
  ‖act P data k / mode r k‖^2 * ‖mode r 0‖^2
```

### `SuperZeta.UnitGrid31.scale_limit`

[line 50](../../review-session/growing/lean/Growing31.lean#L50) · printed

```lean
theorem scale_limit (P : Polynomial ℂ) (r : ℕ)
    (hz : ∀ j < r, P.eval (node 1 j) = 0) :
    Tendsto (scaleSq P r) atTop (𝓝 (‖P.eval (node 1 r)‖^2 * ‖mode r 0‖^2))
```

### `SuperZeta.UnitGrid31.term_factor`

[line 55](../../review-session/growing/lean/Growing31.lean#L55) · printed

```lean
theorem term_factor (P : Polynomial ℂ) (ρ : ℝ) (r k : ℕ) :
    term P ρ k = scaleSq P r k * ((ρ * ‖node 1 r‖)^2)^k
```

### `SuperZeta.UnitGrid31.detected_zero`

[line 67](../../review-session/growing/lean/Growing31.lean#L67) · printed

```lean
theorem detected_zero (P : Polynomial ℂ) (ρ : ℝ) (r : ℕ)
    (hz : ∀ j < r, P.eval (node 1 j) = 0)
    (hw : 1 ≤ ρ * ‖node 1 r‖) (hs : Summable (term P ρ)) :
    P.eval (node 1 r) = 0
```

### `SuperZeta.UnitGrid31.weighted_energy_iff`

[line 81](../../review-session/growing/lean/Growing31.lean#L81) · printed

```lean
theorem weighted_energy_iff (P : Polynomial ℂ) (ρ : ℝ) (r : ℕ) (hp : 0 ≤ ρ)
    (hfast : ∀ j < r, 1 ≤ ρ * ‖node 1 j‖) (hslow : ρ * ‖node 1 r‖ < 1) :
    Summable (term P ρ) ↔ ∀ j < r, P.eval (node 1 j) = 0
```

### `SuperZeta.UnitGrid31.node_decreasing`

[line 99](../../review-session/growing/lean/Growing31.lean#L99) · printed

```lean
theorem node_decreasing : StrictAnti (fun j : ℕ => ‖node 1 j‖)
```

### `SuperZeta.UnitGrid31.weighted_interval`

[line 105](../../review-session/growing/lean/Growing31.lean#L105) · printed

```lean
theorem weighted_interval (P : Polynomial ℂ) (ρ : ℝ) (r : ℕ)
    (_hr : 0 < r)
    (hl : 1 / ‖node 1 (r-1)‖ ≤ ρ) (hu : ρ < 1 / ‖node 1 r‖) :
    Summable (fun k : ℕ => ‖(ρ:ℂ)^k * act P data k‖^2) ↔
      ∀ j < r, P.eval (node 1 j) = 0
```
