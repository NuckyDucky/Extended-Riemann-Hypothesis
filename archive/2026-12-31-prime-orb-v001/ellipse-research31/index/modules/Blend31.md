# Blend31

[Back to the index](../README.md)

Current source · `0faca21b2e56d579687aaddb917f2a74da28a01dcc9f63c56f7dadac3b7b8639`

17 source declarations · 11 axiom reports per check

## Producer checks

* [review-session/growing/blend/Blend31.lean](../../review-session/growing/blend/Blend31.lean) · latest for this path
  * [Log](../../review-session/growing/blend/Check2.log) · 0 warnings
  * Receipt SHA256 `668e07b9023e8ea549f4f55410b4013bae3ca81fb28fdf8c36822ec17d4a3a4a`
  * Object SHA256 `282f53be28f4c9338a3dcf2bde8c899852947d6452d0fa408143b0473d53a004`

## Direct imports

* `Mathlib.Analysis.SpecialFunctions.Complex.Log`
* `Mathlib.Analysis.SpecialFunctions.ExpDeriv`
* `Mathlib.Analysis.Calculus.MeanValue`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Blend.h`

[line 10](../../review-session/growing/blend/Blend31.lean#L10)

```lean
def h (L : ℂ) := -I*L/2
```

### `E31.Blend.b`

[line 11](../../review-session/growing/blend/Blend31.lean#L11)

```lean
def b (M : ℕ) (L J : ℂ) := -2*(M:ℂ)*L-2*J
```

### `E31.Blend.P`

[line 12](../../review-session/growing/blend/Blend31.lean#L12)

```lean
def P (u L : ℂ) := u * exp (h L)
```

### `E31.Blend.A`

[line 13](../../review-session/growing/blend/Blend31.lean#L13)

```lean
def A (M : ℕ) (u L J : ℂ) := u * exp (b M L J)
```

### `E31.Blend.corrected`

[line 14](../../review-session/growing/blend/Blend31.lean#L14)

```lean
def corrected (M : ℕ) (p a : ℂ) := p * exp (-I/(4*(M:ℂ)-I)*log (a/p))
```

### `E31.Blend.t`

[line 15](../../review-session/growing/blend/Blend31.lean#L15)

```lean
def t (M : ℕ) (J : ℂ) := 2*‖J‖/Real.sqrt (16*(M:ℝ)^2+1)
```

### `E31.Blend.denom_norm`

[line 17](../../review-session/growing/blend/Blend31.lean#L17) · printed

```lean
theorem denom_norm (M : ℕ) :
    ‖4*(M:ℂ)-I‖ = Real.sqrt (16*(M:ℝ)^2+1)
```

### `E31.Blend.denom_ne`

[line 24](../../review-session/growing/blend/Blend31.lean#L24) · printed

```lean
theorem denom_ne (M : ℕ) : 4*(M:ℂ)-I ≠ 0
```

### `E31.Blend.ratio`

[line 28](../../review-session/growing/blend/Blend31.lean#L28) · printed

```lean
theorem ratio {u : ℂ} (hu : u ≠ 0) (M : ℕ) (L J : ℂ) :
    A M u L J / P u L = exp (b M L J - h L)
```

### `E31.Blend.cancel`

[line 32](../../review-session/growing/blend/Blend31.lean#L32) · printed

```lean
theorem cancel (M : ℕ) (L J : ℂ) :
    h L + -I/(4*(M:ℂ)-I)*(b M L J-h L) = 2*I*J/(4*(M:ℂ)-I)
```

### `E31.Blend.exact_blend`

[line 39](../../review-session/growing/blend/Blend31.lean#L39) · printed

```lean
theorem exact_blend {u : ℂ} (hu : u ≠ 0) (M : ℕ) (L J : ℂ)
    (lo : -π < (b M L J-h L).im) (hi : (b M L J-h L).im ≤ π) :
    corrected M (P u L) (A M u L J) = u * exp (2*I*J/(4*(M:ℂ)-I))
```

### `E31.Blend.exp_error`

[line 44](../../review-session/growing/blend/Blend31.lean#L44) · printed

```lean
theorem exp_error (w : ℂ) : ‖exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖
```

### `E31.Blend.residual_norm`

[line 57](../../review-session/growing/blend/Blend31.lean#L57) · printed

```lean
theorem residual_norm (M : ℕ) (J : ℂ) :
    ‖2*I*J/(4*(M:ℂ)-I)‖ = t M J
```

### `E31.Blend.relative_error`

[line 62](../../review-session/growing/blend/Blend31.lean#L62) · printed

```lean
theorem relative_error {u : ℂ} (hu : u ≠ 0) (M : ℕ) (L J : ℂ)
    (lo : -π < (b M L J-h L).im) (hi : (b M L J-h L).im ≤ π) :
    ‖corrected M (P u L) (A M u L J)/u - 1‖ ≤ t M J * Real.exp (t M J)
```

### `E31.Blend.exact_winding`

[line 68](../../review-session/growing/blend/Blend31.lean#L68) · printed

```lean
theorem exact_winding {u : ℂ} (hu : u ≠ 0) (M : ℕ) (L J : ℂ) :
    let k := toIocDiv Real.two_pi_pos (-π) (b M L J-h L).im
    corrected M (P u L) (A M u L J) =
      u * exp ((2*I*J-2*π*(k:ℂ))/(4*(M:ℂ)-I))
```

### `E31.Blend.no_wrap`

[line 80](../../review-session/growing/blend/Blend31.lean#L80) · printed

```lean
theorem no_wrap (M : ℕ) (L J : ℂ)
    (small : (2*(M:ℝ)+1/2)*‖L‖+2*‖J‖ < π) :
    -π < (b M L J-h L).im ∧ (b M L J-h L).im ≤ π
```

### `E31.Blend.relative_error_small`

[line 94](../../review-session/growing/blend/Blend31.lean#L94) · printed

```lean
theorem relative_error_small {u : ℂ} (hu : u ≠ 0) (M : ℕ) (L J : ℂ)
    (small : (2*(M:ℝ)+1/2)*‖L‖+2*‖J‖ < π) :
    ‖corrected M (P u L) (A M u L J)/u - 1‖ ≤ t M J * Real.exp (t M J)
```
