# Gain31

[Back to the index](../README.md)

Current source · `10267b7ece28e99f5ac40cafbb8b5b983c2e412d19d57e6617bf3ea2b58ad65e`

12 source declarations · 10 axiom reports per check

## Producer checks

* [review-session/gain/Gain31.lean](../../review-session/gain/Gain31.lean) · latest for this path
  * [Log](../../review-session/gain/Check2.log) · 0 warnings
  * Receipt SHA256 `fc6ed21efc76c753046b855d937d79ce57ac538bccf4fadd1f6c727eadfa03a7`
  * Object SHA256 `e5284eed5ef895398e617f28a7c38b301f64bf2415bb7b0876f968211e220a99`

## Direct imports

* `UnitGrid31`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.UnitGrid31.drift`

[line 6](../../review-session/gain/Gain31.lean#L6)

```lean
def drift (f : ℕ → ℂ) (c d : ℂ) (k : ℕ) := c * d^k * f k
```

### `SuperZeta.UnitGrid31.block_drift`

[line 8](../../review-session/gain/Gain31.lean#L8) · printed

```lean
theorem block_drift (f : ℕ → ℂ) (c d : ℂ) (r N : ℕ) :
    block (drift f c d) r N = c^r * d^(r*N+r*(r-1)) * block f r N
```

### `SuperZeta.UnitGrid31.block_step_drift`

[line 31](../../review-session/gain/Gain31.lean#L31) · printed

```lean
theorem block_step_drift (f : ℕ → ℂ) {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (r N : ℕ) :
    block (drift f c d) r (N+1) / block (drift f c d) r N =
      d^r * (block f r (N+1) / block f r N)
```

### `SuperZeta.UnitGrid31.ratio_drift`

[line 41](../../review-session/gain/Gain31.lean#L41) · printed

```lean
theorem ratio_drift (f : ℕ → ℂ) {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (n N : ℕ) :
    ratio (drift f c d) n N = d * ratio f n N
```

### `SuperZeta.UnitGrid31.ratio_gain`

[line 46](../../review-session/gain/Gain31.lean#L46) · printed

```lean
theorem ratio_gain (f : ℕ → ℂ) {c : ℂ} (hc : c ≠ 0) (n N : ℕ) :
    ratio (fun k => c*f k) n N = ratio f n N
```

### `SuperZeta.UnitGrid31.block_one`

[line 53](../../review-session/gain/Gain31.lean#L53) · printed

```lean
theorem block_one (f : ℕ → ℂ) (N : ℕ) : block f 1 N = f N
```

### `SuperZeta.UnitGrid31.block_two`

[line 57](../../review-session/gain/Gain31.lean#L57) · printed

```lean
theorem block_two (f : ℕ → ℂ) (N : ℕ) :
    block f 2 N = f N * f (N+2) - (f (N+1))^2
```

### `SuperZeta.UnitGrid31.curvatureFactor`

[line 62](../../review-session/gain/Gain31.lean#L62)

```lean
def curvatureFactor (f u : ℕ → ℂ) (N : ℕ) : ℂ :=
  1 + (1 - f N * f (N+2) / block f 2 N) *
    (u (N+1)^2 / (u N * u (N+2)) - 1)
```

### `SuperZeta.UnitGrid31.block_scale_two`

[line 66](../../review-session/gain/Gain31.lean#L66) · printed

```lean
theorem block_scale_two (f u : ℕ → ℂ) (N : ℕ)
    (h : block f 2 N ≠ 0) (h0 : u N ≠ 0) (h2 : u (N+2) ≠ 0) :
    block (fun k => u k*f k) 2 N =
      u N * u (N+2) * curvatureFactor f u N * block f 2 N
```

### `SuperZeta.UnitGrid31.ratio_four`

[line 76](../../review-session/gain/Gain31.lean#L76) · printed

```lean
theorem ratio_four (f u : ℕ → ℂ) (N : ℕ)
    (h : block f 2 N ≠ 0) (h' : block f 2 (N+1) ≠ 0)
    (h0 : u N ≠ 0) (h1 : u (N+1) ≠ 0) (h2 : u (N+2) ≠ 0) (h3 : u (N+3) ≠ 0) :
    ratio (fun k => u k*f k) 1 N =
      u (N+3) / u (N+2) * (curvatureFactor f u (N+1) / curvatureFactor f u N) *
        ratio f 1 N
```

### `SuperZeta.UnitGrid31.ratio_four_relative`

[line 91](../../review-session/gain/Gain31.lean#L91) · printed

```lean
theorem ratio_four_relative (f u : ℕ → ℂ) (N : ℕ)
    (h : block f 2 N ≠ 0) (h' : block f 2 (N+1) ≠ 0) (hz : ratio f 1 N ≠ 0)
    (h0 : u N ≠ 0) (h1 : u (N+1) ≠ 0) (h2 : u (N+2) ≠ 0) (h3 : u (N+3) ≠ 0) :
    ratio (fun k => u k*f k) 1 N / ratio f 1 N =
      u (N+3) / u (N+2) * (curvatureFactor f u (N+1) / curvatureFactor f u N)
```

### `SuperZeta.UnitGrid31.curvature_exp`

[line 98](../../review-session/gain/Gain31.lean#L98) · printed

```lean
theorem curvature_exp (f b : ℕ → ℂ) (N : ℕ) :
    curvatureFactor f (fun k => Complex.exp (b k)) N =
    1 + (1 - f N * f (N+2) / block f 2 N) *
      (Complex.exp (-(b (N+2) - 2*b (N+1) + b N)) - 1)
```
