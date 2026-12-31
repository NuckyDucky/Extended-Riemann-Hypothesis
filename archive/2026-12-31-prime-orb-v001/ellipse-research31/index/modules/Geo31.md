# Geo31

[Back to the index](../README.md)

Current source · `e42a6bf4b7e90f528282e0928ef23937d3d809f04eecadcfd9e1bf9c553e59ed`

13 source declarations · 4 axiom reports per check

## Producer checks

* [concave/Geo31.lean](../../concave/Geo31.lean) · latest for this path
  * [Log](../../concave/GeoCheck2.log) · 0 warnings
  * Receipt SHA256 `dca5a9c3e989c05ba0601da1b85e88e15d7032842ab39007f485776c15614621`
  * Object SHA256 `bfb98e807160491da052110953fe184514e71211529d4935b959ac0042b9136e`

## Direct imports

* `Mathlib.Tactic.LinearCombination`
* `Mathlib.Analysis.Complex.Norm`
* `Mathlib.Analysis.Real.Sqrt`
* `Mathlib.Algebra.Ring.Periodic`
* `Mathlib.Data.Int.Interval`
* `Mathlib.Tactic.Linarith`
* `Mathlib.Tactic.Ring`
* `Mathlib.Tactic.Positivity`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.len`

[line 14](../../concave/Geo31.lean#L14)

```lean
def len (X : ℝ) (s : ℤ) : ℝ := Real.sqrt (X - 23*(s:ℝ)^2/16)
```

### `E31.seg`

[line 16](../../concave/Geo31.lean#L16)

```lean
private def seg (μ : ℤ → ℂ) (a : ℤ) (n : ℕ) := ∑ j ∈ range n, μ (a + j)
```

### `E31.seg_add`

[line 18](../../concave/Geo31.lean#L18)

```lean
private theorem seg_add (μ : ℤ → ℂ) (a : ℤ) (n m : ℕ) :
    seg μ a (n+m) = seg μ a n + seg μ (a+n) m
```

### `E31.period_sum_shift`

[line 24](../../concave/Geo31.lean#L24)

```lean
theorem period_sum_shift {μ : ℤ → ℂ} {p : ℕ}
    (hp : Function.Periodic μ (p : ℤ))
    (hz : ∑ j ∈ range p, μ j = 0) (a : ℤ) :
    ∑ j ∈ range p, μ (a+j) = 0
```

### `E31.consecutive_bound`

[line 44](../../concave/Geo31.lean#L44)

```lean
theorem consecutive_bound {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) (a : ℤ) (n : ℕ) :
    ‖∑ j ∈ range n, μ (a+j)‖ ≤ (c : ℝ)
```

### `E31.jNorm`

[line 68](../../concave/Geo31.lean#L68)

```lean
def jNorm (j s : ℤ) : ℤ := j^2 + (3*s^2-j*s)/2
```

### `E31.jRow`

[line 69](../../concave/Geo31.lean#L69)

```lean
def jRow (h : ℤ → ℂ) (j s : ℤ) : ℂ := if s % 2 = 0 then h (jNorm j s) else -h (jNorm j s)
```

### `E31.reflection_exists`

[line 73](../../concave/Geo31.lean#L73) · printed

```lean
theorem reflection_exists (c : ℕ) (hc : 0 < c) :
    ∃ D : ℤ, D % 2 = 1 ∧ ∃ q : ℤ, D*(3*D-1) = 2*(c:ℤ)*q
```

### `E31.j_shift`

[line 94](../../concave/Geo31.lean#L94)

```lean
private theorem j_shift {c : ℕ} {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ))
    (j s t q : ℤ) (he : (t-s)*(3*(t+s)-j) = 2*(c:ℤ)*q) :
    h (jNorm j t) = h (jNorm j s)
```

### `E31.j_period`

[line 102](../../concave/Geo31.lean#L102) · printed

```lean
theorem j_period {c : ℕ} {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ)) (j : ℤ) :
    Function.Periodic (jRow h j) (2*(c:ℤ))
```

### `E31.reflectJ`

[line 109](../../concave/Geo31.lean#L109)

```lean
private def reflectJ (D j s : ℤ) := s + D*(j-6*s)
```

### `E31.j_zero`

[line 111](../../concave/Geo31.lean#L111) · printed

```lean
theorem j_zero {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ) (hp : Function.Periodic h (c : ℤ))
    (j : ℤ) (hj : j % 2 = 1) : ∑ s ∈ range (2*c), jRow h j s = 0
```

### `E31.j_bound`

[line 155](../../concave/Geo31.lean#L155) · printed

```lean
theorem j_bound {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ) (hp : Function.Periodic h (c : ℤ))
    (hb : ∀ n, ‖h n‖ ≤ 1) (j : ℤ) (hj : j % 2 = 1) (a b : ℤ) :
    ‖∑ s ∈ Icc a b, jRow h j s‖ ≤ (c:ℝ)
```
