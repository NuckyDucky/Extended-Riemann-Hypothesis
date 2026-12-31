# Layers31

[Back to the index](../README.md)

Current source · `425a49ac53c095cbfe07e5ecf23576eef8fe19dc337d0ac91767d55b1657394c`

11 source declarations · 8 axiom reports per check

## Producer checks

* [layers/Layers31.lean](../../layers/Layers31.lean) · latest for this path
  * [Log](../../layers/Check2.log) · 0 warnings
  * Receipt SHA256 `03c4ac4d1928f2e695b5c5fc8258d0558bc3b18bf79f587cd14edf865383e65c`
  * Object SHA256 `970fc1a655a640a1d3d8938e752de43d2161469bfe1c58ae548b9de74fb4f387`

## Direct imports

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

[line 13](../../layers/Layers31.lean#L13)

```lean
def len (X : ℝ) (s : ℤ) : ℝ := Real.sqrt (X - 23*(s:ℝ)^2/16)
```

### `E31.seg`

[line 15](../../layers/Layers31.lean#L15)

```lean
private def seg (μ : ℤ → ℂ) (a : ℤ) (n : ℕ) := ∑ j ∈ range n, μ (a + j)
```

### `E31.seg_add`

[line 17](../../layers/Layers31.lean#L17)

```lean
private theorem seg_add (μ : ℤ → ℂ) (a : ℤ) (n m : ℕ) :
    seg μ a (n+m) = seg μ a n + seg μ (a+n) m
```

### `E31.period_sum_shift`

[line 23](../../layers/Layers31.lean#L23) · printed

```lean
theorem period_sum_shift {μ : ℤ → ℂ} {p : ℕ}
    (hp : Function.Periodic μ (p : ℤ))
    (hz : ∑ j ∈ range p, μ j = 0) (a : ℤ) :
    ∑ j ∈ range p, μ (a+j) = 0
```

### `E31.consecutive_bound`

[line 43](../../layers/Layers31.lean#L43) · printed

```lean
theorem consecutive_bound {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) (a : ℤ) (n : ℕ) :
    ‖∑ j ∈ range n, μ (a+j)‖ ≤ (c : ℝ)
```

### `E31.centered_bound`

[line 67](../../layers/Layers31.lean#L67) · printed

```lean
theorem centered_bound {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) (N : ℕ) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, μ s‖ ≤ (c : ℝ)
```

### `E31.radial_bound`

[line 84](../../layers/Layers31.lean#L84) · printed

```lean
theorem radial_bound {μ : ℤ → ℂ} {C : ℝ}
    (hb : ∀ n : ℕ, ‖∑ s ∈ Icc (-(n:ℤ)) n, μ s‖ ≤ C)
    {f : ℕ → ℝ} (hf : Antitone f)
    (N : ℕ) (b : ℝ) (h : b ≤ f N) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, ((f s.natAbs - b : ℝ) : ℂ) * μ s‖ ≤
      (f 0 - b) * C
```

### `E31.weighted_layers`

[line 120](../../layers/Layers31.lean#L120) · printed

```lean
theorem weighted_layers {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) (X : ℝ) (N : ℕ) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, (len X s : ℂ) * μ s‖ ≤ (c : ℝ) * Real.sqrt X
```

### `E31.sharp_row_cutoff`

[line 145](../../layers/Layers31.lean#L145) · printed

```lean
theorem sharp_row_cutoff {X : ℝ} (hX : (65/9:ℝ)^2 ≤ X) {N : ℕ}
    (hn : 23*(N:ℝ)^2 ≤ 16*X) (c : ℕ) :
    ((c : ℝ) * Real.sqrt X + (2*(N:ℝ)+1) * (5*c/9)) / 2 ≤
      (c : ℝ) * Real.sqrt X
```

### `E31.large_cutoff`

[line 161](../../layers/Layers31.lean#L161) · printed

```lean
theorem large_cutoff {X : ℝ} (hX : 64 ≤ X) {N : ℕ}
    (hn : 23*(N:ℝ)^2 ≤ 16*X) (c : ℕ) :
    ((c : ℝ) * Real.sqrt X + (2*(N:ℝ)+1) * (5*c/9)) / 2 ≤
      (c : ℝ) * Real.sqrt X
```

### `E31.rounded_layers`

[line 168](../../layers/Layers31.lean#L168) · printed

```lean
theorem rounded_layers {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) {X : ℝ} (hX : (65/9:ℝ)^2 ≤ X)
    {N : ℕ} (hn : 23*(N:ℝ)^2 ≤ 16*X)
    (W : ℤ → ℂ)
    (hr : ∀ s ∈ Icc (-(N:ℤ)) N, ‖W s - (len X s : ℂ) * μ s‖ ≤ 5*(c:ℝ)/9) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, W s‖ / 2 ≤ (c:ℝ) * Real.sqrt X
```
