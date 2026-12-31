# Diagonal31

[Back to the index](../README.md)

Current source · `1df2efecd257506d058fe16966ac1b98580916b4093e943226b887beb2678654`

42 source declarations · 18 axiom reports per check

## Producer checks

* [rows/diagonal/Diagonal31.lean](../../rows/diagonal/Diagonal31.lean) · latest for this path
  * [Log](../../rows/diagonal/Check3.log) · 0 warnings
  * Receipt SHA256 `e0295fe2a1f02d4ff360b340bc7eb0a4833497b04f8091d5da0dc48169f44f35`
  * Object SHA256 `678b6f6b09734a7d13f2c7e46771ddb5a1c3311c72fcec503d884763c7c857f0`

## Direct imports

* [Rows31](Rows31.md)
* `Mathlib.Algebra.Ring.Periodic`
* `Mathlib.Tactic.Positivity`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.seg`

[line 12](../../rows/diagonal/Diagonal31.lean#L12)

```lean
private def seg (μ : ℤ → ℂ) (a : ℤ) (n : ℕ) := ∑ j ∈ range n, μ (a + j)
```

### `E31.seg_add`

[line 14](../../rows/diagonal/Diagonal31.lean#L14)

```lean
private theorem seg_add (μ : ℤ → ℂ) (a : ℤ) (n m : ℕ) :
    seg μ a (n+m) = seg μ a n + seg μ (a+n) m
```

### `E31.period_sum_shift`

[line 20](../../rows/diagonal/Diagonal31.lean#L20)

```lean
theorem period_sum_shift {μ : ℤ → ℂ} {p : ℕ}
    (hp : Function.Periodic μ (p : ℤ))
    (hz : ∑ j ∈ range p, μ j = 0) (a : ℤ) :
    ∑ j ∈ range p, μ (a+j) = 0
```

### `E31.consecutive_bound`

[line 40](../../rows/diagonal/Diagonal31.lean#L40)

```lean
theorem consecutive_bound {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) (a : ℤ) (n : ℕ) :
    ‖∑ j ∈ range n, μ (a+j)‖ ≤ (c : ℝ)
```

### `E31.jNorm`

[line 64](../../rows/diagonal/Diagonal31.lean#L64)

```lean
def jNorm (j s : ℤ) : ℤ := j^2 + (3*s^2-j*s)/2
```

### `E31.jRow`

[line 65](../../rows/diagonal/Diagonal31.lean#L65)

```lean
def jRow (h : ℤ → ℂ) (j s : ℤ) : ℂ := if s % 2 = 0 then h (jNorm j s) else -h (jNorm j s)
```

### `E31.reflection_exists`

[line 69](../../rows/diagonal/Diagonal31.lean#L69) · printed

```lean
theorem reflection_exists (c : ℕ) (hc : 0 < c) :
    ∃ D : ℤ, D % 2 = 1 ∧ ∃ q : ℤ, D*(3*D-1) = 2*(c:ℤ)*q
```

### `E31.j_shift`

[line 90](../../rows/diagonal/Diagonal31.lean#L90)

```lean
private theorem j_shift {c : ℕ} {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ))
    (j s t q : ℤ) (he : (t-s)*(3*(t+s)-j) = 2*(c:ℤ)*q) :
    h (jNorm j t) = h (jNorm j s)
```

### `E31.j_period`

[line 98](../../rows/diagonal/Diagonal31.lean#L98) · printed

```lean
theorem j_period {c : ℕ} {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ)) (j : ℤ) :
    Function.Periodic (jRow h j) (2*(c:ℤ))
```

### `E31.reflectJ`

[line 105](../../rows/diagonal/Diagonal31.lean#L105)

```lean
private def reflectJ (D j s : ℤ) := s + D*(j-6*s)
```

### `E31.j_zero`

[line 107](../../rows/diagonal/Diagonal31.lean#L107) · printed

```lean
theorem j_zero {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ) (hp : Function.Periodic h (c : ℤ))
    (j : ℤ) (hj : j % 2 = 1) : ∑ s ∈ range (2*c), jRow h j s = 0
```

### `E31.j_bound`

[line 151](../../rows/diagonal/Diagonal31.lean#L151) · printed

```lean
theorem j_bound {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ) (hp : Function.Periodic h (c : ℤ))
    (hb : ∀ n, ‖h n‖ ≤ 1) (j : ℤ) (hj : j % 2 = 1) (a b : ℤ) :
    ‖∑ s ∈ Icc a b, jRow h j s‖ ≤ (c:ℝ)
```

### `E31.jt`

[line 174](../../rows/diagonal/Diagonal31.lean#L174)

```lean
def jt (t : ℤ) : ℤ := 2*t + 1
```

### `E31.diag_change`

[line 176](../../rows/diagonal/Diagonal31.lean#L176)

```lean
theorem diag_change (t s : ℤ) :
    normRow s (t - s/2) = jNorm (jt t) s ∧
    24 * jNorm (jt t) s = (6*s-jt t)^2 + 23*(jt t)^2
```

### `E31.jRad`

[line 195](../../rows/diagonal/Diagonal31.lean#L195)

```lean
def jRad (X : ℝ) := Real.sqrt (24*X/23)
```

### `E31.jCount`

[line 196](../../rows/diagonal/Diagonal31.lean#L196)

```lean
def jCount (X : ℝ) := ⌊(jRad X + 1)/2⌋₊
```

### `E31.jRange`

[line 197](../../rows/diagonal/Diagonal31.lean#L197)

```lean
def jRange (X : ℝ) := Ico (-(jCount X : ℤ)) (jCount X : ℤ)
```

### `E31.jLo`

[line 198](../../rows/diagonal/Diagonal31.lean#L198)

```lean
def jLo (X : ℝ) (j : ℤ) : ℤ := ⌈((j : ℝ) - Real.sqrt (24*X - 23*(j:ℝ)^2))/6⌉
```

### `E31.jHi`

[line 199](../../rows/diagonal/Diagonal31.lean#L199)

```lean
def jHi (X : ℝ) (j : ℤ) : ℤ := ⌊((j : ℝ) + Real.sqrt (24*X - 23*(j:ℝ)^2))/6⌋
```

### `E31.jSlice`

[line 200](../../rows/diagonal/Diagonal31.lean#L200)

```lean
def jSlice (X : ℝ) (j : ℤ) := Icc (jLo X j) (jHi X j)
```

### `E31.jRange_iff`

[line 202](../../rows/diagonal/Diagonal31.lean#L202)

```lean
theorem jRange_iff {X : ℝ} (hX : 0 ≤ X) (t : ℤ) :
    t ∈ jRange X ↔ 23*(jt t : ℝ)^2 ≤ 24*X
```

### `E31.jCover`

[line 228](../../rows/diagonal/Diagonal31.lean#L228)

```lean
theorem jCover {X : ℝ} (hX : 0 ≤ X) (t s : ℤ) :
    normRow s (t-s/2) ≤ (⌊X⌋₊ : ℕ) ↔ t ∈ jRange X ∧ s ∈ jSlice X (jt t)
```

### `E31.diagonal_exact`

[line 249](../../rows/diagonal/Diagonal31.lean#L249) · printed

```lean
theorem diagonal_exact (h : ℤ → ℂ) {X : ℝ} (hX : 0 ≤ X) :
    (∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, ((reps A n : ℂ) - (reps B n : ℂ)) * h n) =
      ∑ t ∈ jRange X, ∑ s ∈ jSlice X (jt t), jRow h (jt t) s
```

### `E31.jCount_small`

[line 298](../../rows/diagonal/Diagonal31.lean#L298)

```lean
theorem jCount_small {X : ℝ} (hX : 0 ≤ X) (hm : 2 ≤ jCount X) :
    2 * (jCount X : ℝ)^2 ≤ X
```

### `E31.jCount_sharp`

[line 309](../../rows/diagonal/Diagonal31.lean#L309) · printed

```lean
theorem jCount_sharp {X : ℝ} (hX : 1 ≤ X) : (jCount X : ℝ) ≤ Real.sqrt X
```

### `E31.jCount_improved`

[line 316](../../rows/diagonal/Diagonal31.lean#L316) · printed

```lean
theorem jCount_improved {X : ℝ} (hX : 2 ≤ X) : (jCount X : ℝ) ≤ Real.sqrt (X/2)
```

### `E31.theta`

[line 323](../../rows/diagonal/Diagonal31.lean#L323)

```lean
def theta (h : ℤ → ℂ) (X : ℝ) : ℂ :=
  ∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, (((reps A n : ℂ) - (reps B n : ℂ))/2) * h n
```

### `E31.twice_theta`

[line 326](../../rows/diagonal/Diagonal31.lean#L326)

```lean
theorem twice_theta (h : ℤ → ℂ) {X : ℝ} (hX : 0 ≤ X) :
    2 * theta h X = ∑ t ∈ jRange X, ∑ s ∈ jSlice X (jt t), jRow h (jt t) s
```

### `E31.theta_count`

[line 331](../../rows/diagonal/Diagonal31.lean#L331) · printed

```lean
theorem theta_count {c : ℕ} (h : ℤ → ℂ)
    (hrow : ∀ j : ℤ, j % 2 = 1 → ∀ a b : ℤ, ‖∑ s ∈ Icc a b, jRow h j s‖ ≤ (c:ℝ))
    {X : ℝ} (hX : 0 ≤ X) : ‖theta h X‖ ≤ (c:ℝ) * (jCount X:ℝ)
```

### `E31.j_cancel_three`

[line 349](../../rows/diagonal/Diagonal31.lean#L349) · printed

```lean
theorem j_cancel_three (h : ℤ → ℂ) (X : ℝ) (t : ℤ) (ht : t%3 = 1) :
    (∑ s ∈ jSlice X (jt t), jRow h (jt t) s) = 0
```

### `E31.survivors`

[line 373](../../rows/diagonal/Diagonal31.lean#L373)

```lean
def survivors (X : ℝ) := (jRange X).filter fun t => ¬ t%3 = 1
```

### `E31.pairs`

[line 374](../../rows/diagonal/Diagonal31.lean#L374)

```lean
def pairs (X : ℝ) := (2*jCount X + 1)/3
```

### `E31.survivors_card`

[line 376](../../rows/diagonal/Diagonal31.lean#L376) · printed

```lean
theorem survivors_card (X : ℝ) : (survivors X).card = 2*pairs X
```

### `E31.theta_survivors`

[line 400](../../rows/diagonal/Diagonal31.lean#L400) · printed

```lean
theorem theta_survivors {c : ℕ} (h : ℤ → ℂ)
    (hrow : ∀ j : ℤ, j % 2 = 1 → ∀ a b : ℤ, ‖∑ s ∈ Icc a b, jRow h j s‖ ≤ (c:ℝ))
    {X : ℝ} (hX : 0 ≤ X) : ‖theta h X‖ ≤ (c:ℝ) * (pairs X:ℝ)
```

### `E31.pairs_le`

[line 416](../../rows/diagonal/Diagonal31.lean#L416) · printed

```lean
theorem pairs_le (X : ℝ) : (pairs X : ℝ) ≤ (jRad X + 2)/3
```

### `E31.pairs_five`

[line 428](../../rows/diagonal/Diagonal31.lean#L428) · printed

```lean
theorem pairs_five {X : ℝ} (hX : 0 ≤ X) (hp : 2 ≤ pairs X) :
    5 * (pairs X : ℝ)^2 ≤ X
```

### `E31.pairs_uniform`

[line 447](../../rows/diagonal/Diagonal31.lean#L447)

```lean
theorem pairs_uniform {X K : ℝ} (hK : 0 < K) (hk : K ≤ 5) (hX : K ≤ X) :
    (pairs X : ℝ) ≤ Real.sqrt (X/K)
```

### `E31.theta_uniform`

[line 457](../../rows/diagonal/Diagonal31.lean#L457) · printed

```lean
theorem theta_uniform {c : ℕ} (h : ℤ → ℂ)
    (hrow : ∀ j : ℤ, j % 2 = 1 → ∀ a b : ℤ, ‖∑ s ∈ Icc a b, jRow h j s‖ ≤ (c:ℝ))
    {X K : ℝ} (hK : 0 < K) (hk : K ≤ 5) (hX : K ≤ X) :
    ‖theta h X‖ ≤ (c:ℝ) * Real.sqrt (X/K)
```

### `E31.periodic_pairs`

[line 468](../../rows/diagonal/Diagonal31.lean#L468) · printed

```lean
theorem periodic_pairs {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ)
    (hp : Function.Periodic h (c : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    {X : ℝ} (hX : 0 ≤ X) :
    ‖theta h X‖ ≤ (c:ℝ) * (pairs X:ℝ)
```

### `E31.periodic_asymptotic`

[line 474](../../rows/diagonal/Diagonal31.lean#L474) · printed

```lean
theorem periodic_asymptotic {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ)
    (hp : Function.Periodic h (c : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    {X : ℝ} (hX : 0 ≤ X) :
    ‖theta h X‖ ≤ (c:ℝ) * ((Real.sqrt (24*X/23)+2)/3)
```

### `E31.periodic_uniform`

[line 480](../../rows/diagonal/Diagonal31.lean#L480) · printed

```lean
theorem periodic_uniform {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ)
    (hp : Function.Periodic h (c : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    {X K : ℝ} (hK : 0 < K) (hk : K ≤ 5) (hX : K ≤ X) :
    ‖theta h X‖ ≤ (c:ℝ) * Real.sqrt (X/K)
```

### `E31.periodic_sharp`

[line 486](../../rows/diagonal/Diagonal31.lean#L486) · printed

```lean
theorem periodic_sharp {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ)
    (hp : Function.Periodic h (c : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    {X : ℝ} (hX : 1 ≤ X) :
    ‖∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, (((reps A n : ℂ) - (reps B n : ℂ))/2) * h n‖ ≤
      (c:ℝ) * Real.sqrt X
```
