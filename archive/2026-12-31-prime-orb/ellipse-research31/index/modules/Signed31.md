# Signed31

[Back to the index](../README.md)

Current source · `3b16b151c61941b2650e20522f354ea09a591e1063b1b65d71491f819fecd444`

12 source declarations · 6 axiom reports per check

## Producer checks

* [signed/Signed31.lean](../../signed/Signed31.lean) · latest for this path
  * [Log](../../signed/Check2.log) · 0 warnings
  * Receipt SHA256 `a1c461dd5d9ebfca61b4ae67dd3c6a0a529582528f9b60563c95bb9283ce9598`
  * Object SHA256 `0692375812336e9fdd18c298373571ab26f36b971ff359e381bdb35f9175cddb`

## Direct imports

* `Mathlib.Analysis.Real.Sqrt`
* `Mathlib.Algebra.BigOperators.Intervals`
* `Mathlib.Tactic.Linarith`
* `Mathlib.Tactic.FieldSimp`
* `Mathlib.Tactic.Ring`
* `Mathlib.Tactic.NormNum`
* `Mathlib.Tactic.IntervalCases`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Signed.S`

[line 13](../../signed/Signed31.lean#L13)

```lean
def S (a : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Icc 1 n, a j
```

### `E31.Signed.H`

[line 14](../../signed/Signed31.lean#L14)

```lean
def H (a : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Icc 1 n, a j / j
```

### `E31.Signed.energy`

[line 15](../../signed/Signed31.lean#L15)

```lean
def energy (a : ℕ → ℝ) (n : ℕ) := H a n - S a n / n + 2 / Real.sqrt n
```

### `E31.Signed.scalar`

[line 17](../../signed/Signed31.lean#L17) · printed

```lean
theorem scalar {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hs : s ≤ Real.sqrt x) :
    s / x - s / y ≤ 2 / Real.sqrt x - 2 / Real.sqrt y
```

### `E31.Signed.step`

[line 33](../../signed/Signed31.lean#L33)

```lean
theorem step {a : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (hs : S a n ≤ Real.sqrt n) :
    energy a (n+1) ≤ energy a n
```

### `E31.Signed.tail`

[line 44](../../signed/Signed31.lean#L44) · printed

```lean
theorem tail {a : ℕ → ℝ} {m N : ℕ} (hm : 0 < m) (h : m ≤ N)
    (hs : ∀ n, m ≤ n → S a n ≤ Real.sqrt n) :
    H a N ≤ H a m - S a m / m + 2 / Real.sqrt m - 1 / Real.sqrt N
```

### `E31.Signed.Initial`

[line 56](../../signed/Signed31.lean#L56)

```lean
def Initial (a : ℕ → ℝ) : Prop :=
  ∀ n ∈ Icc 1 23, a n = if n ∈ ({1,6,8,23} : Finset ℕ) then 1
    else if n ∈ ({2,3,13,16} : Finset ℕ) then -1 else 0
```

### `E31.Signed.eval23`

[line 60](../../signed/Signed31.lean#L60)

```lean
theorem eval23 {a : ℕ → ℝ} (hi : Initial a) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 23, a n * f n) =
      (f 1 + (f 6 + (f 8 + f 23))) - (f 2 + (f 3 + (f 13 + f 16)))
```

### `E31.Signed.values`

[line 87](../../signed/Signed31.lean#L87) · printed

```lean
theorem values {a : ℕ → ℝ} (hi : Initial a) :
    S a 23 = 0 ∧ H a 23 = 5201/14352
```

### `E31.Signed.small`

[line 96](../../signed/Signed31.lean#L96) · printed

```lean
theorem small {a : ℕ → ℝ} (hi : Initial a) {N : ℕ} (hn : N ≤ 23) :
    H a N ≤ 1
```

### `E31.Signed.signed_tail`

[line 109](../../signed/Signed31.lean#L109) · printed

```lean
theorem signed_tail {a : ℕ → ℝ} (hi : Initial a)
    (hs : ∀ n, 23 ≤ n → (∑ j ∈ Icc 1 n, a j) ≤ Real.sqrt n)
    {N : ℕ} (hn : 23 ≤ N) :
    (∑ j ∈ Icc 1 N, a j / j) ≤ 5201/14352 + 2 / Real.sqrt 23 - 1 / Real.sqrt N
```

### `E31.Signed.signed_bound`

[line 118](../../signed/Signed31.lean#L118) · printed

```lean
theorem signed_bound {a : ℕ → ℝ} (hi : Initial a)
    (hs : ∀ n, 23 ≤ n → (∑ j ∈ Icc 1 n, a j) ≤ Real.sqrt n)
    (N : ℕ) : (∑ j ∈ Icc 1 N, a j / j) ≤ 1
```
