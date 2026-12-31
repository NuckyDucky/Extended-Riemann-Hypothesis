# Geometry31

[Back to the index](../README.md)

Current source · `a07c6a61cb8ed070995640044da58283890a10e73406860f478a5a19ae5ddc27`

10 source declarations · 4 axiom reports per check

## Producer checks

* [exclusive/steps/Geometry31.lean](../../exclusive/steps/Geometry31.lean) · latest for this path
  * [Log](../../exclusive/steps/Geo2.log) · 0 warnings
  * Receipt SHA256 `3022972d5690caa6de2b0e15c28a364d3cca4f4a18319187a996f268276aea81`
  * Object SHA256 `fe7b9dd2b335f2917440d4888ed34199c27b2c2fb2a3629e7e6f54baf42eaeeb`

## Direct imports

* [Start31](Start31.md)
* `EllipseCycle`
* `Mathlib.Tactic.IntervalCases`
* `Mathlib.Tactic.Ring`
* `Mathlib.Tactic.LinearCombination`
* `Mathlib.Tactic.Positivity`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Exclusive.Geometry.X`

[line 15](../../exclusive/steps/Geometry31.lean#L15)

```lean
def X : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ 0 < reps A n ∧ reps B n = 0 then 1 else 0, by simp⟩
```

### `E31.Exclusive.Geometry.small_A`

[line 18](../../exclusive/steps/Geometry31.lean#L18)

```lean
private theorem small_A {n : ℕ} (hn : 1 < n) (hh : n < 23) (ha : 0 < reps A n) :
    n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 9 ∨ n = 12 ∨ n = 16 ∨ n = 18
```

### `E31.Exclusive.Geometry.B_pos`

[line 41](../../exclusive/steps/Geometry31.lean#L41)

```lean
private theorem B_pos {n : ℕ} (x y : ℤ) (h : B (x,y) = n) : 0 < reps B n
```

### `E31.Exclusive.Geometry.first_X`

[line 46](../../exclusive/steps/Geometry31.lean#L46) · printed

```lean
theorem first_X {n : ℕ} (hn : 1 < n) (hh : n < 23) : X n = 0
```

### `E31.Exclusive.Geometry.A_two`

[line 61](../../exclusive/steps/Geometry31.lean#L61) · printed

```lean
theorem A_two : reps A (2:ℕ) = 0
```

### `E31.Exclusive.Geometry.X_low`

[line 68](../../exclusive/steps/Geometry31.lean#L68) · printed

```lean
theorem X_low {n : ℕ} (hn : n = 1 ∨ n = 23) : X n = 1
```

### `E31.Exclusive.Geometry.X_one`

[line 99](../../exclusive/steps/Geometry31.lean#L99)

```lean
theorem X_one : X 1 = 1
```

### `E31.Exclusive.Geometry.X_23`

[line 100](../../exclusive/steps/Geometry31.lean#L100)

```lean
theorem X_23 : X 23 = 1
```

### `E31.Exclusive.Geometry.U`

[line 101](../../exclusive/steps/Geometry31.lean#L101)

```lean
def U : ArithmeticFunction ℝ := X - 1
```

### `E31.Exclusive.Geometry.U_starts`

[line 103](../../exclusive/steps/Geometry31.lean#L103) · printed

```lean
theorem U_starts : Starts U 23
```
