# Steps31

[Back to the index](../README.md)

Current source · `ea3b5ac0d8742b094936a81ac3086405d2e234b1cecd52031b94e9ebbf054b4b`

11 source declarations · 10 axiom reports per check

## Producer checks

* [exclusive/steps/Steps31.lean](../../exclusive/steps/Steps31.lean) · latest for this path
  * [Log](../../exclusive/steps/Check1.log) · 0 warnings
  * Receipt SHA256 `c742870077aa3ac5aa246c10f81581ef262d1944b5fc499b693f1a98bf2126c4`
  * Object SHA256 `9befbf7a571becffe56d64b308dfd00b7386f5669de8ce9aaf5bbae8db7b9e54`

## Direct imports

* [Geometry31](Geometry31.md)
* [Exclusive31](Exclusive31.md)
* `Mathlib.Tactic.IntervalCases`
* `Mathlib.Tactic.Ring`
* `Mathlib.Tactic.LinearCombination`
* `Mathlib.Tactic.Positivity`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Exclusive.P_two`

[line 15](../../exclusive/steps/Steps31.lean#L15) · printed

```lean
theorem P_two : P 2 = 1
```

### `E31.Exclusive.U`

[line 26](../../exclusive/steps/Steps31.lean#L26)

```lean
def U : ArithmeticFunction ℝ := X - 1
```

### `E31.Exclusive.U_starts`

[line 28](../../exclusive/steps/Steps31.lean#L28) · printed

```lean
theorem U_starts : Starts U 23
```

### `E31.Exclusive.P_starts`

[line 30](../../exclusive/steps/Steps31.lean#L30) · printed

```lean
theorem P_starts : Starts P 2
```

### `E31.Exclusive.stage`

[line 39](../../exclusive/steps/Steps31.lean#L39)

```lean
def stage := General.stage U Y
```

### `E31.Exclusive.equation`

[line 41](../../exclusive/steps/Steps31.lean#L41)

```lean
theorem equation : Y - P = U * P
```

### `E31.Exclusive.stage_error`

[line 44](../../exclusive/steps/Steps31.lean#L44) · printed

```lean
theorem stage_error (r : ℕ) : stage r - P = (-1)^r * (U^(r+1)*P)
```

### `E31.Exclusive.stage_exact`

[line 47](../../exclusive/steps/Steps31.lean#L47) · printed

```lean
theorem stage_exact {r n : ℕ} (hn : n < 2*23^(r+1)) : stage r n = P n
```

### `E31.Exclusive.stage_sharp`

[line 50](../../exclusive/steps/Steps31.lean#L50) · printed

```lean
theorem stage_sharp (r : ℕ) :
    stage r (2*23^(r+1)) - P (2*23^(r+1)) = (-1:ℝ)^r
```

### `E31.Exclusive.stage_upper`

[line 54](../../exclusive/steps/Steps31.lean#L54) · printed

```lean
theorem stage_upper {r : ℕ} (hr : Even r) (n : ℕ) : P n ≤ stage r n
```

### `E31.Exclusive.stage_lower`

[line 57](../../exclusive/steps/Steps31.lean#L57) · printed

```lean
theorem stage_lower {r : ℕ} (hr : Odd r) (n : ℕ) : stage r n ≤ P n
```

## Imported declarations printed here

* `E31.Exclusive.Geometry.X_23`
* `E31.Exclusive.Geometry.first_X`
