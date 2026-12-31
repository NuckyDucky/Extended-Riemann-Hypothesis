# Start31

[Back to the index](../README.md)

Current source · `3fd1689c0726a187b48c8ecda21189ebb6bc4005838b56bb86c2e153c2831b1d`

10 source declarations · 8 axiom reports per check

## Producer checks

* [exclusive/steps/Start31.lean](../../exclusive/steps/Start31.lean) · latest for this path
  * [Log](../../exclusive/steps/A4.log) · 0 warnings
  * Receipt SHA256 `667643e724d0d99802bf9756d5d55cb82f474c82a26ffba3c9c9ba6c8605ec95`
  * Object SHA256 `21605c4aea491f56e6f2607ae78a919fd730d26b0809cb9d96859d19d3e2a219`

## Direct imports

* `Mathlib.NumberTheory.ArithmeticFunction.Defs`
* `Mathlib.Basic.Real.Basic`
* `Mathlib.Tactic.Positivity`
* `Mathlib.Tactic.LinearCombination`
* `Mathlib.Tactic.Ring`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Exclusive.Starts`

[line 13](../../exclusive/steps/Start31.lean#L13)

```lean
structure Starts (f : ArithmeticFunction ℝ) (a : ℕ) : Prop where
  nonnegative : ∀ n, 0 ≤ f n
  lower : ∀ n, n < a → f n = 0
  endpoint : f a = 1
```

### `E31.Exclusive.Starts.mul`

[line 18](../../exclusive/steps/Start31.lean#L18) · printed

```lean
theorem Starts.mul {f g : ArithmeticFunction ℝ} {a b : ℕ}
    (hf : Starts f a) (hg : Starts g b) (ha : 0 < a) (hb : 0 < b) :
    Starts (f*g) (a*b)
```

### `E31.Exclusive.General.stage`

[line 59](../../exclusive/steps/Start31.lean#L59)

```lean
variable (U Y : ArithmeticFunction ℝ)
def stage : ℕ → ArithmeticFunction ℝ
  | 0 => Y
  | r+1 => Y - U * stage r
```

### `E31.Exclusive.General.stage_error`

[line 65](../../exclusive/steps/Start31.lean#L65) · printed

```lean
variable (U Y : ArithmeticFunction ℝ)
variable {U Y} {P : ArithmeticFunction ℝ} {a b : ℕ}
theorem stage_error (h : Y - P = U * P) (r : ℕ) :
    stage U Y r - P = (-1) ^ r * (U ^ (r+1) * P)
```

### `E31.Exclusive.General.remainder_starts`

[line 75](../../exclusive/steps/Start31.lean#L75) · printed

```lean
variable (U Y : ArithmeticFunction ℝ)
variable {U Y} {P : ArithmeticFunction ℝ} {a b : ℕ}
theorem remainder_starts (hu : Starts U a) (hp : Starts P b) (ha : 0 < a)
    (hb : 0 < b) (r : ℕ) : Starts (U^(r+1)*P) (b*a^(r+1))
```

### `E31.Exclusive.General.error_at`

[line 83](../../exclusive/steps/Start31.lean#L83) · printed

```lean
variable (U Y : ArithmeticFunction ℝ)
variable {U Y} {P : ArithmeticFunction ℝ} {a b : ℕ}
theorem error_at (h : Y-P=U*P) (r n : ℕ) :
    stage U Y r n - P n = (-1:ℝ)^r * (U^(r+1)*P) n
```

### `E31.Exclusive.General.stage_exact`

[line 94](../../exclusive/steps/Start31.lean#L94) · printed

```lean
variable (U Y : ArithmeticFunction ℝ)
variable {U Y} {P : ArithmeticFunction ℝ} {a b : ℕ}
theorem stage_exact (h : Y-P=U*P) (hu : Starts U a) (hp : Starts P b)
    (ha : 0 < a) (hb : 0 < b) {r n : ℕ} (hn : n < b*a^(r+1)) :
    stage U Y r n = P n
```

### `E31.Exclusive.General.stage_sharp`

[line 99](../../exclusive/steps/Start31.lean#L99) · printed

```lean
variable (U Y : ArithmeticFunction ℝ)
variable {U Y} {P : ArithmeticFunction ℝ} {a b : ℕ}
theorem stage_sharp (h : Y-P=U*P) (hu : Starts U a) (hp : Starts P b)
    (ha : 0 < a) (hb : 0 < b) (r : ℕ) :
    stage U Y r (b*a^(r+1)) - P (b*a^(r+1)) = (-1:ℝ)^r
```

### `E31.Exclusive.General.stage_upper`

[line 104](../../exclusive/steps/Start31.lean#L104) · printed

```lean
variable (U Y : ArithmeticFunction ℝ)
variable {U Y} {P : ArithmeticFunction ℝ} {a b : ℕ}
theorem stage_upper (h : Y-P=U*P) (hu : Starts U a) (hp : Starts P b)
    (ha : 0 < a) (hb : 0 < b) {r : ℕ} (hr : Even r) (n : ℕ) :
    P n ≤ stage U Y r n
```

### `E31.Exclusive.General.stage_lower`

[line 110](../../exclusive/steps/Start31.lean#L110) · printed

```lean
variable (U Y : ArithmeticFunction ℝ)
variable {U Y} {P : ArithmeticFunction ℝ} {a b : ℕ}
theorem stage_lower (h : Y-P=U*P) (hu : Starts U a) (hp : Starts P b)
    (ha : 0 < a) (hb : 0 < b) {r : ℕ} (hr : Odd r) (n : ℕ) :
    stage U Y r n ≤ P n
```
