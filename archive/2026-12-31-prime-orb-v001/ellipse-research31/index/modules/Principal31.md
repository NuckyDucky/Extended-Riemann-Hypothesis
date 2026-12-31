# Principal31

[Back to the index](../README.md)

Current source · `5ad240df9645e7d0989e7715d7c1883ca7f4b9ef558feb9fa764f938fad335df`

5 source declarations · 4 axiom reports per check

## Producer checks

* [principal/Principal31.lean](../../principal/Principal31.lean) · latest for this path
  * [Log](../../principal/Check2.log) · 0 warnings
  * Receipt SHA256 `26df86567e2650162a73628dba87ccbfd12823fedb58434c0c7aa6e06bb70844`
  * Object SHA256 `149fd191819b258472d8c2e77cddaaefd59b4c196ed19b115b46bfeb5c493e75`

## Direct imports

* `Mathlib.Basic.Real.Basic`
* `Mathlib.Algebra.Order.Ring.Abs`
* `Mathlib.Algebra.BigOperators.Group.Finset.Basic`
* `Mathlib.Algebra.BigOperators.Ring.Finset`
* `Mathlib.Tactic.Ring`
* `Mathlib.Tactic.Positivity`
* `Mathlib.Tactic.Linarith`
* `Mathlib.Tactic.NormNum`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Principal.modes`

[line 15](../../principal/Principal31.lean#L15)

```lean
def modes (x a : ℕ → ℝ) (m k : ℕ) := ∑ j ∈ range m, a j * (x j)^k
```

### `E31.Principal.lift_modes`

[line 17](../../principal/Principal31.lean#L17) · printed

```lean
theorem lift_modes {x : ℕ → ℝ} (hx : Function.Injective x) (b : ℕ → ℝ)
    (m : ℕ) (c : ℝ) :
    ∃ a, modes x a (m+1) 0 = c ∧
      ∀ k, modes x a (m+1) (k+1) - x m * modes x a (m+1) k = modes x b m k
```

### `E31.Principal.interp`

[line 43](../../principal/Principal31.lean#L43) · printed

```lean
theorem interp {x : ℕ → ℝ} (hx : Function.Injective x) (m : ℕ)
    (hr : ∀ j < m, |x j| ≤ 1/8)
    (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ k : ℕ, |f k| * 8^k ≤ B) :
    ∃ a, (∀ k < m, modes x a m k = f k) ∧
      ∀ k, |modes x a m k - f k| ≤ B * (2/7)^m
```

### `E31.Principal.principal_sharp`

[line 92](../../principal/Principal31.lean#L92) · printed

```lean
theorem principal_sharp (R : ℕ) (hR : 0 < R) :
    ∃ a : ℕ → ℝ,
      (∀ k < 2*R, 1 + (∑ j ∈ range (2*R), a j * (-(j:ℝ)/(16*R))^k) =
        if k < R then 0 else 1) ∧
      ∀ k ≥ R, |(1 + ∑ j ∈ range (2*R), a j * (-(j:ℝ)/(16*R))^k) - 1| ≤
        (32/49)^R / 8
```

### `E31.Principal.principal`

[line 134](../../principal/Principal31.lean#L134) · printed

```lean
theorem principal (R : ℕ) (hR : 0 < R) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 16*R ∧ ∃ a : ℕ → ℝ, ∃ L : ℕ, L ≤ N ∧
      (∀ k < R, 1 + (∑ j ∈ range L, a j * (-(j:ℝ)/N)^k) = 0) ∧
      ∀ k ≥ R, 1/2 ≤ 1 + (∑ j ∈ range L, a j * (-(j:ℝ)/N)^k) ∧
        1 + (∑ j ∈ range L, a j * (-(j:ℝ)/N)^k) ≤ 2
```
