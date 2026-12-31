# DelaySign31

[Back to the index](../README.md)

Current source · `7b3c147bcd8414ac9c4a0c0f4c52f0e132805fd9e79f9c6932a60f84fed45b73`

13 source declarations · 10 axiom reports per check

## Producer checks

* [gao/DelaySign31.lean](../../gao/DelaySign31.lean) · latest for this path
  * [Log](../../gao/delay2.log) · 0 warnings
  * Receipt SHA256 `ba46363fcd364c5409a1ca065a2cdecbabc85eb2178ccb42e9b5ea1270c21277`
  * Object SHA256 `b2557b2052f88bbdc8ddcfe11b53315bb71b26c1ee9a677202d993cf7ca3ad0f`

## Direct imports

* `Mathlib.NumberTheory.ArithmeticFunction.Defs`
* `Mathlib.Algebra.Order.BigOperators.Group.Finset`
* `Mathlib.Data.Nat.Choose.Basic`
* `Mathlib.Tactic.Ring`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `DelaySign31.AF`

[line 11](../../gao/DelaySign31.lean#L11)

```lean
abbrev AF := ArithmeticFunction ℤ
```

### `DelaySign31.binomial_majorant`

[line 13](../../gao/DelaySign31.lean#L13) · printed

```lean
theorem binomial_majorant (g k : ℕ) :
    |(-1 : ℤ)^k * g.choose k| ≤ (g.multichoose k : ℤ)
```

### `DelaySign31.EulerTable`

[line 24](../../gao/DelaySign31.lean#L24)

```lean
def EulerTable (H u : AF) : Prop :=
  ∀ p e : ℕ, p.Prime → 0 < e →
    (H (p^e) = 0 ∧ u (p^e) = 0) ∨
    ∃ g k : ℕ, H (p^e) = (g.multichoose k : ℤ) ∧
               u (p^e) = (-1 : ℤ)^k * g.choose k
```

### `DelaySign31.domination`

[line 30](../../gao/DelaySign31.lean#L30) · printed

```lean
theorem domination {H u : AF} (hH : H.IsMultiplicative) (hu : u.IsMultiplicative)
    (tab : EulerTable H u) (n : ℕ) : |u n| ≤ H n
```

### `DelaySign31.conv_nonneg`

[line 44](../../gao/DelaySign31.lean#L44) · printed

```lean
theorem conv_nonneg {f g : AF} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (n : ℕ) : 0 ≤ (f*g) n
```

### `DelaySign31.pow_nonneg`

[line 49](../../gao/DelaySign31.lean#L49) · printed

```lean
theorem pow_nonneg {f : AF} (hf : ∀ n, 0 ≤ f n) (r n : ℕ) : 0 ≤ (f^r) n
```

### `DelaySign31.normalize`

[line 59](../../gao/DelaySign31.lean#L59) · printed

```lean
theorem normalize (H u : AF) (r : ℕ) :
    (-1 : AF)^r * (u * (1-H)^r) = u * (H-1)^r
```

### `DelaySign31.factor`

[line 64](../../gao/DelaySign31.lean#L64) · printed

```lean
theorem factor {H u : AF} (hinv : u * H = 1) (r : ℕ) :
    u * (H-1)^(r+2) = (H+u-(1+1)) * (H-1)^r
```

### `DelaySign31.signed_nonneg`

[line 74](../../gao/DelaySign31.lean#L74) · printed

```lean
theorem signed_nonneg {H u : AF} (hH : H.IsMultiplicative) (hu : u.IsMultiplicative)
    (tab : EulerTable H u) (hinv : u * H = 1) (r n : ℕ) :
    0 ≤ ((-1 : AF)^(r+2) * (u * (1-H)^(r+2))) n
```

### `DelaySign31.Support`

[line 96](../../gao/DelaySign31.lean#L96)

```lean
def Support (f : AF) (w : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ n : ℕ, w n < r → f n = 0
```

### `DelaySign31.support_mul`

[line 99](../../gao/DelaySign31.lean#L99) · printed

```lean
theorem support_mul {f g : AF} {w : ℕ → ℕ} {r s : ℕ}
    (add : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → w m + w n ≤ w (m*n))
    (hf : Support f w r) (hg : Support g w s) : Support (f*g) w (r+s)
```

### `DelaySign31.delayed_support`

[line 113](../../gao/DelaySign31.lean#L113) · printed

```lean
theorem delayed_support {H : AF} (u : AF) (w : ℕ → ℕ)
    (add : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → w m + w n ≤ w (m*n))
    (unit : H 1 = 1) (pos : ∀ n, n ≠ 1 → H n ≠ 0 → 1 ≤ w n)
    (r : ℕ) : Support (u * (1-H)^r) w r
```

### `DelaySign31.twice_residual`

[line 133](../../gao/DelaySign31.lean#L133) · printed

```lean
theorem twice_residual {R : Type*} [CommRing R] (N j h h₂ D : R)
    (regular : h^2 = D*h) :
    (N^2-j^2)*h^2 - (N+j)*h₂ =
      (N+j)*(h^2-h₂ + D*(N-j-1)*h)
```
