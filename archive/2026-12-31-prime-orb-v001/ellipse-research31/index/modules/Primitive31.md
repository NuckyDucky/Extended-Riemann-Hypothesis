# Primitive31

[Back to the index](../README.md)

Current source · `26d0097e0b814f3f026372fd586d7bc5ed7a4874d2bea51d82da541063b18857`

13 source declarations · 6 axiom reports per check

## Producer checks

* [rows/val/primitive/Primitive31.lean](../../rows/val/primitive/Primitive31.lean) · latest for this path
  * [Log](../../rows/val/primitive/Check1.log) · 0 warnings
  * Receipt SHA256 `34618278bd901c2efd84f160da2cc29a8ae5889a181bfb46252ecf1ab1df98b7`
  * Object SHA256 `ac487afb4482ec81f25f5ed3f7451e6d32151f1692c006b8d0e9f8db0d0af28d`

## Direct imports

* [Forced31](Forced31.md)
* `Mathlib.Data.Finset.NatDivisors`
* `Mathlib.Data.Nat.Squarefree`
* `Mathlib.FieldTheory.Finite.Basic`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Forced.sum_split_prime`

[line 11](../../rows/val/primitive/Primitive31.lean#L11)

```lean
theorem sum_split_prime (q a : ℕ) (hq : q.Prime) (hc : q.Coprime a) (v : ℕ → ℕ) :
    (∑ e ∈ (q*a).divisors, v e) = (∑ e ∈ a.divisors, v e) + (∑ e ∈ a.divisors, v (q*e))
```

### `E31.Forced.quotient_cases`

[line 19](../../rows/val/primitive/Primitive31.lean#L19)

```lean
private theorem quotient_cases {p l : ℕ} (hl : Squarefree l)
    (h : ∀ q : ℕ, q.Prime → q ∣ l → q = p) : l = 1 ∨ l = p
```

### `E31.Forced.parity_fork`

[line 36](../../rows/val/primitive/Primitive31.lean#L36) · printed

```lean
theorem parity_fork {p d f : ℕ} (hd : 0 < d) (hs : Squarefree d)
    (v : ℕ → ℕ) (hodd : Odd (∑ e ∈ d.divisors, v e))
    (hz : ∀ e : ℕ, 0 < e → ¬f ∣ e → v e = 0)
    (hl : ∀ q e : ℕ, q.Prime → q ≠ p → 0 < e → f ∣ e → v (q*e) = v e) :
    (f = d ∧ Odd (v d)) ∨ d = f*p
```

### `E31.Forced.divisorProduct`

[line 76](../../rows/val/primitive/Primitive31.lean#L76)

```lean
def divisorProduct (d : ℕ) := ∏ e ∈ d.divisors, mn e
```

### `E31.Forced.divisor_positive`

[line 78](../../rows/val/primitive/Primitive31.lean#L78)

```lean
private theorem divisor_positive (d : ℕ) : 0 < divisorProduct d
```

### `E31.Forced.divisor_value`

[line 81](../../rows/val/primitive/Primitive31.lean#L81) · printed

```lean
theorem divisor_value {d p : ℕ} (hp : p.Prime) :
    multiplicity p (divisorProduct d) = ∑ e ∈ d.divisors, multiplicity p (mn e)
```

### `E31.Forced.eps_prod`

[line 88](../../rows/val/primitive/Primitive31.lean#L88)

```lean
private theorem eps_prod (s : Finset ℕ) :
    epsilon (∏ e ∈ s, mn e) = ∏ e ∈ s, epsilon (mn e)
```

### `E31.Forced.product_sign`

[line 94](../../rows/val/primitive/Primitive31.lean#L94) · printed

```lean
theorem product_sign {d : ℕ} (hd : 0 < d) (hb : Orbit.blocked d)
    (hg : ∀ e : ℕ, e ∣ d → e ≠ d → epsilon (mn e) = 1) :
    epsilon (divisorProduct d) = -1
```

### `E31.Forced.ordTwo`

[line 101](../../rows/val/primitive/Primitive31.lean#L101)

```lean
def ordTwo (p : ℕ) := orderOf (2:ZMod p)
```

### `E31.Forced.order_dvd`

[line 103](../../rows/val/primitive/Primitive31.lean#L103) · printed

```lean
theorem order_dvd (p e : ℕ) : ordTwo p ∣ e ↔ p ∣ mn e
```

### `E31.Forced.order_size`

[line 109](../../rows/val/primitive/Primitive31.lean#L109)

```lean
theorem order_size {p : ℕ} (hp : p.Prime) (hi : epsilon p = -1) :
    ordTwo p ∣ p-1 ∧ 0 < ordTwo p ∧ ordTwo p < p
```

### `E31.Forced.primitive_fork`

[line 126](../../rows/val/primitive/Primitive31.lean#L126) · printed

```lean
theorem primitive_fork {p d : ℕ} (hd : 0 < d) (hs : Squarefree d)
    (hp : p.Prime) (hi : epsilon p = -1) (hv : Odd (multiplicity p (divisorProduct d))) :
    (ordTwo p = d ∧ Odd (multiplicity p (mn d))) ∨ d = ordTwo p * p
```

### `E31.Forced.minimal_bad`

[line 139](../../rows/val/primitive/Primitive31.lean#L139) · printed

```lean
theorem minimal_bad {d : ℕ} (hd : 0 < d) (hs : Squarefree d) (hb : Orbit.blocked d)
    (hg : ∀ e : ℕ, e ∣ d → e ≠ d → epsilon (mn e) = 1) :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧
      ((d < p ∧ d ∣ p-1 ∧ Odd (multiplicity p (mn d)) ∧
        ∀ n : ℕ, 0 < n → d ∣ n → represented (mn n) → Odd (multiplicity p (n/d)) ∧ p*d ∣ n)
      ∨ (∃ e : ℕ, 0 < e ∧ e < p ∧ d = e*p ∧ e ∣ p-1 ∧ p ∣ mn e))
```
