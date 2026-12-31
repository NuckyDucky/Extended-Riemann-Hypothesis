# NarrowFork31

[Back to the index](../README.md)

Current source · `5802a8ba0f7c1a70c7281b300a088242497d0648cf8a3889bc83edbbdbcd08e1`

13 source declarations · 8 axiom reports per check

## Producer checks

* [rows/val/narrow/NarrowFork31.lean](../../rows/val/narrow/NarrowFork31.lean) · latest for this path
  * [Log](../../rows/val/narrow/Check1.log) · 0 warnings
  * Receipt SHA256 `a52d9431448ba9b6ff925288837ae1dde723a86fc531b0d050dda95cab6c84f1`
  * Object SHA256 `d30a773aeaa012d9fd2b285d3bbed2dbe111cd86f2150e48dcc701322b39e6f6`

## Direct imports

* [PrimeRule31](PrimeRule31.md)
* `Mathlib.Data.Finset.NatDivisors`
* `Mathlib.Data.Nat.Squarefree`
* `Mathlib.FieldTheory.Finite.Basic`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.DirectForcing.sum_split_prime`

[line 11](../../rows/val/narrow/NarrowFork31.lean#L11)

```lean
theorem sum_split_prime (q a : ℕ) (hq : q.Prime) (hc : q.Coprime a) (v : ℕ → ℕ) :
    (∑ e ∈ (q*a).divisors, v e) = (∑ e ∈ a.divisors, v e) + (∑ e ∈ a.divisors, v (q*e))
```

### `E31.DirectForcing.quotient_cases`

[line 19](../../rows/val/narrow/NarrowFork31.lean#L19)

```lean
private theorem quotient_cases {p l : ℕ} (hl : Squarefree l)
    (h : ∀ q : ℕ, q.Prime → q ∣ l → q = p) : l = 1 ∨ l = p
```

### `E31.DirectForcing.parity_fork`

[line 36](../../rows/val/narrow/NarrowFork31.lean#L36) · printed

```lean
theorem parity_fork {p d f : ℕ} (hd : 0 < d) (hs : Squarefree d)
    (v : ℕ → ℕ) (hodd : Odd (∑ e ∈ d.divisors, v e))
    (hz : ∀ e : ℕ, 0 < e → ¬f ∣ e → v e = 0)
    (hl : ∀ q e : ℕ, q.Prime → q ≠ p → 0 < e → f ∣ e → v (q*e) = v e) :
    (f = d ∧ Odd (v d)) ∨ d = f*p
```

### `E31.DirectForcing.divisorProduct`

[line 76](../../rows/val/narrow/NarrowFork31.lean#L76)

```lean
def divisorProduct (d : ℕ) := ∏ e ∈ d.divisors, mn e
```

### `E31.DirectForcing.divisor_positive`

[line 78](../../rows/val/narrow/NarrowFork31.lean#L78)

```lean
private theorem divisor_positive (d : ℕ) : 0 < divisorProduct d
```

### `E31.DirectForcing.divisor_value`

[line 81](../../rows/val/narrow/NarrowFork31.lean#L81) · printed

```lean
theorem divisor_value {d p : ℕ} (hp : p.Prime) :
    multiplicity p (divisorProduct d) = ∑ e ∈ d.divisors, multiplicity p (mn e)
```

### `E31.DirectForcing.eps_prod`

[line 88](../../rows/val/narrow/NarrowFork31.lean#L88)

```lean
private theorem eps_prod (s : Finset ℕ) :
    epsilon (∏ e ∈ s, mn e) = ∏ e ∈ s, epsilon (mn e)
```

### `E31.DirectForcing.product_sign`

[line 94](../../rows/val/narrow/NarrowFork31.lean#L94) · printed

```lean
theorem product_sign {d : ℕ} (hd : 0 < d) (hb : Orbit.blocked d)
    (hg : ∀ e : ℕ, e ∣ d → e ≠ d → epsilon (mn e) = 1) :
    epsilon (divisorProduct d) = -1
```

### `E31.DirectForcing.primitive_fork`

[line 101](../../rows/val/narrow/NarrowFork31.lean#L101) · printed

```lean
theorem primitive_fork {p d : ℕ} (hd : 0 < d) (hs : Squarefree d)
    (hp : p.Prime) (hi : epsilon p = -1) (hv : Odd (multiplicity p (divisorProduct d))) :
    (ordTwo p = d ∧ Odd (multiplicity p (mn d))) ∨ d = ordTwo p * p
```

### `E31.DirectForcing.minimal_bad`

[line 114](../../rows/val/narrow/NarrowFork31.lean#L114) · printed

```lean
theorem minimal_bad {d : ℕ} (hd : 0 < d) (hs : Squarefree d) (hb : Orbit.blocked d)
    (hg : ∀ e : ℕ, e ∣ d → e ≠ d → epsilon (mn e) = 1) :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧
      ((d < p ∧ d ∣ p-1 ∧ Odd (multiplicity p (mn d)) ∧
        ∀ n : ℕ, 0 < n → d ∣ n → represented (mn n) → Odd (multiplicity p (n/d)) ∧ p*d ∣ n)
      ∨ (∃ e : ℕ, 0 < e ∧ e < p ∧ d = e*p ∧ e ∣ p-1 ∧ p ∣ mn e))
```

### `E31.DirectForcing.class_fork`

[line 129](../../rows/val/narrow/NarrowFork31.lean#L129) · printed

```lean
theorem class_fork {d : ℕ} (hs : Squarefree d) (hb : Orbit.blocked d)
    (hg : ∀ e : ℕ, e ∣ d → e ≠ d → ¬Orbit.blocked e) :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧
      ((d^2 < p*d ∧ d ∣ p-1 ∧ Odd (multiplicity p (mn d)) ∧
        ∀ n : ℕ, 0 < n → d ∣ n → represented (mn n) → Odd (multiplicity p (n/d)) ∧ p*d ∣ n)
      ∨ (∃ e : ℕ, 0 < e ∧ e < p ∧ d = e*p ∧ e ∣ p-1 ∧ p ∣ mn e))
```

### `E31.DirectForcing.bad_forces`

[line 146](../../rows/val/narrow/NarrowFork31.lean#L146) · printed

```lean
theorem bad_forces {d : ℕ} (hb : Orbit.blocked d) :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧ Odd (multiplicity p (mn d)) ∧
      ∀ n : ℕ, 0 < n → d ∣ n → represented (mn n) →
        Odd (multiplicity p (n/d)) ∧ p*d ∣ n
```

### `E31.DirectForcing.exceptional_free`

[line 154](../../rows/val/narrow/NarrowFork31.lean#L154) · printed

```lean
theorem exceptional_free {d : ℕ} (hs : Squarefree d) (hb : Orbit.blocked d)
    (hg : ∀ e : ℕ, e ∣ d → e ≠ d → ¬Orbit.blocked e)
    (hfree : ∀ p : ℕ, p.Prime → p ∣ d → epsilon p ≠ -1) :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧ d^2 < p*d ∧ d ∣ p-1 ∧
      ∀ n : ℕ, 0 < n → d ∣ n → represented (mn n) →
        Odd (multiplicity p (n/d)) ∧ p*d ∣ n
```
