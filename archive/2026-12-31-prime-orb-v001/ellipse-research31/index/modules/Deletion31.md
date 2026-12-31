# Deletion31

[Back to the index](../README.md)

Current source · `50668e5c63f749a8504b4bc653d50bac40a857ab7aba4c8caa13a61374767d39`

20 source declarations · 9 axiom reports per check

## Producer checks

* [basedelete/Deletion31.lean](../../basedelete/Deletion31.lean) · latest for this path
  * [Log](../../basedelete/Check.log) · 0 warnings
  * Receipt SHA256 `48c5fc1ab0e0ee271d9ac56d4f6331f3ae52e870b56160819188f2ea59deaef7`
  * Object SHA256 `acc2856095d5e823a733c394685a0b39f424362d00077bb7e55d65424116966d`
* [basemask/Deletion31.lean](../../basemask/Deletion31.lean) · latest for this path
  * [Log](../../basemask/Check.log) · 0 warnings
  * Receipt SHA256 `90c00de0fb0f394a82d7d1c38ee53a9ae699f5c21b5635d0a49344ffbe7a5016`
  * Object SHA256 `acc2856095d5e823a733c394685a0b39f424362d00077bb7e55d65424116966d`
* [delete/Deletion31.lean](../../delete/Deletion31.lean) · latest for this path
  * [Log](../../delete/Check3.log) · 0 warnings
  * Receipt SHA256 `9f49d20094f3554b58cbdacfdb5ae0d7d69a7330c1daa7b7c6d9d2cb28caec50`
  * Object SHA256 `acc2856095d5e823a733c394685a0b39f424362d00077bb7e55d65424116966d`

## Direct imports

* `Mathlib.Basic.Complex.BigOperators`
* `Mathlib.Data.Nat.Cast.Field`
* `Mathlib.Tactic.Ring`
* `Mathlib.NumberTheory.ArithmeticFunction.Zeta`
* `Mathlib.Analysis.Complex.Norm`
* `Mathlib.Data.Nat.GCD.BigOperators`
* `Mathlib.Algebra.Ring.Periodic`
* `Mathlib.Tactic.Positivity`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Deletion.supported`

[line 16](../../basedelete/Deletion31.lean#L16)

```lean
def supported (D n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ∣ D
```

### `E31.Deletion.cut`

[line 19](../../basedelete/Deletion31.lean#L19)

```lean
def cut (P : ℕ → Prop) (b : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if P n then b n else 0, by simp⟩
```

### `E31.Deletion.cut_apply`

[line 22](../../basedelete/Deletion31.lean#L22)

```lean
theorem cut_apply (P : ℕ → Prop) [DecidablePred P] (b : ArithmeticFunction ℝ) (n : ℕ) :
    cut P b n = if P n then b n else 0
```

### `E31.Deletion.cut_mult`

[line 26](../../basedelete/Deletion31.lean#L26)

```lean
theorem cut_mult {P : ℕ → Prop} (h1 : P 1)
    (hm : ∀ m n : ℕ, Nat.Coprime m n → (P (m*n) ↔ P m ∧ P n))
    {b : ArithmeticFunction ℝ} (hb : b.IsMultiplicative) :
    (cut P b).IsMultiplicative
```

### `E31.Deletion.supp_mult`

[line 36](../../basedelete/Deletion31.lean#L36)

```lean
theorem supp_mult (D : ℕ) {b : ArithmeticFunction ℝ} (hb : b.IsMultiplicative) :
    (cut (supported D) b).IsMultiplicative
```

### `E31.Deletion.supp_power`

[line 48](../../basedelete/Deletion31.lean#L48)

```lean
theorem supp_power {p D : ℕ} (hp : p.Prime) (j : ℕ) :
    supported D (p^j) ↔ j = 0 ∨ p ∣ D
```

### `E31.Deletion.eval_pow`

[line 59](../../basedelete/Deletion31.lean#L59)

```lean
private theorem eval_pow {p : ℕ} (hp : p.Prime) (j : ℕ) (f g : ArithmeticFunction ℝ) :
    (f * g) (p^j) = ∑ i ∈ Finset.range (j+1), f (p^i) * g (p^(j-i))
```

### `E31.Deletion.delete`

[line 70](../../basedelete/Deletion31.lean#L70) · printed

```lean
theorem delete (D : ℕ) {a b : ArithmeticFunction ℝ}
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative) (hi : b*a = 1) :
    cut (supported D) b * a = cut (fun n => n.Coprime D) a
```

### `E31.Deletion.short_period`

[line 92](../../basedelete/Deletion31.lean#L92) · printed

```lean
theorem short_period (h : ℤ → ℂ) {c : ℕ} (hh : Function.Periodic h (c : ℤ)) (d : ℕ) :
    Function.Periodic (fun k : ℤ => h (d*k)) ((c / c.gcd d : ℕ) : ℤ)
```

### `E31.Deletion.finite_cut`

[line 110](../../basedelete/Deletion31.lean#L110) · printed

```lean
theorem finite_cut (D : ℕ) {b : ArithmeticFunction ℝ} (hb : b.IsMultiplicative)
    (hdeg : ∀ p : ℕ, p.Prime → ∀ j : ℕ, b (p^(j+3)) = 0) :
    cut (supported D) b = cut (fun d => d ∣ D^2) b
```

### `E31.Deletion.cost`

[line 135](../../basedelete/Deletion31.lean#L135)

```lean
def cost (c : ℕ) (b : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => |b n| / (Real.sqrt n * Nat.gcd c n), by simp⟩
```

### `E31.Deletion.cost_mult`

[line 138](../../basedelete/Deletion31.lean#L138)

```lean
theorem cost_mult (c : ℕ) {b : ArithmeticFunction ℝ} (hb : b.IsMultiplicative) :
    (cost c b).IsMultiplicative
```

### `E31.Deletion.cost_product`

[line 148](../../basedelete/Deletion31.lean#L148) · printed

```lean
theorem cost_product (c : ℕ) {b : ArithmeticFunction ℝ} (hb : b.IsMultiplicative)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (∑ d ∈ ((∏ p ∈ P, p)^2).divisors, cost c b d) =
    ∏ p ∈ P, (1 + cost c b p + cost c b (p^2))
```

### `E31.Deletion.partialSum`

[line 174](../../basedelete/Deletion31.lean#L174)

```lean
def partialSum (a : ArithmeticFunction ℝ) (h : ℤ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 N, (a n : ℂ) * h n
```

### `E31.Deletion.Sharp`

[line 177](../../basedelete/Deletion31.lean#L177)

```lean
def Sharp (a : ArithmeticFunction ℝ) : Prop :=
  ∀ (c : ℕ), 0 < c → ∀ h : ℤ → ℂ, Function.Periodic h (c : ℤ) →
    (∀ n, ‖h n‖ ≤ 1) → ∀ N : ℕ, 1 ≤ N → ‖partialSum a h N‖ ≤ c * Real.sqrt N
```

### `E31.Deletion.multiples`

[line 181](../../basedelete/Deletion31.lean#L181) · printed

```lean
theorem multiples (a : ArithmeticFunction ℝ) (h : ℤ → ℂ) (N d : ℕ) (hd : 0 < d) :
    (∑ n ∈ Icc 1 N, if d ∣ n then (a (n/d) : ℂ) * h n else 0) =
      partialSum a (fun k => h (d*k)) (N/d)
```

### `E31.Deletion.expand`

[line 203](../../basedelete/Deletion31.lean#L203) · printed

```lean
theorem expand (a b : ArithmeticFunction ℝ) (h : ℤ → ℂ) (N D : ℕ) (hD : D ≠ 0) :
    partialSum (cut (fun d => d ∣ D) b * a) h N =
    ∑ d ∈ D.divisors, (b d : ℂ) * partialSum a (fun k => h (d*k)) (N/d)
```

### `E31.Deletion.short_bound`

[line 227](../../basedelete/Deletion31.lean#L227) · printed

```lean
theorem short_bound {a : ArithmeticFunction ℝ} (ha : Sharp a) {c : ℕ} (hc : 0 < c)
    {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ)) (hh : ∀ n, ‖h n‖ ≤ 1)
    (N d : ℕ) (hd : 0 < d) :
    ‖partialSum a (fun k => h (d*k)) (N/d)‖ ≤
    (c : ℝ) * Real.sqrt N / (Real.sqrt d * Nat.gcd c d)
```

### `E31.Deletion.truncated_bound`

[line 251](../../basedelete/Deletion31.lean#L251) · printed

```lean
theorem truncated_bound {a b : ArithmeticFunction ℝ} (ha : a.IsMultiplicative)
    (hb : b.IsMultiplicative) (hi : b*a = 1)
    (hdeg : ∀ p : ℕ, p.Prime → ∀ j : ℕ, b (p^(j+3)) = 0)
    (hs : Sharp a) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {c : ℕ} (hc : 0 < c) {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ))
    (hh : ∀ n, ‖h n‖ ≤ 1) (N : ℕ) :
    ‖partialSum (cut (fun n => n.Coprime (∏ p ∈ P, p)) a) h N‖ ≤
      c * Real.sqrt N * ∑ d ∈ ((∏ p ∈ P, p)^2).divisors.filter (fun d => d ≤ N), cost c b d
```

### `E31.Deletion.delete_bound`

[line 276](../../basedelete/Deletion31.lean#L276) · printed

```lean
theorem delete_bound {a b : ArithmeticFunction ℝ} (ha : a.IsMultiplicative)
    (hb : b.IsMultiplicative) (hi : b*a = 1)
    (hdeg : ∀ p : ℕ, p.Prime → ∀ j : ℕ, b (p^(j+3)) = 0)
    (hs : Sharp a) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {c : ℕ} (hc : 0 < c) {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ))
    (hh : ∀ n, ‖h n‖ ≤ 1) (N : ℕ) :
    ‖partialSum (cut (fun n => n.Coprime (∏ p ∈ P, p)) a) h N‖ ≤
      c * Real.sqrt N * ∏ p ∈ P, (1 + cost c b p + cost c b (p^2))
```
