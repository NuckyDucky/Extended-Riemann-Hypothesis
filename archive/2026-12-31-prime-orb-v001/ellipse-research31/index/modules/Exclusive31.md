# Exclusive31

[Back to the index](../README.md)

Current source · `791bc1c8c5968117fcab98c671c842a907e3966a5025d476325e574a64ba3ac0`

24 source declarations · 17 axiom reports per check

## Producer checks

* [exclusive/Exclusive31.lean](../../exclusive/Exclusive31.lean) · latest for this path
  * [Log](../../exclusive/Check2.log) · 0 warnings
  * Receipt SHA256 `302052b86d582e4bdebb072b64a0a12390841594a2faebfc815309e7faaf4bb7`
  * Object SHA256 `d3a3bb7927c097859cf093c72ef2db44b18c5268605152cb1c606fa7af4c3ae2`

## Direct imports

* [Double31](Double31.md)
* `Mathlib.NumberTheory.ArithmeticFunction.Defs`
* `Mathlib.Data.Nat.Factorization.Basic`
* `Mathlib.Basic.Real.Basic`
* `Mathlib.Tactic.Linarith`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Exclusive.hits`

[line 20](../../exclusive/Exclusive31.lean#L20)

```lean
variable (R : ℕ → Prop) [DecidablePred R]
def hits (n : ℕ) : ℕ :=
  n.factorization.sum (fun p k => if R p then k else 0)
```

### `E31.Exclusive.marker`

[line 23](../../exclusive/Exclusive31.lean#L23)

```lean
variable (R : ℕ → Prop) [DecidablePred R]
def marker : ArithmeticFunction ℝ :=
  ⟨fun p => if p.Prime ∧ R p then 1 else 0, by simp [Nat.not_prime_zero]⟩
```

### `E31.Exclusive.marker_apply`

[line 26](../../exclusive/Exclusive31.lean#L26)

```lean
variable (R : ℕ → Prop) [DecidablePred R]
theorem marker_apply (p : ℕ) : marker R p = if p.Prime ∧ R p then 1 else 0
```

### `E31.Exclusive.hits_mul`

[line 28](../../exclusive/Exclusive31.lean#L28) · printed

```lean
variable (R : ℕ → Prop) [DecidablePred R]
theorem hits_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    hits R (x*y) = hits R x + hits R y
```

### `E31.Exclusive.hits_prime`

[line 36](../../exclusive/Exclusive31.lean#L36)

```lean
variable (R : ℕ → Prop) [DecidablePred R]
theorem hits_prime {p : ℕ} (hp : p.Prime) (hr : R p) : hits R p = 1
```

### `E31.Exclusive.hits_zero_iff`

[line 41](../../exclusive/Exclusive31.lean#L41) · printed

```lean
variable (R : ℕ → Prop) [DecidablePred R]
theorem hits_zero_iff {n : ℕ} (hn : n ≠ 0) :
    hits R n = 0 ↔ ∀ p : ℕ, p.Prime → R p → ¬p ∣ n
```

### `E31.Exclusive.one_hit`

[line 57](../../exclusive/Exclusive31.lean#L57) · printed

```lean
variable (R : ℕ → Prop) [DecidablePred R]
theorem one_hit {n : ℕ} (hn : n ≠ 0) :
    hits R n = 1 ↔ ∃ d p : ℕ, d*p = n ∧ hits R d = 0 ∧ p.Prime ∧ R p
```

### `E31.Exclusive.unique_hit`

[line 72](../../exclusive/Exclusive31.lean#L72) · printed

```lean
variable (R : ℕ → Prop) [DecidablePred R]
theorem unique_hit {d p d' p' : ℕ} (hd : d ≠ 0) (ht : hits R d = 0)
    (hp : p.Prime) (hp' : p'.Prime) (hr' : R p') (he : d'*p' = d*p) :
    (d',p') = (d,p)
```

### `E31.Exclusive.mass_step`

[line 81](../../exclusive/Exclusive31.lean#L81) · printed

```lean
variable (R : ℕ → Prop) [DecidablePred R]
theorem mass_step {m : ArithmeticFunction ℝ} (hm : m.IsMultiplicative)
    (hpos : ∀ p : ℕ, p.Prime → R p → 0 < m p)
    {d p : ℕ} (hd : d ≠ 0) (ht : hits R d = 0) (hp : p.Prime) (hr : R p) :
    0 < m (d*p) ↔ 0 < m d
```

### `E31.Exclusive.single_hit`

[line 88](../../exclusive/Exclusive31.lean#L88) · printed

```lean
variable (R : ℕ → Prop) [DecidablePred R]
theorem single_hit {m X Y : ArithmeticFunction ℝ}
    (hm : m.IsMultiplicative) (hpos : ∀ p : ℕ, p.Prime → R p → 0 < m p)
    (hx : ∀ n : ℕ, n ≠ 0 → X n = if 0 < m n ∧ hits R n = 0 then 1 else 0)
    (hy : ∀ n : ℕ, n ≠ 0 → Y n = if 0 < m n ∧ hits R n = 1 then 1 else 0) :
    X * marker R = Y
```

### `E31.Exclusive.extract`

[line 124](../../exclusive/Exclusive31.lean#L124) · printed

```lean
variable (R : ℕ → Prop) [DecidablePred R]
theorem extract {m X Y : ArithmeticFunction ℝ}
    (hm : m.IsMultiplicative) (hpos : ∀ p : ℕ, p.Prime → R p → 0 < m p)
    (hx : ∀ n : ℕ, n ≠ 0 → X n = if 0 < m n ∧ hits R n = 0 then 1 else 0)
    (hy : ∀ n : ℕ, n ≠ 0 → Y n = if 0 < m n ∧ hits R n = 1 then 1 else 0) :
    ∃ Z : ArithmeticFunction ℝ, Z * X = 1 ∧ Z * Y = marker R
```

### `E31.Exclusive.X`

[line 151](../../exclusive/Exclusive31.lean#L151)

```lean
def X : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ 0 < reps A n ∧ reps B n = 0 then 1 else 0, by simp⟩
```

### `E31.Exclusive.Y`

[line 154](../../exclusive/Exclusive31.lean#L154)

```lean
def Y : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ 0 < reps B n ∧ reps A n = 0 then 1 else 0, by simp⟩
```

### `E31.Exclusive.P`

[line 157](../../exclusive/Exclusive31.lean#L157)

```lean
def P : ArithmeticFunction ℝ :=
  marker (fun p => coeff false p = 2 ∧ coeff true p = -1)
```

### `E31.Exclusive.P_apply`

[line 160](../../exclusive/Exclusive31.lean#L160) · printed

```lean
theorem P_apply (p : ℕ) : P p =
    if p.Prime ∧ coeff false p = 2 ∧ coeff true p = -1 then 1 else 0
```

### `E31.Exclusive.mass_at_turn`

[line 163](../../exclusive/Exclusive31.lean#L163) · printed

```lean
theorem mass_at_turn {p : ℕ} (hp : p.Prime) (ht : coeff true p = -1) :
    coeff false p = 2
```

### `E31.Exclusive.P_marker`

[line 171](../../exclusive/Exclusive31.lean#L171) · printed

```lean
theorem P_marker : P = marker (fun p => coeff true p = -1)
```

### `E31.Exclusive.X_apply`

[line 180](../../exclusive/Exclusive31.lean#L180) · printed

```lean
theorem X_apply (n : ℕ) (hn : n ≠ 0) :
    X n = if 0 < coeff false n ∧ Double.turns n = 0 then 1 else 0
```

### `E31.Exclusive.Y_apply`

[line 184](../../exclusive/Exclusive31.lean#L184) · printed

```lean
theorem Y_apply (n : ℕ) (hn : n ≠ 0) :
    Y n = if 0 < coeff false n ∧ Double.turns n = 1 then 1 else 0
```

### `E31.Exclusive.boolean_product`

[line 188](../../exclusive/Exclusive31.lean#L188) · printed

```lean
theorem boolean_product : X * P = Y
```

### `E31.Exclusive.X_one`

[line 195](../../exclusive/Exclusive31.lean#L195) · printed

```lean
theorem X_one : X 1 = 1
```

### `E31.Exclusive.boolean_extract`

[line 198](../../exclusive/Exclusive31.lean#L198) · printed

```lean
theorem boolean_extract : ∃ Z : ArithmeticFunction ℝ, Z * X = 1 ∧ Z * Y = P
```

### `E31.Exclusive.unique_quotient`

[line 205](../../exclusive/Exclusive31.lean#L205) · printed

```lean
theorem unique_quotient (Q : ArithmeticFunction ℝ) : X * Q = Y ↔ Q = P
```

### `E31.Exclusive.only_B_split`

[line 213](../../exclusive/Exclusive31.lean#L213) · printed

```lean
theorem only_B_split {n : ℕ} (hn : n ≠ 0) :
    (0 < reps B n ∧ reps A n = 0) ↔
      ∃ d p : ℕ, d*p = n ∧ (0 < reps A d ∧ reps B d = 0) ∧
        p.Prime ∧ coeff false p = 2 ∧ coeff true p = -1
```
