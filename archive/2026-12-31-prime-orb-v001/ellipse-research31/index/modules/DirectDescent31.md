# DirectDescent31

[Back to the index](../README.md)

Current source · `bbdbf4a352cfeb6609c04c4ba6e9a9fc80d7b3691653329dac976ff1ef3a4846`

30 source declarations · 10 axiom reports per check

## Producer checks

* [rows/val/direct/DirectDescent31.lean](../../rows/val/direct/DirectDescent31.lean) · latest for this path
  * [Log](../../rows/val/direct/Check2.log) · 0 warnings
  * Receipt SHA256 `3d05385f94f41027e2d0e1274ee42a1a69074eca3d7d59f1e64ba274dfc118cf`
  * Object SHA256 `68858cc0c5b2d622e322584d305b393fa558df9849ba6ef7c496360030c51aa4`

## Direct imports

* [ValWitness31](ValWitness31.md)
* [Orbit31](Orbit31.md)
* `Mathlib.NumberTheory.Multiplicity`
* `Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity`
* `Mathlib.Data.Nat.Factorization.Basic`
* `Mathlib.Data.Finset.Max`
* `Mathlib.Tactic.NormNum.Prime`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.DirectForcing.factPrime23`

[line 14](../../rows/val/direct/DirectDescent31.lean#L14)

```lean
local instance factPrime23 : Fact (Nat.Prime 23) := ⟨by decide⟩
```

### `E31.DirectForcing.mn`

[line 15](../../rows/val/direct/DirectDescent31.lean#L15)

```lean
def mn (n : ℕ) : ℕ := 2^n-1
```

### `E31.DirectForcing.represented`

[line 16](../../rows/val/direct/DirectDescent31.lean#L16)

```lean
def represented (a : ℕ) : Prop :=
  (∃ x y : ℤ, A (x,y) = a) ∨ (∃ x y : ℤ, B (x,y) = a)
```

### `E31.DirectForcing.mn_pos`

[line 19](../../rows/val/direct/DirectDescent31.lean#L19)

```lean
theorem mn_pos {d : ℕ} (hd : 0 < d) : 0 < mn d
```

### `E31.DirectForcing.mn_cast`

[line 22](../../rows/val/direct/DirectDescent31.lean#L22)

```lean
theorem mn_cast (d : ℕ) : (mn d : ℤ) = Orbit.M d
```

### `E31.DirectForcing.odd_dvd`

[line 28](../../rows/val/direct/DirectDescent31.lean#L28)

```lean
theorem odd_dvd {p n : ℕ} (ho : Odd (multiplicity p n)) : p ∣ n
```

### `E31.DirectForcing.valuation_lift`

[line 33](../../rows/val/direct/DirectDescent31.lean#L33)

```lean
theorem valuation_lift {p d q : ℕ} (hp : p.Prime) (hp2 : Odd p) (hd : 0 < d)
    (hq : 0 < q) (hv : p ∣ mn d) :
    multiplicity p (mn (d*q)) = multiplicity p (mn d) + multiplicity p q
```

### `E31.DirectForcing.odd_quotient`

[line 49](../../rows/val/direct/DirectDescent31.lean#L49)

```lean
theorem odd_quotient {p d n : ℕ} (hp : p.Prime) (hp2 : Odd p) (hd : 0 < d)
    (hn : 0 < n) (hdn : d ∣ n) (hv : Odd (multiplicity p (mn d)))
    (he : Even (multiplicity p (mn n))) :
    Odd (multiplicity p (n/d)) ∧ p*d ∣ n
```

### `E31.DirectForcing.inert_odd`

[line 63](../../rows/val/direct/DirectDescent31.lean#L63)

```lean
theorem inert_odd {p : ℕ} (hp : p.Prime) (hi : epsilon p = -1) : Odd p
```

### `E31.DirectForcing.reciprocity`

[line 69](../../rows/val/direct/DirectDescent31.lean#L69)

```lean
theorem reciprocity {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) :
    legendreSym p (-23) = legendreSym 23 p
```

### `E31.DirectForcing.inert_iff`

[line 79](../../rows/val/direct/DirectDescent31.lean#L79)

```lean
theorem inert_iff (p : ℕ) [NeZero p] :
    Inert (p : ℤ) ↔ ¬ IsSquare ((-23 : ℤ) : ZMod p)
```

### `E31.DirectForcing.powers_missing`

[line 92](../../rows/val/direct/DirectDescent31.lean#L92) · printed

```lean
theorem powers_missing {p : ℤ} (hp : Prime p) (h2 : ¬p ∣ 2) (hi : Inert p)
    (a : ℤ) (ha : ¬p ∣ a) (j : ℕ) : Orbit.missing (p^(2*j+1)*a)
```

### `E31.DirectForcing.missing_of_odd`

[line 107](../../rows/val/direct/DirectDescent31.lean#L107)

```lean
theorem missing_of_odd {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hi : epsilon p = -1)
    (ho : Odd (multiplicity p a)) : reps A a = 0 ∧ reps B a = 0
```

### `E31.DirectForcing.inert_even`

[line 134](../../rows/val/direct/DirectDescent31.lean#L134) · printed

```lean
theorem inert_even {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hi : epsilon p = -1)
    (hr : represented a) : Even (multiplicity p a)
```

### `E31.DirectForcing.force`

[line 147](../../rows/val/direct/DirectDescent31.lean#L147) · printed

```lean
theorem force {p d n : ℕ} (hp : p.Prime) (hi : epsilon p = -1)
    (hd : 0 < d) (hv : Odd (multiplicity p (mn d)))
    (hn : 0 < n) (hdn : d ∣ n) (hr : represented (mn n)) :
    Odd (multiplicity p (n/d)) ∧ p*d ∣ n
```

### `E31.DirectForcing.ordTwo`

[line 153](../../rows/val/direct/DirectDescent31.lean#L153)

```lean
def ordTwo (p : ℕ) := orderOf (2:ZMod p)
```

### `E31.DirectForcing.order_dvd`

[line 155](../../rows/val/direct/DirectDescent31.lean#L155)

```lean
theorem order_dvd (p e : ℕ) : ordTwo p ∣ e ↔ p ∣ mn e
```

### `E31.DirectForcing.order_size`

[line 161](../../rows/val/direct/DirectDescent31.lean#L161)

```lean
theorem order_size {p : ℕ} (hp : p.Prime) (hi : epsilon p = -1) :
    ordTwo p ∣ p-1 ∧ 0 < ordTwo p ∧ ordTwo p < p
```

### `E31.DirectForcing.geometric11`

[line 178](../../rows/val/direct/DirectDescent31.lean#L178)

```lean
private theorem geometric11 (l : ℕ) :
    ∃ s : ℕ, mn (11*l) = mn 11*s ∧ s%23 = l%23
```

### `E31.DirectForcing.eps_congr`

[line 191](../../rows/val/direct/DirectDescent31.lean#L191)

```lean
private theorem eps_congr {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : m%23 = n%23) : epsilon m = epsilon n
```

### `E31.DirectForcing.valuation_mul`

[line 197](../../rows/val/direct/DirectDescent31.lean#L197)

```lean
private theorem valuation_mul {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    multiplicity p (a*b) = multiplicity p a + multiplicity p b
```

### `E31.DirectForcing.next_inert`

[line 204](../../rows/val/direct/DirectDescent31.lean#L204) · printed

```lean
theorem next_inert {l q : ℕ} (hl : l.Prime) (hi : epsilon l = -1)
    (hne : l ≠ 89) (hq : 0 < q) (hlq : l ∣ q) (hr : represented (mn (11*q))) :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧ p ≠ 89 ∧ p ∣ q ∧ l < p
```

### `E31.DirectForcing.only89`

[line 243](../../rows/val/direct/DirectDescent31.lean#L243) · printed

```lean
theorem only89 {l q : ℕ} (hl : l.Prime) (hi : epsilon l = -1)
    (hq : 0 < q) (hlq : l ∣ q) (hr : represented (mn (11*q))) : l = 89
```

### `E31.DirectForcing.factor979`

[line 256](../../rows/val/direct/DirectDescent31.lean#L256)

```lean
def factor979 : ℕ := 7883576248112389199
```

### `E31.DirectForcing.factor_check`

[line 259](../../rows/val/direct/DirectDescent31.lean#L259) · printed

```lean
theorem factor_check :
    factor979 ∣ mn 979 ∧ Nat.Coprime factor979 (mn 979/factor979) ∧
    ¬89 ∣ factor979 ∧ factor979%23 = 19
```

### `E31.DirectForcing.witness979`

[line 264](../../rows/val/direct/DirectDescent31.lean#L264) · printed

```lean
theorem witness979 :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧ p ≠ 89 ∧ Odd (multiplicity p (mn 979))
```

### `E31.DirectForcing.one_val`

[line 282](../../rows/val/direct/DirectDescent31.lean#L282)

```lean
private theorem one_val (p d : ℕ) (h : p ∣ mn d) (h2 : ¬p^2 ∣ mn d) :
    Odd (multiplicity p (mn d))
```

### `E31.DirectForcing.no_eleven`

[line 289](../../rows/val/direct/DirectDescent31.lean#L289) · printed

```lean
theorem no_eleven {n : ℕ} (hn : 0 < n) (hr : represented (mn n)) : ¬ 11 ∣ n
```

### `E31.DirectForcing.no_four`

[line 303](../../rows/val/direct/DirectDescent31.lean#L303) · printed

```lean
theorem no_four {n : ℕ} (hn : 0 < n) (hr : represented (mn n)) : ¬ 4 ∣ n
```

### `E31.DirectForcing.exclusions`

[line 318](../../rows/val/direct/DirectDescent31.lean#L318) · printed

```lean
theorem exclusions {n : ℕ} (hn : 0 < n)
    (h : ∃ x y : ℤ, x^2+x*y+6*y^2 = (2:ℤ)^n-1 ∨ 2*x^2+x*y+3*y^2 = (2:ℤ)^n-1) :
    ¬11 ∣ n ∧ ¬4 ∣ n ∧ ¬22 ∣ n
```
