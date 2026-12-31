# CubeBase31

[Back to the index](../README.md)

Current source · `7c47764ee96181aa9443298c59cb37dfe4ef98ab68cd228398c49fc4dff11305`

24 source declarations · 10 axiom reports per check

## Producer checks

* [basecube/CubeBase31.lean](../../basecube/CubeBase31.lean) · latest for this path
  * [Log](../../basecube/Replay.log) · 0 warnings
  * Receipt SHA256 `3e0e731fbfc902ad688849b98ee937c0692bce0b4207878c4c8fe8d0d4a888d5`
  * Object SHA256 `934be4e87f9fb64cac0177e5ac09385781ce6af1c17be0a4a41ee4f615abc726`
* [cube/CubeBase31.lean](../../cube/CubeBase31.lean) · latest for this path
  * [Log](../../cube/Base2.log) · 0 warnings
  * Receipt SHA256 `5dd3c6317cfd87d8dff5abc4f688c74e81ec9335088738d505db05bf864f6020`
  * Object SHA256 `934be4e87f9fb64cac0177e5ac09385781ce6af1c17be0a4a41ee4f615abc726`

## Direct imports

* `Mathlib.NumberTheory.ArithmeticFunction.Defs`
* `Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset`
* `Mathlib.Basic.Real.Basic`
* `Mathlib.Tactic.Positivity`
* `Mathlib.Tactic.Linarith`
* `Mathlib.Tactic.IntervalCases`
* `Mathlib.Tactic.Ring`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.CubeData`

[line 14](../../basecube/CubeBase31.lean#L14)

```lean
structure CubeData where
  coeff : Bool → ArithmeticFunction ℝ
  invCoeff : Bool → ArithmeticFunction ℝ
  multiplicative : ∀ c, (coeff c).IsMultiplicative
  inv_multiplicative : ∀ c, (invCoeff c).IsMultiplicative
  inverse : ∀ c, invCoeff c * coeff c = 1
  inv_power : ∀ (c : Bool) {p : ℕ}, p.Prime → ∀ j : ℕ,
    invCoeff c (p^j) = match j with
      | 0 => 1
      | 1 => -coeff c p
      | 2 => coeff false p - 1
      | _+3 => 0
  recurrence : ∀ (c : Bool) {p : ℕ}, p.Prime → ∀ j : ℕ,
    coeff c (p^(j+2)) =
      coeff c p * coeff c (p^(j+1)) - (coeff false p - 1) * coeff c (p^j)
  prime_types : ∀ {p : ℕ}, p.Prime →
    (coeff false p = coeff true p ∧
      (coeff false p = 0 ∨ coeff false p = 1 ∨ coeff false p = 2)) ∨
    (coeff false p = 2 ∧ coeff true p = -1)
```

### `E31.CubeData.coeff_unit`

[line 37](../../basecube/CubeBase31.lean#L37)

```lean
variable (D : CubeData)
theorem coeff_unit (c : Bool) : D.coeff c 1 = 1
```

### `E31.CubeData.localInv`

[line 39](../../basecube/CubeBase31.lean#L39)

```lean
variable (D : CubeData)
def localInv (c : Bool) (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => -D.coeff c p
  | 2 => D.coeff false p - 1
  | _ + 3 => 0
```

### `E31.CubeData.inv_at_power`

[line 45](../../basecube/CubeBase31.lean#L45)

```lean
variable (D : CubeData)
theorem inv_at_power (c : Bool) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    D.invCoeff c (p^j) = D.localInv c p j
```

### `E31.CubeData.eval_pow`

[line 52](../../basecube/CubeBase31.lean#L52)

```lean
variable (D : CubeData)
theorem eval_pow {p : ℕ} (hp : p.Prime) (j : ℕ) (f g : ArithmeticFunction ℝ) :
    (f * g) (p^j) = ∑ i ∈ Finset.range (j+1), f (p^i) * g (p^(j-i))
```

### `E31.CubeData.u`

[line 63](../../basecube/CubeBase31.lean#L63)

```lean
variable (D : CubeData)
def u : ArithmeticFunction ℝ := ⟨fun n => |D.invCoeff true n|, by simp⟩
```

### `E31.CubeData.u_apply`

[line 65](../../basecube/CubeBase31.lean#L65)

```lean
variable (D : CubeData)
theorem u_apply (n : ℕ) : D.u n = |D.invCoeff true n|
```

### `E31.CubeData.u_nonneg`

[line 67](../../basecube/CubeBase31.lean#L67)

```lean
variable (D : CubeData)
theorem u_nonneg (n : ℕ) : 0 ≤ D.u n
```

### `E31.CubeData.u_mul`

[line 69](../../basecube/CubeBase31.lean#L69)

```lean
variable (D : CubeData)
theorem u_mul : D.u.IsMultiplicative
```

### `E31.CubeData.compare_powers`

[line 76](../../basecube/CubeBase31.lean#L76) · printed

```lean
variable (D : CubeData)
theorem compare_powers {f g : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (h : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 ≤ f (p^j) ∧ f (p^j) ≤ g (p^j))
    (n : ℕ) : f n ≤ g n
```

### `E31.CubeData.split_mass`

[line 88](../../basecube/CubeBase31.lean#L88) · printed

```lean
variable (D : CubeData)
variable {p : ℕ}
theorem split_mass (hp : p.Prime) (hm : D.coeff false p = 2) (j : ℕ) :
    D.coeff false (p^j) = (j:ℝ) + 1
```

### `E31.CubeData.mass_power_nonneg`

[line 100](../../basecube/CubeBase31.lean#L100)

```lean
variable (D : CubeData)
variable {p : ℕ}
theorem mass_power_nonneg (hp : p.Prime) (j : ℕ) :
    0 ≤ D.coeff false (p^j)
```

### `E31.CubeData.equal_powers`

[line 117](../../basecube/CubeBase31.lean#L117)

```lean
variable (D : CubeData)
variable {p : ℕ}
theorem equal_powers (hp : p.Prime) (he : D.coeff false p = D.coeff true p) (j : ℕ) :
    D.coeff false (p^j) = D.coeff true (p^j)
```

### `E31.CubeData.u_mass_power`

[line 127](../../basecube/CubeBase31.lean#L127)

```lean
variable (D : CubeData)
variable {p : ℕ}
theorem u_mass_power (hp : p.Prime) (j : ℕ) : D.u (p^j) ≤ D.coeff false (p^j)
```

### `E31.CubeData.u_mass`

[line 143](../../basecube/CubeBase31.lean#L143) · printed

```lean
variable (D : CubeData)
variable {p : ℕ}
theorem u_mass (n : ℕ) : D.u n ≤ D.coeff false n
```

### `E31.CubeData.mass_nonneg`

[line 147](../../basecube/CubeBase31.lean#L147) · printed

```lean
variable (D : CubeData)
variable {p : ℕ}
theorem mass_nonneg (n : ℕ) : 0 ≤ D.coeff false n
```

### `E31.CubeData.turn_triple`

[line 151](../../basecube/CubeBase31.lean#L151) · printed

```lean
variable (D : CubeData)
variable {p : ℕ}
theorem turn_triple (hp : p.Prime) (hm : D.coeff false p = 2)
    (ha : D.coeff true p = -1) (j : ℕ) :
    let f := D.coeff false * D.coeff true
    f (p^(j+2)) + f (p^(j+1)) + f (p^j) = (j:ℝ) + 3
```

### `E31.CubeData.turn_floor`

[line 168](../../basecube/CubeBase31.lean#L168) · printed

```lean
variable (D : CubeData)
variable {p : ℕ}
theorem turn_floor (hp : p.Prime) (hm : D.coeff false p = 2)
    (ha : D.coeff true p = -1) (j : ℕ) :
    (D.coeff false * D.coeff true) (p^j) = ((j/3 : ℕ) : ℝ) + 1
```

### `E31.CubeData.u_cube_support`

[line 192](../../basecube/CubeBase31.lean#L192) · printed

```lean
variable (D : CubeData)
variable {p : ℕ}
theorem u_cube_support (hp : p.Prime) (j : ℕ) (hj : 6 < j) :
    (D.u*D.u*D.u) (p^j) = 0
```

### `E31.CubeData.u_cube_turn`

[line 208](../../basecube/CubeBase31.lean#L208) · printed

```lean
variable (D : CubeData)
variable {p : ℕ}
theorem u_cube_turn (hp : p.Prime) (hm : D.coeff false p = 2)
    (ha : D.coeff true p = -1) (j : ℕ) :
    (D.u*D.u*D.u) (p^j) ≤ ∑ i ∈ range (j+1), ((i:ℝ)+1)
```

### `E31.CubeData.u_square_nonneg`

[line 218](../../basecube/CubeBase31.lean#L218)

```lean
variable (D : CubeData)
variable {p : ℕ}
theorem u_square_nonneg (hp : p.Prime) (j : ℕ) : 0 ≤ (D.u*D.u) (p^j)
```

### `E31.CubeData.u_cube_nonneg`

[line 222](../../basecube/CubeBase31.lean#L222)

```lean
variable (D : CubeData)
variable {p : ℕ}
theorem u_cube_nonneg (hp : p.Prime) (j : ℕ) : 0 ≤ (D.u*D.u*D.u) (p^j)
```

### `E31.CubeData.cube_power`

[line 226](../../basecube/CubeBase31.lean#L226) · printed

```lean
variable (D : CubeData)
variable {p : ℕ}
theorem cube_power (hp : p.Prime) (j : ℕ) :
    (D.u*D.u*D.u) (p^j) ≤ (D.coeff false * D.coeff false * D.coeff true) (p^j)
```

### `E31.CubeData.cube`

[line 244](../../basecube/CubeBase31.lean#L244) · printed

```lean
variable (D : CubeData)
variable {p : ℕ}
theorem cube (n : ℕ) :
    (D.u*D.u*D.u) n ≤ (D.coeff false * D.coeff false * D.coeff true) n
```
