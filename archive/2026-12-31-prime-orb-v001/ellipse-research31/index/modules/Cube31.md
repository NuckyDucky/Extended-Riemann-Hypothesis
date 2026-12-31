# Cube31

[Back to the index](../README.md)

Current source · `a96209c472976596d5ecf91296f6217803259c3fb83429a46cc798e573dcb5fc`

9 source declarations · 6 axiom reports per check

## Producer checks

* [cube/Cube31.lean](../../cube/Cube31.lean) · latest for this path
  * [Log](../../cube/Full2.log) · 0 warnings
  * Receipt SHA256 `7a3cc9d292f414e66775815bce03920191fb5b63c55d40f08df2f7ddf434043f`
  * Object SHA256 `2ebb1ce9686991be6a13ba5e3b7f5286ec23aa3cbf0178b486ce5f85fa4239c6`

## Direct imports

* [CubeBase31](CubeBase31.md)
* `EllipseInverse`
* `Mathlib.Tactic.FinCases`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.prime_types`

[line 11](../../cube/Cube31.lean#L11) · printed

```lean
variable {p : ℕ}
theorem prime_types (hp : p.Prime) :
    (coeff false p = coeff true p ∧
      (coeff false p = 0 ∨ coeff false p = 1 ∨ coeff false p = 2)) ∨
    (coeff false p = 2 ∧ coeff true p = -1)
```

### `E31.ellipseCube`

[line 25](../../cube/Cube31.lean#L25) · printed

```lean
variable {p : ℕ}
def ellipseCube : CubeData where
  coeff := coeff
  invCoeff := invCoeff
  multiplicative := multiplicative
  inv_multiplicative := inv_multiplicative
  inverse := inverse
  inv_power := by
    intro c p hp j
    rw [inv_power c hp]
    match j with
    | 0 | 1 | 2 | _+3 => rfl
  recurrence := fun c {_} hp j => recurrence c hp j
  prime_types := fun {_} hp => prime_types hp
```

### `E31.u`

[line 39](../../cube/Cube31.lean#L39)

```lean
variable {p : ℕ}
abbrev u := ellipseCube.u
```

### `E31.u_apply`

[line 40](../../cube/Cube31.lean#L40)

```lean
variable {p : ℕ}
theorem u_apply (n : ℕ) : u n = |invCoeff true n|
```

### `E31.u_nonneg`

[line 41](../../cube/Cube31.lean#L41)

```lean
variable {p : ℕ}
theorem u_nonneg (n : ℕ) : 0 ≤ u n
```

### `E31.u_mass`

[line 42](../../cube/Cube31.lean#L42) · printed

```lean
variable {p : ℕ}
theorem u_mass (n : ℕ) : u n ≤ coeff false n
```

### `E31.mass_nonneg`

[line 43](../../cube/Cube31.lean#L43) · printed

```lean
variable {p : ℕ}
theorem mass_nonneg (n : ℕ) : 0 ≤ coeff false n
```

### `E31.cube`

[line 45](../../cube/Cube31.lean#L45) · printed

```lean
variable {p : ℕ}
theorem cube (n : ℕ) :
    (u*u*u) n ≤ (coeff false * coeff false * coeff true) n
```

### `E31.turn_two`

[line 48](../../cube/Cube31.lean#L48) · printed

```lean
variable {p : ℕ}
theorem turn_two : coeff false 2 = 2 ∧ coeff true 2 = -1
```
