# Forced31

[Back to the index](../README.md)

Current source · `d7a9ff4b050980b87f63f35ef689cf5be8d600c404aedb22405a714e92419223`

15 source declarations · 7 axiom reports per check

## Producer checks

* [rows/val/Forced31.lean](../../rows/val/Forced31.lean) · latest for this path
  * [Log](../../rows/val/Check2.log) · 0 warnings
  * Receipt SHA256 `af7be095c8163e1ee632621f9bdfbab48ab99407e13b7d7fabcc7c4bdb57909f`
  * Object SHA256 `61be06ef6f9ff22cf96d1d0add3ab96cdda4e278d28bc2c4b6d8855e93891289`

## Direct imports

* [Pair31](Pair31.md)
* [ValWitness31](ValWitness31.md)
* [Orbit31](Orbit31.md)
* `Mathlib.NumberTheory.Multiplicity`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Forced.mn`

[line 11](../../rows/val/Forced31.lean#L11)

```lean
def mn (n : ℕ) : ℕ := 2^n-1
```

### `E31.Forced.represented`

[line 12](../../rows/val/Forced31.lean#L12)

```lean
def represented (a : ℕ) : Prop :=
  (∃ x y : ℤ, A (x,y) = a) ∨ (∃ x y : ℤ, B (x,y) = a)
```

### `E31.Forced.mn_pos`

[line 15](../../rows/val/Forced31.lean#L15)

```lean
theorem mn_pos {d : ℕ} (hd : 0 < d) : 0 < mn d
```

### `E31.Forced.mn_cast`

[line 18](../../rows/val/Forced31.lean#L18)

```lean
theorem mn_cast (d : ℕ) : (mn d : ℤ) = Orbit.M d
```

### `E31.Forced.odd_dvd`

[line 24](../../rows/val/Forced31.lean#L24)

```lean
theorem odd_dvd {p n : ℕ} (ho : Odd (multiplicity p n)) : p ∣ n
```

### `E31.Forced.valuation_lift`

[line 29](../../rows/val/Forced31.lean#L29) · printed

```lean
theorem valuation_lift {p d q : ℕ} (hp : p.Prime) (hp2 : Odd p) (hd : 0 < d)
    (hq : 0 < q) (hv : p ∣ mn d) :
    multiplicity p (mn (d*q)) = multiplicity p (mn d) + multiplicity p q
```

### `E31.Forced.odd_quotient`

[line 45](../../rows/val/Forced31.lean#L45) · printed

```lean
theorem odd_quotient {p d n : ℕ} (hp : p.Prime) (hp2 : Odd p) (hd : 0 < d)
    (hn : 0 < n) (hdn : d ∣ n) (hv : Odd (multiplicity p (mn d)))
    (he : Even (multiplicity p (mn n))) :
    Odd (multiplicity p (n/d)) ∧ p*d ∣ n
```

### `E31.Forced.odd_inert_zero`

[line 59](../../rows/val/Forced31.lean#L59)

```lean
theorem odd_inert_zero {p : ℕ} (hp : p.Prime) (hi : epsilon p = -1) (j : ℕ) :
    coeff false (p^(2*j+1)) = 0
```

### `E31.Forced.missing_of_odd`

[line 68](../../rows/val/Forced31.lean#L68)

```lean
theorem missing_of_odd {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hi : epsilon p = -1)
    (ho : Odd (multiplicity p a)) : reps A a = 0 ∧ reps B a = 0
```

### `E31.Forced.inert_even`

[line 77](../../rows/val/Forced31.lean#L77) · printed

```lean
theorem inert_even {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hi : epsilon p = -1)
    (hr : represented a) : Even (multiplicity p a)
```

### `E31.Forced.inert_odd`

[line 90](../../rows/val/Forced31.lean#L90)

```lean
theorem inert_odd {p : ℕ} (hp : p.Prime) (hi : epsilon p = -1) : Odd p
```

### `E31.Forced.force`

[line 96](../../rows/val/Forced31.lean#L96) · printed

```lean
theorem force {p d n : ℕ} (hp : p.Prime) (hi : epsilon p = -1)
    (hd : 0 < d) (hv : Odd (multiplicity p (mn d)))
    (hn : 0 < n) (hdn : d ∣ n) (hr : represented (mn n)) :
    Odd (multiplicity p (n/d)) ∧ p*d ∣ n
```

### `E31.Forced.blocked_sign`

[line 102](../../rows/val/Forced31.lean#L102) · printed

```lean
theorem blocked_sign {d : ℕ} (hd : Orbit.blocked d) : epsilon (mn d) = -1
```

### `E31.Forced.forced_divisor`

[line 112](../../rows/val/Forced31.lean#L112) · printed

```lean
theorem forced_divisor {d : ℕ} (hd : 0 < d) (hs : epsilon (mn d) = -1) :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧ Odd (multiplicity p (mn d)) ∧
      ∀ n : ℕ, 0 < n → d ∣ n → represented (mn n) →
        Odd (multiplicity p (n/d)) ∧ p*d ∣ n
```

### `E31.Forced.blocked_forces`

[line 119](../../rows/val/Forced31.lean#L119) · printed

```lean
theorem blocked_forces {d : ℕ} (hd : Orbit.blocked d) :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧ Odd (multiplicity p (mn d)) ∧
      ∀ n : ℕ, 0 < n → d ∣ n → represented (mn n) →
        Odd (multiplicity p (n/d)) ∧ p*d ∣ n
```
