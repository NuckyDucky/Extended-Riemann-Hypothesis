# PrimeRule31

[Back to the index](../README.md)

Current source · `b9c17d19c9067b5f80db790979c25efafe70d3fff2ba90479b66004f3cc934eb`

11 source declarations · 6 axiom reports per check

## Producer checks

* [rows/val/three/PrimeRule31.lean](../../rows/val/three/PrimeRule31.lean) · latest for this path
  * [Log](../../rows/val/three/Check1.log) · 0 warnings
  * Receipt SHA256 `b64b1267f66ba056fe8470aca2e0ec708a56a6d557dfe3ac7e30566713bd7715`
  * Object SHA256 `8c2fe4b3818c50beb29696841e4f18995f216326e012104008e4e63e02792d04`

## Direct imports

* [DirectDescent31](DirectDescent31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.DirectForcing.fact23`

[line 6](../../rows/val/three/PrimeRule31.lean#L6)

```lean
local instance fact23 : Fact (Nat.Prime 23) := ⟨by decide⟩
```

### `E31.DirectForcing.blocked_sign`

[line 8](../../rows/val/three/PrimeRule31.lean#L8)

```lean
theorem blocked_sign {d : ℕ} (hd : Orbit.blocked d) : epsilon (mn d) = -1
```

### `E31.DirectForcing.not_ramified`

[line 17](../../rows/val/three/PrimeRule31.lean#L17)

```lean
theorem not_ramified {d : ℕ} (h : ¬11 ∣ d) : ¬23 ∣ mn d
```

### `E31.DirectForcing.good_sign`

[line 25](../../rows/val/three/PrimeRule31.lean#L25) · printed

```lean
theorem good_sign {d : ℕ} (h : ¬11 ∣ d) (hb : ¬Orbit.blocked d) : epsilon (mn d) = 1
```

### `E31.DirectForcing.good_top`

[line 37](../../rows/val/three/PrimeRule31.lean#L37) · printed

```lean
theorem good_top {n : ℕ} (hn : 0 < n) (hr : represented (mn n)) : ¬Orbit.blocked n
```

### `E31.DirectForcing.unique_odd`

[line 42](../../rows/val/three/PrimeRule31.lean#L42)

```lean
private theorem unique_odd {p q d : ℕ} (hp : p.Prime) (hi : epsilon p = -1)
    (hq : q.Prime) (hd : 0 < d) (hr : represented (mn (d*q)))
    (ho : Odd (multiplicity p (mn d))) : p = q
```

### `E31.DirectForcing.prime_rule`

[line 50](../../rows/val/three/PrimeRule31.lean#L50) · printed

```lean
theorem prime_rule {d q : ℕ} (hd : 0 < d) (hq : q.Prime)
    (hr : represented (mn (d*q))) :
    Orbit.blocked d ↔ epsilon q = -1 ∧ q ∣ mn d
```

### `E31.DirectForcing.seven_negative`

[line 77](../../rows/val/three/PrimeRule31.lean#L77)

```lean
private theorem seven_negative : epsilon 7 = -1
```

### `E31.DirectForcing.no_three`

[line 81](../../rows/val/three/PrimeRule31.lean#L81) · printed

```lean
theorem no_three {n : ℕ} (hn : 0 < n) (hr : represented (mn n)) : ¬3 ∣ n
```

### `E31.DirectForcing.no_ten`

[line 106](../../rows/val/three/PrimeRule31.lean#L106) · printed

```lean
theorem no_ten {n : ℕ} (hn : 0 < n) (hr : represented (mn n)) : ¬10 ∣ n
```

### `E31.DirectForcing.full_exclusions`

[line 117](../../rows/val/three/PrimeRule31.lean#L117) · printed

```lean
theorem full_exclusions {n : ℕ} (hn : 0 < n)
    (h : ∃ x y : ℤ, x^2+x*y+6*y^2 = (2:ℤ)^n-1 ∨ 2*x^2+x*y+3*y^2 = (2:ℤ)^n-1) :
    ¬3 ∣ n ∧ ¬4 ∣ n ∧ ¬10 ∣ n ∧ ¬11 ∣ n ∧ ¬23 ∣ (2^n-1:ℕ)
```
