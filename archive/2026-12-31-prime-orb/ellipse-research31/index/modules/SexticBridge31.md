# SexticBridge31

[Back to the index](../README.md)

Current source · `98897211ccbbfd1c682e74c3d0d5355de0717a66226ac6d4efce1925db197e80`

15 source declarations · 10 axiom reports per check

## Producer checks

* [gao-link/SexticBridge31.lean](../../gao-link/SexticBridge31.lean) · latest for this path
  * [Log](../../gao-link/compile2.log) · 0 warnings
  * Receipt SHA256 `d4638be25cab488b20a7335b55237ce134c91ef716a2157a430fd94e48778006`
  * Object SHA256 `0be2b691faebd19472f0265b2a04f38bcac4a598aa895da1546a0372c2ff85bf`

## Direct imports

* [LocalOrders31](LocalOrders31.md)
* `EllipseInverse30`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SexticBridge31.kind`

[line 13](../../gao-link/SexticBridge31.lean#L13)

```lean
def kind (p : ℕ) : Kind :=
  if p = 23 then .ramified else
  if coeff false p = 0 then .inert else
  if coeff true p = 2 then .principal else .turn
```

### `SexticBridge31.val`

[line 18](../../gao-link/SexticBridge31.lean#L18)

```lean
def val (c : Bool) (k : Kind) : ℤ :=
  match k with
  | .ramified => 1
  | .principal => 2
  | .inert => 0
  | .turn => if c then -1 else 2
```

### `SexticBridge31.prime_entry`

[line 25](../../gao-link/SexticBridge31.lean#L25) · printed

```lean
theorem prime_entry (c : Bool) {p : ℕ} (hp : p.Prime) :
    coeff c p = (val c (kind p) : ℝ)
```

### `SexticBridge31.poly`

[line 41](../../gao-link/SexticBridge31.lean#L41)

```lean
def poly (c : Bool) (k : Kind) : PowerSeries ℤ :=
  if c then GaoParity31.inv k PowerSeries.X else massInv k PowerSeries.X
```

### `SexticBridge31.poly_zero`

[line 44](../../gao-link/SexticBridge31.lean#L44)

```lean
theorem poly_zero (c : Bool) (k : Kind) : PowerSeries.coeff 0 (poly c k) = 1
```

### `SexticBridge31.poly_formula`

[line 48](../../gao-link/SexticBridge31.lean#L48) · printed

```lean
theorem poly_formula (c : Bool) (k : Kind) :
    poly c k = 1 - PowerSeries.C (val c k) * PowerSeries.X +
      PowerSeries.C (val false k - 1) * PowerSeries.X^2
```

### `SexticBridge31.entry`

[line 53](../../gao-link/SexticBridge31.lean#L53) · printed

```lean
theorem entry (c : Bool) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ((PowerSeries.coeff j (poly c (kind p)) : ℤ) : ℝ) = localInv c p j
```

### `SexticBridge31.inverse_identity`

[line 61](../../gao-link/SexticBridge31.lean#L61) · printed

```lean
theorem inverse_identity (c : Bool) :
    (↑(euler (fun p => poly c (kind p))) : ArithmeticFunction ℝ) = invCoeff c
```

### `SexticBridge31.inverse_product`

[line 71](../../gao-link/SexticBridge31.lean#L71) · printed

```lean
theorem inverse_product :
    (↑(sexticU kind) : ArithmeticFunction ℝ) = invCoeff false * invCoeff true ^ 2
```

### `SexticBridge31.actual_inverse`

[line 77](../../gao-link/SexticBridge31.lean#L77) · printed

```lean
theorem actual_inverse :
    (↑(sexticU kind) : ArithmeticFunction ℝ) * (coeff false * coeff true ^ 2) = 1
```

### `SexticBridge31.actual_denominator`

[line 85](../../gao-link/SexticBridge31.lean#L85) · printed

```lean
theorem actual_denominator :
    (↑(sexticH kind) : ArithmeticFunction ℝ) = coeff false * coeff true ^ 2
```

### `SexticBridge31.delayed`

[line 97](../../gao-link/SexticBridge31.lean#L97)

```lean
def delayed (r : ℕ) : ArithmeticFunction ℝ :=
  (invCoeff false * invCoeff true^2) * (1 - coeff false * coeff true^2)^r
```

### `SexticBridge31.delayed_int`

[line 100](../../gao-link/SexticBridge31.lean#L100) · printed

```lean
theorem delayed_int (r : ℕ) :
    delayed r = (↑(sexticU kind * (1-sexticH kind)^r) : ArithmeticFunction ℝ)
```

### `SexticBridge31.delayed_support`

[line 116](../../gao-link/SexticBridge31.lean#L116) · printed

```lean
theorem delayed_support (r n : ℕ) (hn : delayed r n ≠ 0) :
    r ≤ weight (fun p => degree (kind p)) n ∧
      ∀ p, degree (kind p) ∣ n.factorization p
```

### `SexticBridge31.delayed_sign`

[line 125](../../gao-link/SexticBridge31.lean#L125) · printed

```lean
theorem delayed_sign (r n : ℕ) :
    0 ≤ (-1 : ℝ)^(r+2) * delayed (r+2) n
```
