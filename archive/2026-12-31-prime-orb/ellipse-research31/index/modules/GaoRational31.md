# GaoRational31

[Back to the index](../README.md)

Current source · `83ce7cb45d8c31adb7d95bb5132f8b6e895bc3dcaa7a37d34246b02110173de0`

19 source declarations · 11 axiom reports per check

## Producer checks

* [gao-rational/GaoRational31.lean](../../gao-rational/GaoRational31.lean) · latest for this path
  * [Log](../../gao-rational/compile3.log) · 0 warnings
  * Receipt SHA256 `d7a32dfedc79df0c121857bb742c281fc35484386c9f4ba028d66e2a61119a14`
  * Object SHA256 `9c915c51239270aaa00da856489cb35fe289c325be299ff49356b32ddd7e4971`

## Direct imports

* [LocalOrders31](LocalOrders31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `GaoRational31.Q`

[line 11](../../gao-rational/GaoRational31.lean#L11)

```lean
variable (k : ℕ → Kind) (z : ℕ)
def Q : AF := euler (fun p => sq (k p) X)
```

### `GaoRational31.G`

[line 12](../../gao-rational/GaoRational31.lean#L12)

```lean
variable (k : ℕ → Kind) (z : ℕ)
def G : AF := euler (fun p => flip (p ≤ z) (k p) X)
```

### `GaoRational31.Num`

[line 13](../../gao-rational/GaoRational31.lean#L13)

```lean
variable (k : ℕ → Kind) (z : ℕ)
def Num : AF := euler (fun p => num (p ≤ z) (k p) X)
```

### `GaoRational31.Den`

[line 14](../../gao-rational/GaoRational31.lean#L14)

```lean
variable (k : ℕ → Kind) (z : ℕ)
def Den : AF := euler (fun p => den (p ≤ z) (k p) X)
```

### `GaoRational31.Double`

[line 15](../../gao-rational/GaoRational31.lean#L15)

```lean
variable (k : ℕ → Kind) (z : ℕ)
def Double : AF := euler (fun p => expand 2 (by decide) (GaoParity31.inv (k p) X))
```

### `GaoRational31.count`

[line 16](../../gao-rational/GaoRational31.lean#L16)

```lean
variable (k : ℕ → Kind) (z : ℕ)
def count (n : ℕ) := (n.primeFactors.filter fun p => z < p ∧ n.factorization p = 1).card
```

### `GaoRational31.Q_zero`

[line 18](../../gao-rational/GaoRational31.lean#L18)

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem Q_zero (p : ℕ) : coeff 0 (sq (k p) (X : PowerSeries ℤ)) = 1
```

### `GaoRational31.B_zero`

[line 21](../../gao-rational/GaoRational31.lean#L21)

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem B_zero (p : ℕ) : coeff 0 (GaoParity31.inv (k p) (X : PowerSeries ℤ)) = 1
```

### `GaoRational31.square_identity`

[line 24](../../gao-rational/GaoRational31.lean#L24) · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem square_identity : Q k * muSigned k = Double k
```

### `GaoRational31.double_square`

[line 33](../../gao-rational/GaoRational31.lean#L33) · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem double_square (d : ℕ) : Double k (d^2) = muSigned k d
```

### `GaoRational31.double_support`

[line 46](../../gao-rational/GaoRational31.lean#L46) · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem double_support (n : ℕ) (h : Double k n ≠ 0) : ∃ d : ℕ, n = d^2
```

### `GaoRational31.abs_local`

[line 68](../../gao-rational/GaoRational31.lean#L68) · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem abs_local (a : Kind) (e : ℕ) :
    |coeff e (sq a (X : PowerSeries ℤ))| =
    |coeff e (GaoParity31.inv a (X : PowerSeries ℤ))|
```

### `GaoRational31.abs_Q`

[line 74](../../gao-rational/GaoRational31.lean#L74) · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem abs_Q (n : ℕ) : |Q k n| = |muSigned k n|
```

### `GaoRational31.flip_coeff`

[line 88](../../gao-rational/GaoRational31.lean#L88) · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem flip_coeff (p e : ℕ) :
    coeff e (flip (p ≤ z) (k p) (X : PowerSeries ℤ)) =
    (-1 : ℤ)^(if z < p ∧ e = 1 then 1 else 0 : ℕ) *
      coeff e (GaoParity31.inv (k p) X)
```

### `GaoRational31.flip_identity`

[line 98](../../gao-rational/GaoRational31.lean#L98) · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem flip_identity (n : ℕ) :
    G k z n = (-1 : ℤ)^(count z n) * muSigned k n
```

### `GaoRational31.correction`

[line 111](../../gao-rational/GaoRational31.lean#L111) · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem correction (ram : ∀ p, k p = .ramified → p ≤ z) :
    G k z * Den k z = Q k * Num k z
```

### `GaoRational31.rational_row`

[line 134](../../gao-rational/GaoRational31.lean#L134) · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem rational_row (n : ℕ) :
    (if Even (count z n) ∧ 0 < count z n then 2 * muSigned k n else 0) =
      muSigned k n + G k z n - (if count z n = 0 then 2 * muSigned k n else 0)
```

### `GaoRational31.square_sample`

[line 143](../../gao-rational/GaoRational31.lean#L143) · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem square_sample {p : ℕ} (hp : p.Prime) :
    (k p = .turn → Q k (p^2) = 1 ∧ muSigned k (p^2) = 1) ∧
    (k p = .inert → Q k (p^2) = 1 ∧ muSigned k (p^2) = -1)
```

### `GaoRational31.count_square`

[line 151](../../gao-rational/GaoRational31.lean#L151) · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem count_square {p : ℕ} (hp : p.Prime) : count z (p^2) = 0
```
