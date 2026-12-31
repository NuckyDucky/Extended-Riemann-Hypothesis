# GaoRational31

[Back to the index](../README.md)

Archived source revision · `9dec1d61b9ea3e9943fdd04e32eecd71525c57586e1aa349827f9a3ac9026f62`

16 source declarations · 8 axiom reports per check

## Producer checks

* Original path `gao-rational/GaoRational31.lean` · archived bytes at `C:\Users\nucky\ERH-Local\work\lean-research-engine\.data\projects\source\9d\9dec1d61b9ea3e9943fdd04e32eecd71525c57586e1aa349827f9a3ac9026f62` · archived version
  * [Log](../../gao-rational/compile2.log) · 3 warnings
  * Receipt SHA256 `6db6a43a7036f4a5d4733c915dc256bfdd7c326296247db82efe402eca43a1af`
  * Object SHA256 `7e9d0ef14c2c38c676341dc4547e6dbe43d9c15013e44d17c7c60efbff38d4b0`

## Direct imports

* [LocalOrders31](LocalOrders31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `GaoRational31.Q`

line 11

```lean
variable (k : ℕ → Kind) (z : ℕ)
def Q : AF := euler (fun p => sq (k p) X)
```

### `GaoRational31.G`

line 12

```lean
variable (k : ℕ → Kind) (z : ℕ)
def G : AF := euler (fun p => flip (p ≤ z) (k p) X)
```

### `GaoRational31.Num`

line 13

```lean
variable (k : ℕ → Kind) (z : ℕ)
def Num : AF := euler (fun p => num (p ≤ z) (k p) X)
```

### `GaoRational31.Den`

line 14

```lean
variable (k : ℕ → Kind) (z : ℕ)
def Den : AF := euler (fun p => den (p ≤ z) (k p) X)
```

### `GaoRational31.Double`

line 15

```lean
variable (k : ℕ → Kind) (z : ℕ)
def Double : AF := euler (fun p => expand 2 (by decide) (GaoParity31.inv (k p) X))
```

### `GaoRational31.count`

line 16

```lean
variable (k : ℕ → Kind) (z : ℕ)
def count (n : ℕ) := (n.primeFactors.filter fun p => z < p ∧ n.factorization p = 1).card
```

### `GaoRational31.Q_zero`

line 18

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem Q_zero (p : ℕ) : coeff 0 (sq (k p) (X : PowerSeries ℤ)) = 1
```

### `GaoRational31.B_zero`

line 21

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem B_zero (p : ℕ) : coeff 0 (GaoParity31.inv (k p) (X : PowerSeries ℤ)) = 1
```

### `GaoRational31.square_identity`

line 24 · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem square_identity : Q k * muSigned k = Double k
```

### `GaoRational31.double_square`

line 33 · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem double_square (d : ℕ) : Double k (d^2) = muSigned k d
```

### `GaoRational31.double_support`

line 46 · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem double_support (n : ℕ) (h : Double k n ≠ 0) : ∃ d : ℕ, n = d^2
```

### `GaoRational31.abs_local`

line 68 · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem abs_local (a : Kind) (e : ℕ) :
    |coeff e (sq a (X : PowerSeries ℤ))| =
    |coeff e (GaoParity31.inv a (X : PowerSeries ℤ))|
```

### `GaoRational31.abs_Q`

line 74 · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem abs_Q (n : ℕ) : |Q k n| = |muSigned k n|
```

### `GaoRational31.flip_coeff`

line 88 · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem flip_coeff (p e : ℕ) :
    coeff e (flip (p ≤ z) (k p) (X : PowerSeries ℤ)) =
    (-1 : ℤ)^(if z < p ∧ e = 1 then 1 else 0 : ℕ) *
      coeff e (GaoParity31.inv (k p) X)
```

### `GaoRational31.flip_identity`

line 98 · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem flip_identity (n : ℕ) :
    G k z n = (-1 : ℤ)^(count z n) * muSigned k n
```

### `GaoRational31.correction`

line 111 · printed

```lean
variable (k : ℕ → Kind) (z : ℕ)
theorem correction (ram : ∀ p, k p = .ramified → p ≤ z) :
    G k z * Den k z = Q k * Num k z
```
