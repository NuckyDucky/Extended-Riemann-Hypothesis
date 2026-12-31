# ActualGao31

[Back to the index](../README.md)

Archived source revision · `1e8e8016bf669f51cef232786b1422c5b7ac6e13ad9c2cd067f1d939e33e3730`

15 source declarations · 11 axiom reports per check

## Producer checks

* Original path `gao-q/ActualGao31.lean` · archived bytes at `C:\Users\nucky\ERH-Local\work\lean-research-engine\.data\projects\source\1e\1e8e8016bf669f51cef232786b1422c5b7ac6e13ad9c2cd067f1d939e33e3730` · archived version
  * [Log](../../gao-q/compile1.log) · 3 warnings
  * Receipt SHA256 `a8b0d2e9980d6b16f4dcc527938f5e4467d223c08d64de610cd8d97f9933878e`
  * Object SHA256 `d27f843a0e5f4812b95de3a02a8aab98741af596c28a95ef1c33b00f66c06b70`

## Direct imports

* [GaoRational31](GaoRational31.md)
* [SexticBridge31](SexticBridge31.md)
* [Box31](Box31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `ActualGao31.q`

line 13

```lean
def q : ArithmeticFunction ℝ := ↑(Q kind)
```

### `ActualGao31.doubled`

line 14

```lean
def doubled : ArithmeticFunction ℝ := ↑(Double kind)
```

### `ActualGao31.flipped`

line 15

```lean
def flipped (z : ℕ) : ArithmeticFunction ℝ := ↑(G kind z)
```

### `ActualGao31.signed_cast`

line 17

```lean
theorem signed_cast : (↑(LocalOrders31.muSigned kind) : ArithmeticFunction ℝ) =
    invCoeff true
```

### `ActualGao31.doubled_at`

line 20 · printed

```lean
theorem doubled_at (d : ℕ) : doubled (d^2) = invCoeff true d
```

### `ActualGao31.doubled_off`

line 24 · printed

```lean
theorem doubled_off {m : ℕ} (h : ¬∃ d : ℕ, m = d^2) : doubled m = 0
```

### `ActualGao31.square_identity`

line 30 · printed

```lean
theorem square_identity : q * invCoeff true = doubled
```

### `ActualGao31.square_factor`

line 33 · printed

```lean
theorem square_factor : q = doubled * coeff true
```

### `ActualGao31.square_sum`

line 36 · printed

```lean
theorem square_sum (n : ℕ) : q n = E31.Box.q (invCoeff true) (coeff true) n
```

### `ActualGao31.abs_eq`

line 68 · printed

```lean
theorem abs_eq (n : ℕ) : |E31.Box.q (invCoeff true) (coeff true) n| =
    |invCoeff true n|
```

### `ActualGao31.flipped_at`

line 73 · printed

```lean
theorem flipped_at (z n : ℕ) :
    flipped z n = (-1 : ℝ)^(count z n) * invCoeff true n
```

### `ActualGao31.correction`

line 80 · printed

```lean
theorem correction {z : ℕ} (hz : 23 ≤ z) :
    flipped z * (↑(Den kind z) : ArithmeticFunction ℝ) =
      q * (↑(Num kind z) : ArithmeticFunction ℝ)
```

### `ActualGao31.turn31`

line 92 · printed

```lean
theorem turn31 : kind 31 = .turn
```

### `ActualGao31.inert37`

line 99 · printed

```lean
theorem inert37 : kind 37 = .inert
```

### `ActualGao31.examples`

line 112 · printed

```lean
theorem examples (z : ℕ) :
    E31.Box.q (invCoeff true) (coeff true) 961 = 1 ∧ invCoeff true 961 = 1 ∧
    E31.Box.q (invCoeff true) (coeff true) 1369 = 1 ∧ invCoeff true 1369 = -1 ∧
    count z 961 = 0 ∧ count z 1369 = 0
```
