# ActualGao31

[Back to the index](../README.md)

Current source · `dedd9f477facf7493d8bef8cf6d1184d8aa2e621f242158fa55f6694e1f5cd9d`

17 source declarations · 14 axiom reports per check

## Producer checks

* [gao-q/ActualGao31.lean](../../gao-q/ActualGao31.lean) · latest for this path
  * [Log](../../gao-q/compile2.log) · 0 warnings
  * Receipt SHA256 `43d3908d7954028738129dd8e3ca604437bab69584480215addaecedbefca9af`
  * Object SHA256 `70f52b859b66efe603b0d2085654994a3cad1d4033bc402f1e2c19a95a62d39c`

## Direct imports

* [GaoRational31](GaoRational31.md)
* [SexticBridge31](SexticBridge31.md)
* [Box31](Box31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `ActualGao31.q`

[line 13](../../gao-q/ActualGao31.lean#L13)

```lean
def q : ArithmeticFunction ℝ := ↑(Q kind)
```

### `ActualGao31.doubled`

[line 14](../../gao-q/ActualGao31.lean#L14)

```lean
def doubled : ArithmeticFunction ℝ := ↑(Double kind)
```

### `ActualGao31.flipped`

[line 15](../../gao-q/ActualGao31.lean#L15)

```lean
def flipped (z : ℕ) : ArithmeticFunction ℝ := ↑(G kind z)
```

### `ActualGao31.signed_cast`

[line 17](../../gao-q/ActualGao31.lean#L17) · printed

```lean
theorem signed_cast : (↑(LocalOrders31.muSigned kind) : ArithmeticFunction ℝ) =
    invCoeff true
```

### `ActualGao31.doubled_at`

[line 20](../../gao-q/ActualGao31.lean#L20) · printed

```lean
theorem doubled_at (d : ℕ) : doubled (d^2) = invCoeff true d
```

### `ActualGao31.doubled_off`

[line 24](../../gao-q/ActualGao31.lean#L24) · printed

```lean
theorem doubled_off {m : ℕ} (h : ¬∃ d : ℕ, m = d^2) : doubled m = 0
```

### `ActualGao31.square_identity`

[line 30](../../gao-q/ActualGao31.lean#L30) · printed

```lean
theorem square_identity : q * invCoeff true = doubled
```

### `ActualGao31.square_factor`

[line 33](../../gao-q/ActualGao31.lean#L33) · printed

```lean
theorem square_factor : q = doubled * coeff true
```

### `ActualGao31.square_sum`

[line 36](../../gao-q/ActualGao31.lean#L36) · printed

```lean
theorem square_sum (n : ℕ) : q n = E31.Box.q (invCoeff true) (coeff true) n
```

### `ActualGao31.abs_eq`

[line 68](../../gao-q/ActualGao31.lean#L68) · printed

```lean
theorem abs_eq (n : ℕ) : |E31.Box.q (invCoeff true) (coeff true) n| =
    |invCoeff true n|
```

### `ActualGao31.flipped_at`

[line 73](../../gao-q/ActualGao31.lean#L73) · printed

```lean
theorem flipped_at (z n : ℕ) :
    flipped z n = (-1 : ℝ)^(count z n) * invCoeff true n
```

### `ActualGao31.correction`

[line 80](../../gao-q/ActualGao31.lean#L80) · printed

```lean
theorem correction {z : ℕ} (hz : 23 ≤ z) :
    flipped z * (↑(Den kind z) : ArithmeticFunction ℝ) =
      q * (↑(Num kind z) : ArithmeticFunction ℝ)
```

### `ActualGao31.turn31`

[line 92](../../gao-q/ActualGao31.lean#L92) · printed

```lean
theorem turn31 : kind 31 = .turn
```

### `ActualGao31.inert37`

[line 99](../../gao-q/ActualGao31.lean#L99) · printed

```lean
theorem inert37 : kind 37 = .inert
```

### `ActualGao31.examples`

[line 112](../../gao-q/ActualGao31.lean#L112) · printed

```lean
theorem examples (z : ℕ) :
    E31.Box.q (invCoeff true) (coeff true) 961 = 1 ∧ invCoeff true 961 = 1 ∧
    E31.Box.q (invCoeff true) (coeff true) 1369 = 1 ∧ invCoeff true 1369 = -1 ∧
    count z 961 = 0 ∧ count z 1369 = 0
```

### `ActualGao31.project`

[line 129](../../gao-q/ActualGao31.lean#L129) · printed

```lean
theorem project (z : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ s, invCoeff true n * w n) + (∑ n ∈ s, flipped z n * w n) =
      2 * (∑ n ∈ s with Even (count z n) ∧ 0 < count z n, invCoeff true n * w n) +
      2 * (∑ n ∈ s with count z n = 0, invCoeff true n * w n)
```

### `ActualGao31.no_profile`

[line 138](../../gao-q/ActualGao31.lean#L138) · printed

```lean
theorem no_profile :
    ¬∃ f : (ℕ → ℕ) → ℝ, ∀ n, invCoeff true n =
      f (fun z => count z n) * E31.Box.q (invCoeff true) (coeff true) n
```
