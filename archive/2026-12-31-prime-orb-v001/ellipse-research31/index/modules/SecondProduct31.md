# SecondProduct31

[Back to the index](../README.md)

Current source · `12e4500a4778b67be1f9e19187eb84cbd7ad89b32b68880cac0b67aaebc6b1f7`

16 source declarations · 13 axiom reports per check

## Producer checks

* [tools/area-product/SecondProduct31.lean](../../tools/area-product/SecondProduct31.lean) · latest for this path
  * [Log](../../tools/area-product/Check1.log) · 9 warnings
  * Receipt SHA256 `ff3451ac1aee28477dbd73947c1e95cf19d0523f195d34688453bdaec064bb6a`
  * Object SHA256 `986e1bb8fd9b18cf67596a7c59e046c8c5dcd66c7f987ba30608260356d811bd`

## Direct imports

* [RowClosure31](RowClosure31.md)
* `Mathlib.Data.Nat.Factorization.PrimePow`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.PairedArea.logDer`

[line 8](../../tools/area-product/SecondProduct31.lean#L8)

```lean
def logDer (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n * Real.log n, by simp⟩
```

### `E31.PairedArea.logDer_apply`

[line 11](../../tools/area-product/SecondProduct31.lean#L11)

```lean
theorem logDer_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    logDer f n = f n * Real.log n
```

### `E31.PairedArea.logDer_product`

[line 14](../../tools/area-product/SecondProduct31.lean#L14) · printed

```lean
theorem logDer_product (f g : ArithmeticFunction ℝ) :
    logDer (f*g) = logDer f * g + f * logDer g
```

### `E31.PairedArea.logDer_second`

[line 27](../../tools/area-product/SecondProduct31.lean#L27) · printed

```lean
theorem logDer_second (u f : ArithmeticFunction ℝ) (h : u*f=1) :
    u * logDer (logDer f) = logDer (u * logDer f) + (u * logDer f)^2
```

### `E31.PairedArea.logRow`

[line 36](../../tools/area-product/SecondProduct31.lean#L36)

```lean
def logRow (b : Bool) : ArithmeticFunction ℝ := invCoeff b * logDer (coeff b)
```

### `E31.PairedArea.logRow_apply`

[line 38](../../tools/area-product/SecondProduct31.lean#L38) · printed

```lean
theorem logRow_apply (b : Bool) (n : ℕ) : logRow b n = Λ b n
```

### `E31.PairedArea.second_row`

[line 42](../../tools/area-product/SecondProduct31.lean#L42) · printed

```lean
theorem second_row (b : Bool) (n : ℕ) :
    (∑ z ∈ n.divisorsAntidiagonal,
      invCoeff b z.1 * coeff b z.2 * (Real.log z.2)^2) =
      Real.log n * Λ b n + (logRow b ^ 2) n
```

### `E31.PairedArea.second_tilt`

[line 55](../../tools/area-product/SecondProduct31.lean#L55) · printed

```lean
theorem second_tilt (θ : ℝ) (n : ℕ) :
    M θ n 2 = Real.log n * delta θ n + (logRow false ^ 2) n - θ*(logRow true ^ 2) n
```

### `E31.PairedArea.second_product`

[line 63](../../tools/area-product/SecondProduct31.lean#L63) · printed

```lean
theorem second_product (n : ℕ) :
    M 1 n 2 = Real.log n * delta 1 n +
      ((logRow false - logRow true)*(logRow false + logRow true)) n
```

### `E31.PairedArea.logRow_diff`

[line 72](../../tools/area-product/SecondProduct31.lean#L72) · printed

```lean
theorem logRow_diff (n : ℕ) : (logRow false - logRow true) n = delta 1 n
```

### `E31.PairedArea.logRow_plus`

[line 76](../../tools/area-product/SecondProduct31.lean#L76) · printed

```lean
theorem logRow_plus (n : ℕ) : (logRow false + logRow true) n = delta (-1) n
```

### `E31.PairedArea.second_nonneg`

[line 80](../../tools/area-product/SecondProduct31.lean#L80) · printed

```lean
theorem second_nonneg (n : ℕ) : 0 ≤ M 1 n 2
```

### `E31.PairedArea.delta_support`

[line 91](../../tools/area-product/SecondProduct31.lean#L91) · printed

```lean
theorem delta_support (θ : ℝ) {n : ℕ} (h : ¬ IsPrimePow n) : delta θ n = 0
```

### `E31.PairedArea.cube_factor`

[line 97](../../tools/area-product/SecondProduct31.lean#L97) · printed

```lean
theorem cube_factor {n d r : ℕ} (h : ¬ IsPrimePow n) (hd : IsPrimePow d)
    (hr : IsPrimePow r) (he : d*r = n^3) : ∃ t : ℕ, d = t^3
```

### `E31.PairedArea.second_cube_away_all`

[line 116](../../tools/area-product/SecondProduct31.lean#L116) · printed

```lean
theorem second_cube_away_all {n : ℕ} (h : ¬ IsPrimePow n) : M 1 (n^3) 2 = 0
```

### `E31.PairedArea.second_cube_away`

[line 127](../../tools/area-product/SecondProduct31.lean#L127) · printed

```lean
theorem second_cube_away {n : ℕ} (_hn : 1 < n) (h : ¬ IsPrimePow n) :
    M 1 (n^3) 2 = 0
```
