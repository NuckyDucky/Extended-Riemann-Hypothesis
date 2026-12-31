# DivisorPair31

[Back to the index](../README.md)

Current source · `f4e434206261d49959b331efd021df2a9007f4eba7b3f0725083650a9723f8aa`

13 source declarations · 13 axiom reports per check

## Producer checks

* [tools/area-lean/DivisorPair31.lean](../../tools/area-lean/DivisorPair31.lean) · latest for this path
  * [Log](../../tools/area-lean/DivisorPair31-3.log) · 3 warnings
  * Receipt SHA256 `5c8a56ed72ef19c5d8adcd889f9536bb209a7d61c674b8adb672f521f18896f0`
  * Object SHA256 `6da020cce4ef8db76d9e5f36d07cf0d84db5f12d7c13de66c489da2c91f02482`

## Direct imports

* [PairedArea31](PairedArea31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.PairedArea.split_triangle`

[line 7](../../tools/area-lean/DivisorPair31.lean#L7) · printed

```lean
theorem split_triangle (s : Finset ℕ) (F : ℕ → ℕ → ℝ) (hz : ∀ i, F i i = 0) :
    (∑ i ∈ s, ∑ j ∈ s, F i j) =
      ∑ i ∈ s, ∑ j ∈ s with i < j, (F i j + F j i)
```

### `E31.PairedArea.finite_area`

[line 25](../../tools/area-lean/DivisorPair31.lean#L25) · printed

```lean
theorem finite_area (s : Finset ℕ) (w x : ℕ → ℝ) :
    (∑ i ∈ s, w i) * (∑ i ∈ s, w i * x i ^ 2) - (∑ i ∈ s, w i * x i)^2 =
      ∑ i ∈ s, ∑ j ∈ s with i < j, w i * w j * (x j - x i)^2
```

### `E31.PairedArea.by_divisors`

[line 39](../../tools/area-lean/DivisorPair31.lean#L39) · printed

```lean
theorem by_divisors (θ : ℝ) (n k : ℕ) :
    M θ n k = ∑ d ∈ n.divisors, c θ d (n/d) * (Real.log (n/d : ℕ))^k
```

### `E31.PairedArea.pair_formula`

[line 43](../../tools/area-lean/DivisorPair31.lean#L43) · printed

```lean
theorem pair_formula (θ : ℝ) (n : ℕ) :
    det θ n =
      ∑ d ∈ n.divisors, ∑ e ∈ n.divisors with d < e,
        c θ d (n/d) * c θ e (n/e) * (Real.log ((d : ℝ)/e))^2
```

### `E31.PairedArea.tilt_scalar`

[line 74](../../tools/area-lean/DivisorPair31.lean#L74) · printed

```lean
theorem tilt_scalar (θ m a : ℝ)
    (h : (m=2 ∧ a=2) ∨ (m=0 ∧ a=0) ∨ (m=2 ∧ a= -1)) :
    (m-θ*a)^2 = (2+θ^2)*m + (θ^2-4*θ)*a
```

### `E31.PairedArea.tilt_regular`

[line 79](../../tools/area-lean/DivisorPair31.lean#L79) · printed

```lean
theorem tilt_regular (θ : ℝ) {p : ℕ} (hp : p.Prime) (h : p ≠ 23) (k : ℕ) :
    (delta θ (p^(k+1)))^2 =
    ((2+θ^2)*Λ false (p^(k+1)) + (θ^2-4*θ)*Λ true (p^(k+1))) * Real.log p
```

### `E31.PairedArea.tilt_det`

[line 88](../../tools/area-lean/DivisorPair31.lean#L88) · printed

```lean
theorem tilt_det (θ : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    det θ (p^(k+1)) =
    -((2+θ^2)*Λ false (p^(k+1)) + (θ^2-4*θ)*Λ true (p^(k+1))) * Real.log p +
    (if p=23 then (1-θ)^2*(Real.log p)^2 else 0)
```

### `E31.PairedArea.det_pairs`

[line 102](../../tools/area-lean/DivisorPair31.lean#L102) · printed

```lean
theorem det_pairs (n : ℕ) :
    (∑ d ∈ n.divisors, ∑ e ∈ n.divisors with d < e,
        c 1 d (n/d) * c 1 e (n/e) * (Real.log ((d : ℝ)/e))^2) =
      -(Λ false n - Λ true n)^2
```

### `E31.PairedArea.tilt_interpolation`

[line 112](../../tools/area-lean/DivisorPair31.lean#L112) · printed

```lean
theorem tilt_interpolation (θ : ℝ) (n : ℕ) :
    det θ n = ((1-θ)^2/9)*det 4 n + ((4*θ-θ^2)/3)*det 1 n
```

### `E31.PairedArea.complementary`

[line 125](../../tools/area-lean/DivisorPair31.lean#L125) · printed

```lean
theorem complementary (n : ℕ) : det (-2) n + 4 * det 1 n = det 4 n
```

### `E31.PairedArea.recover_rows`

[line 129](../../tools/area-lean/DivisorPair31.lean#L129) · printed

```lean
theorem recover_rows {p : ℕ} (hp : p.Prime) (k : ℕ) :
    let R := if p=23 then 9*(Real.log p)^2 else 0
    18 * Λ false (p^(k+1)) * Real.log p = -det 4 (p^(k+1)) + R ∧
    18 * Λ true (p^(k+1)) * Real.log p = -det 4 (p^(k+1)) + 6 * det 1 (p^(k+1)) + R
```

### `E31.PairedArea.tilt_basis`

[line 140](../../tools/area-lean/DivisorPair31.lean#L140) · printed

```lean
theorem tilt_basis (θ : ℝ) (n : ℕ) :
    det θ n = ((1-θ)^2/9)*det (-2) n + ((2+θ)^2/9)*det 1 n
```

### `E31.PairedArea.disjoint_area`

[line 145](../../tools/area-lean/DivisorPair31.lean#L145) · printed

```lean
theorem disjoint_area (n : ℕ) : det (-2) n * det 1 n = 0
```
