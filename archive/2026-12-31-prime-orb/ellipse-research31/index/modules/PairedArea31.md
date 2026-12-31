# PairedArea31

[Back to the index](../README.md)

Current source · `3e2b33c8ed3de47c978ec2ae38381f1d9f23b6720bf054ebc15a7229440b1fab`

23 source declarations · 17 axiom reports per check

## Producer checks

* [tools/area-lean/PairedArea31.lean](../../tools/area-lean/PairedArea31.lean) · latest for this path
  * [Log](../../tools/area-lean/PairedArea31-2.log) · 10 warnings
  * Receipt SHA256 `733ac33cb2d1b92c26ce47871a9ac90ed3f7271ca2f091a0a1a993e5ad86d2a1`
  * Object SHA256 `6a6b776c49e2e025aed615742c05b51c95f30d8e606b426397d434fdae2529e5`

## Direct imports

* `EllipseInverse30`
* `PaintPath`
* `Mathlib.Data.Nat.Factorization.Induction`
* `Mathlib.Data.Nat.Cast.Field`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.PairedArea.c`

[line 12](../../tools/area-lean/PairedArea31.lean#L12)

```lean
def c (θ : ℝ) (d r : ℕ) : ℝ :=
  invCoeff false d * coeff false r - θ * (invCoeff true d * coeff true r)
```

### `E31.PairedArea.M`

[line 15](../../tools/area-lean/PairedArea31.lean#L15)

```lean
def M (θ : ℝ) (n k : ℕ) : ℝ :=
  ∑ z ∈ n.divisorsAntidiagonal, c θ z.1 z.2 * (Real.log z.2)^k
```

### `E31.PairedArea.Λ`

[line 18](../../tools/area-lean/PairedArea31.lean#L18)

```lean
def Λ (i : Bool) (n : ℕ) := weighted (invCoeff i) (coeff i) n
```

### `E31.PairedArea.delta`

[line 19](../../tools/area-lean/PairedArea31.lean#L19)

```lean
def delta (θ : ℝ) (n : ℕ) := Λ false n - θ * Λ true n
```

### `E31.PairedArea.det`

[line 20](../../tools/area-lean/PairedArea31.lean#L20)

```lean
def det (θ : ℝ) (n : ℕ) := M θ n 0 * M θ n 2 - (M θ n 1)^2
```

### `E31.PairedArea.zeroth`

[line 22](../../tools/area-lean/PairedArea31.lean#L22) · printed

```lean
theorem zeroth (θ : ℝ) (n : ℕ) :
    M θ n 0 = (1-θ) * (1 : ArithmeticFunction ℝ) n
```

### `E31.PairedArea.zero_paired`

[line 29](../../tools/area-lean/PairedArea31.lean#L29) · printed

```lean
theorem zero_paired (n : ℕ) : M 1 n 0 = 0
```

### `E31.PairedArea.first`

[line 31](../../tools/area-lean/PairedArea31.lean#L31) · printed

```lean
theorem first (θ : ℝ) (n : ℕ) : M θ n 1 = delta θ n
```

### `E31.PairedArea.paired_first`

[line 35](../../tools/area-lean/PairedArea31.lean#L35) · printed

```lean
theorem paired_first (n : ℕ) : M 1 n 1 = Λ false n - Λ true n
```

### `E31.PairedArea.det_away`

[line 38](../../tools/area-lean/PairedArea31.lean#L38) · printed

```lean
theorem det_away (θ : ℝ) {n : ℕ} (hn : n ≠ 1) :
    det θ n = -(delta θ n)^2
```

### `E31.PairedArea.paired`

[line 42](../../tools/area-lean/PairedArea31.lean#L42) · printed

```lean
theorem paired (n : ℕ) : det 1 n = -(Λ false n - Λ true n)^2
```

### `E31.PairedArea.coprime_zero`

[line 45](../../tools/area-lean/PairedArea31.lean#L45) · printed

```lean
theorem coprime_zero (θ : ℝ) {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b) :
    delta θ (a*b) = 0
```

### `E31.PairedArea.away_powers`

[line 52](../../tools/area-lean/PairedArea31.lean#L52) · printed

```lean
theorem away_powers (θ : ℝ) {n : ℕ} (hn : 1 < n) (h : ¬IsPrimePow n) :
    delta θ n = 0 ∧ det θ n = 0
```

### `E31.PairedArea.at_23`

[line 62](../../tools/area-lean/PairedArea31.lean#L62) · printed

```lean
theorem at_23 (θ : ℝ) (k : ℕ) :
    delta θ (23^(k+1)) = (1-θ)*Real.log 23
```

### `E31.PairedArea.power_delta`

[line 68](../../tools/area-lean/PairedArea31.lean#L68) · printed

```lean
theorem power_delta {p : ℕ} (hp : p.Prime) (k : ℕ) :
    delta 1 (p^(k+1)) =
      if coeff true p = -1 ∧ ¬3 ∣ k+1 then 3 * Real.log p else 0
```

### `E31.PairedArea.power_det`

[line 85](../../tools/area-lean/PairedArea31.lean#L85) · printed

```lean
theorem power_det {p : ℕ} (hp : p.Prime) (k : ℕ) :
    det 1 (p^(k+1)) =
    if coeff true p = -1 ∧ ¬3 ∣ k+1 then -9 * (Real.log p)^2 else 0
```

### `E31.PairedArea.corrected`

[line 91](../../tools/area-lean/PairedArea31.lean#L91) · printed

```lean
theorem corrected (p : ℕ) (hp : p.Prime) (k : ℕ) :
    M 1 (p^(k+1)) 1 =
      3/2 * (FieldTarget.CylinderThesis.Ellipse.corrected B p k : ℝ) * Real.log p
```

### `E31.PairedArea.hit_reading`

[line 99](../../tools/area-lean/PairedArea31.lean#L99) · printed

```lean
theorem hit_reading {p : ℕ} (hp : p.Prime) (h : p ≠ 23) (k : ℕ) :
    M 1 (p^(k+1)) 1 = (hits (power (byCylinder p) (k+1)) (false,1) : ℝ) * Real.log p
```

### `E31.PairedArea.first_nonneg`

[line 109](../../tools/area-lean/PairedArea31.lean#L109) · printed

```lean
theorem first_nonneg (n : ℕ) : 0 ≤ M 1 n 1
```

### `E31.PairedArea.recover`

[line 122](../../tools/area-lean/PairedArea31.lean#L122) · printed

```lean
theorem recover (n : ℕ) : Real.sqrt (-det 1 n) = M 1 n 1
```

### `E31.PairedArea.triangle`

[line 126](../../tools/area-lean/PairedArea31.lean#L126)

```lean
def triangle (θ : ℝ) (n : ℕ) : FieldTarget.Spire.Second.Path
  | 0 => (0,0)
  | 1 => (M θ n 0, M θ n 1)
  | _+2 => (M θ n 1, M θ n 2)
```

### `E31.PairedArea.quaternion`

[line 131](../../tools/area-lean/PairedArea31.lean#L131) · printed

```lean
theorem quaternion (θ : ℝ) (n : ℕ) :
    (FieldTarget.Spire.Second.loop (triangle θ n) 2).snd.snd.imI = 2 * det θ n
```

### `E31.PairedArea.quaternion_recover`

[line 137](../../tools/area-lean/PairedArea31.lean#L137) · printed

```lean
theorem quaternion_recover (n : ℕ) :
    Real.sqrt (-(FieldTarget.Spire.Second.loop (triangle 1 n) 2).snd.snd.imI / 2)
      = Λ false n - Λ true n
```
