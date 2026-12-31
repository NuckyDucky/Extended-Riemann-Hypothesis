# TiltRead31

[Back to the index](../README.md)

Current source · `97186eb6c4d37ef0b967ef3defbaa0e25714772743275c8798ec477fd90cf395`

18 source declarations · 14 axiom reports per check

## Producer checks

* [tools/area-lean/TiltRead31.lean](../../tools/area-lean/TiltRead31.lean) · latest for this path
  * [Log](../../tools/area-lean/TiltRead31-2.log) · 0 warnings
  * Receipt SHA256 `6851a1c7f8f7af370bd19f57c386c362eef7575db8744018ed152ae727a6ccf4`
  * Object SHA256 `dc465e45a0f64f3f64a01a23c4d5151a905e40169cc3be52f32256be1d28ac58`

## Direct imports

* [DivisorPair31](DivisorPair31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.PairedArea.I`

[line 8](../../tools/area-lean/TiltRead31.lean#L8)

```lean
def I (n : ℕ) : ℝ := (Λ false n + 2 * Λ true n)/6
```

### `E31.PairedArea.T`

[line 9](../../tools/area-lean/TiltRead31.lean#L9)

```lean
def T (n : ℕ) : ℝ := (Λ false n - Λ true n)/6
```

### `E31.PairedArea.negArea`

[line 13](../../tools/area-lean/TiltRead31.lean#L13)

```lean
def negArea (θ : ℝ) (n : ℕ) : ℝ :=
  -(FieldTarget.Spire.Second.loop (triangle θ n) 2).snd.snd.imI / 2
```

### `E31.PairedArea.det_all`

[line 16](../../tools/area-lean/TiltRead31.lean#L16) · printed

```lean
theorem det_all (θ : ℝ) (n : ℕ) : det θ n = -(delta θ n)^2
```

### `E31.PairedArea.negArea_eq`

[line 22](../../tools/area-lean/TiltRead31.lean#L22) · printed

```lean
theorem negArea_eq (θ : ℝ) (n : ℕ) : negArea θ n = (delta θ n)^2
```

### `E31.PairedArea.delta_nonneg`

[line 26](../../tools/area-lean/TiltRead31.lean#L26) · printed

```lean
theorem delta_nonneg (θ : ℝ) (hl : -2 ≤ θ) (hu : θ ≤ 1) (n : ℕ) : 0 ≤ delta θ n
```

### `E31.PairedArea.tilt_read`

[line 46](../../tools/area-lean/TiltRead31.lean#L46) · printed

```lean
theorem tilt_read (θ : ℝ) (hl : -2 ≤ θ) (hu : θ ≤ 1) (n : ℕ) :
    Real.sqrt (negArea θ n) = Λ false n - θ * Λ true n
```

### `E31.PairedArea.I_read`

[line 51](../../tools/area-lean/TiltRead31.lean#L51) · printed

```lean
theorem I_read (n : ℕ) : Real.sqrt (negArea (-2) n)/6 = I n
```

### `E31.PairedArea.T_read`

[line 56](../../tools/area-lean/TiltRead31.lean#L56) · printed

```lean
theorem T_read (n : ℕ) : Real.sqrt (negArea 1 n)/6 = T n
```

### `E31.PairedArea.field_read`

[line 61](../../tools/area-lean/TiltRead31.lean#L61) · printed

```lean
theorem field_read {p : ℕ} (hp : p.Prime) (k : ℕ) :
    I (p^(k+1)) = (fieldCoefficient p (k+1):ℝ)*Real.log p / 6
```

### `E31.PairedArea.turn_read`

[line 66](../../tools/area-lean/TiltRead31.lean#L66) · printed

```lean
theorem turn_read {p : ℕ} (hp : p.Prime) (k : ℕ) :
    T (p^(k+1)) = if coeff true p = -1 ∧ ¬3 ∣ k+1 then Real.log p / 2 else 0
```

### `E31.PairedArea.disjoint_rows`

[line 72](../../tools/area-lean/TiltRead31.lean#L72) · printed

```lean
theorem disjoint_rows (n : ℕ) : I n = 0 ∨ T n = 0
```

### `E31.PairedArea.linear_rows`

[line 81](../../tools/area-lean/TiltRead31.lean#L81) · printed

```lean
theorem linear_rows (θ : ℝ) (n : ℕ) :
    delta θ n = 2*(1-θ)*I n + 2*(2+θ)*T n
```

### `E31.PairedArea.absolute_read`

[line 87](../../tools/area-lean/TiltRead31.lean#L87) · printed

```lean
theorem absolute_read (θ : ℝ) (n : ℕ) :
    Real.sqrt (negArea θ n) = 2*|1-θ| * I n + 2*|2+θ| * T n
```

### `E31.PairedArea.finite_read`

[line 98](../../tools/area-lean/TiltRead31.lean#L98) · printed

```lean
theorem finite_read (θ : ℝ) (P : Finset ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ P, w n * (Real.sqrt (negArea θ n) : ℂ)) =
      (2*|1-θ|:ℝ) * (∑ n ∈ P, w n * (I n:ℂ)) +
      (2*|2+θ|:ℝ) * (∑ n ∈ P, w n * (T n:ℂ))
```

### `E31.PairedArea.mixture`

[line 108](../../tools/area-lean/TiltRead31.lean#L108)

```lean
def mixture (θ : ℝ) := 2*(1-θ)^2/(3*(2+θ^2))
```

### `E31.PairedArea.mixture_range`

[line 110](../../tools/area-lean/TiltRead31.lean#L110) · printed

```lean
theorem mixture_range (θ : ℝ) : 0 ≤ mixture θ ∧ mixture θ ≤ 1
```

### `E31.PairedArea.normalized_area`

[line 117](../../tools/area-lean/TiltRead31.lean#L117) · printed

```lean
theorem normalized_area (θ : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    negArea θ (p^(k+1)) / (6*(2+θ^2)*Real.log p) =
      (1-mixture θ)*T (p^(k+1)) + mixture θ*I (p^(k+1)) -
      (if p=23 then mixture θ/4*Real.log p else 0)
```
