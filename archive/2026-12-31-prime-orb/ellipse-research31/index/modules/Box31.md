# Box31

[Back to the index](../README.md)

Current source · `bb90372cdf5a179833583cca361c52b2abf1fd36082463758dd489d308bbb3e9`

24 source declarations · 10 axiom reports per check

## Producer checks

* [harmonic/Box31.lean](../../harmonic/Box31.lean) · latest for this path
  * [Log](../../harmonic/Check-3.log) · 0 warnings
  * Receipt SHA256 `04b32f962863b6fd4d4e6b32fe011a9e4ad7a90680225639140aae365d7b9553`
  * Object SHA256 `05b7e56dcd01cf4982c1b595c8840cc63d995a5d136d2796ef9fc3218d4257d7`

## Direct imports

* `Mathlib.NumberTheory.ArithmeticFunction.Zeta`
* `Mathlib.Algebra.Ring.Periodic`
* `Mathlib.Data.Nat.Cast.Field`
* `Mathlib.Analysis.SpecialFunctions.Log.Basic`
* `Mathlib.Analysis.Complex.Basic`
* `Mathlib.Tactic.Linarith`
* `Mathlib.Tactic.Ring`
* `Mathlib.Tactic.FieldSimp`
* `Mathlib.Tactic.NormNum`
* `Mathlib.Tactic.Positivity`
* `Mathlib.Analysis.Real.Sqrt`
* `Mathlib.Algebra.BigOperators.Intervals`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Box.H`

[line 19](../../harmonic/Box31.lean#L19)

```lean
def H (f : ArithmeticFunction ℝ) (Y : ℕ) : ℝ := ∑ n ∈ Icc 1 Y, f n / n
```

### `E31.Box.ones`

[line 20](../../harmonic/Box31.lean#L20)

```lean
def ones : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else 1, by simp⟩
```

### `E31.Box.ones_val`

[line 22](../../harmonic/Box31.lean#L22)

```lean
theorem ones_val {n : ℕ} (h : 1 ≤ n) : ones n = 1
```

### `E31.Box.hyperbola`

[line 25](../../harmonic/Box31.lean#L25)

```lean
theorem hyperbola {M : Type*} [AddCommMonoid M] (D Y : ℕ) (w : ℕ → ℕ)
    (hw : ∀ i, 1 ≤ i → 1 ≤ w i) (F : ℕ × ℕ → M) :
    (∑ n ∈ Icc 1 Y, ∑ p ∈ (Icc 1 D ×ˢ Icc 1 Y) with w p.1 * p.2 = n, F p) =
    ∑ i ∈ Icc 1 D, ∑ j ∈ Icc 1 (Y / w i), F (i,j)
```

### `E31.Box.H_mul`

[line 43](../../harmonic/Box31.lean#L43) · printed

```lean
theorem H_mul (f g : ArithmeticFunction ℝ) (Y : ℕ) :
    H (f*g) Y = ∑ i ∈ Icc 1 Y, f i / i * H g (Y/i)
```

### `E31.Box.H_nonneg`

[line 73](../../harmonic/Box31.lean#L73)

```lean
theorem H_nonneg {f : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n) (Y : ℕ) : 0 ≤ H f Y
```

### `E31.Box.mul_nonneg_coeff`

[line 76](../../harmonic/Box31.lean#L76)

```lean
theorem mul_nonneg_coeff {f g : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ n, 0 ≤ g n) (n : ℕ) : 0 ≤ (f*g) n
```

### `E31.Box.H_mono`

[line 81](../../harmonic/Box31.lean#L81)

```lean
theorem H_mono {f : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n)
    {Y Z : ℕ} (h : Y ≤ Z) : H f Y ≤ H f Z
```

### `E31.Box.box`

[line 86](../../harmonic/Box31.lean#L86) · printed

```lean
theorem box {f g : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (D E : ℕ) (hE : 1 ≤ E) : H f D * H g E ≤ H (f*g) (D*E)
```

### `E31.Box.sandwich`

[line 97](../../harmonic/Box31.lean#L97) · printed

```lean
theorem sandwich {f g r : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n)
    {C : ℝ} (hg : ∀ Y, H g Y ≤ C * H r Y) (Y : ℕ) :
    H (f*g) Y ≤ C * H (f*r) Y
```

### `E31.Box.cube_box`

[line 105](../../harmonic/Box31.lean#L105) · printed

```lean
theorem cube_box {u m a : ArithmeticFunction ℝ} (hu : ∀ n, 0 ≤ u n)
    (hm : ∀ n, 0 ≤ m n) (hcube : ∀ n : ℕ, (u*u*u) n ≤ (m*m*a) n)
    (ha : ∀ Y, H a Y ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hmass : ∀ Y, H m Y ≤ C * H ones Y) {D : ℕ} (hD : 1 ≤ D) :
    H u D ^ 3 ≤ C ^ 2 * H (ones*ones) (D^3)
```

### `E31.Box.log_step`

[line 137](../../harmonic/Box31.lean#L137)

```lean
theorem log_step {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n + 1 : ℕ) : ℝ) ≤ log ((n+1 : ℕ) : ℝ) - log (n : ℝ)
```

### `E31.Box.H_ones`

[line 147](../../harmonic/Box31.lean#L147)

```lean
theorem H_ones {Y : ℕ} (hY : 1 ≤ Y) : H ones Y ≤ 1 + log Y
```

### `E31.Box.log_triangle`

[line 155](../../harmonic/Box31.lean#L155)

```lean
theorem log_triangle {A : ℝ} {Y : ℕ} (hY : 1 ≤ Y) (hA : log Y ≤ A) :
    (∑ n ∈ Icc 1 Y, (A - log n) / n) ≤ A + A * log Y - (log Y)^2 / 2
```

### `E31.Box.H_ones_sq`

[line 166](../../harmonic/Box31.lean#L166) · printed

```lean
theorem H_ones_sq {Y : ℕ} (hY : 1 ≤ Y) :
    H (ones*ones) Y ≤ 1 + 2*log Y + (log Y)^2/2
```

### `E31.Box.explicit_cube`

[line 187](../../harmonic/Box31.lean#L187) · printed

```lean
theorem explicit_cube {u m a : ArithmeticFunction ℝ} (hu : ∀ n, 0 ≤ u n)
    (hm : ∀ n, 0 ≤ m n) (hcube : ∀ n : ℕ, (u*u*u) n ≤ (m*m*a) n)
    (ha : ∀ Y, H a Y ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hmass : ∀ Y, H m Y ≤ C * H ones Y) {D : ℕ} (hD : 1 ≤ D) :
    H u D ^ 3 ≤ C ^ 2 * (1 + 6*log D + 9/2*(log D)^2)
```

### `E31.Box.q`

[line 202](../../harmonic/Box31.lean#L202)

```lean
def q (b a : ArithmeticFunction ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 n with d^2 ∣ n, b d * a (n / d^2)
```

### `E31.Box.W`

[line 205](../../harmonic/Box31.lean#L205)

```lean
def W (f : ℕ → ℝ) (h : ℤ → ℂ) (Y : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 Y, (f n : ℂ) * h n
```

### `E31.Box.W_q`

[line 208](../../harmonic/Box31.lean#L208) · printed

```lean
theorem W_q (b a : ArithmeticFunction ℝ) (h : ℤ → ℂ) (Y D : ℕ)
    (hD : Y < (D+1)^2) :
    W (q b a) h Y =
    ∑ d ∈ Icc 1 D, (b d : ℂ) * W a (fun k => h (((d^2 : ℕ) : ℤ)*k)) (Y/d^2)
```

### `E31.Box.PeriodicBound`

[line 251](../../harmonic/Box31.lean#L251)

```lean
def PeriodicBound (a : ArithmeticFunction ℝ) : Prop :=
  ∀ (c Y : ℕ), 0 < c → 1 ≤ Y → ∀ h : ℤ → ℂ, Function.Periodic h (c : ℤ) →
    (∀ k, ‖h k‖ ≤ 1) → ‖W a h Y‖ ≤ c * Real.sqrt Y
```

### `E31.Box.period_dilate`

[line 256](../../harmonic/Box31.lean#L256)

```lean
private theorem period_dilate (h : ℤ → ℂ) {c : ℕ} (hh : Function.Periodic h (c : ℤ)) (d : ℕ) :
    Function.Periodic (fun k : ℤ => h (d*k)) ((c / c.gcd d : ℕ) : ℤ)
```

### `E31.Box.W_q_reduced`

[line 268](../../harmonic/Box31.lean#L268) · printed

```lean
theorem W_q_reduced {a : ArithmeticFunction ℝ} (b : ArithmeticFunction ℝ)
    (hper : PeriodicBound a) {c Y D : ℕ} (hc : 0 < c)
    (hlo : D^2 ≤ Y) (hhi : Y < (D+1)^2) (h : ℤ → ℂ)
    (hh : Function.Periodic h (c : ℤ)) (hnorm : ∀ k, ‖h k‖ ≤ 1) :
    ‖W (q b a) h Y‖ ≤ c * Real.sqrt Y *
      ∑ d ∈ Icc 1 D, |b d| / (d * (c.gcd (d^2) : ℝ))
```

### `E31.Box.W_q_cube`

[line 299](../../harmonic/Box31.lean#L299) · printed

```lean
theorem W_q_cube {a b u m : ArithmeticFunction ℝ} (hu : ∀ n, u n = |b n|)
    (hm : ∀ n, 0 ≤ m n) (hcube : ∀ n : ℕ, (u*u*u) n ≤ (m*m*a) n)
    (ha : ∀ Y, H a Y ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hmass : ∀ Y, H m Y ≤ C * H ones Y) (hper : PeriodicBound a)
    {c Y D : ℕ} (hc : 0 < c) (hD : 1 ≤ D)
    (hlo : D^2 ≤ Y) (hhi : Y < (D+1)^2) (h : ℤ → ℂ)
    (hh : Function.Periodic h (c : ℤ)) (hnorm : ∀ k, ‖h k‖ ≤ 1) :
    ‖W (q b a) h Y‖ ^ 3 ≤ (c * Real.sqrt Y) ^ 3 *
      (C^2 * (1 + 6*log D + 9/2*(log D)^2))
```

### `E31.Box.mass_eps`

[line 323](../../harmonic/Box31.lean#L323) · printed

```lean
theorem mass_eps {ε : ArithmeticFunction ℝ} {C : ℝ} (he : ∀ Y, H ε Y ≤ C) (Y : ℕ) :
    H (ones * ε) Y ≤ C * H ones Y
```
