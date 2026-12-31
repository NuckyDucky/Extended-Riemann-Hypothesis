# PowerRead31

[Back to the index](../README.md)

Current source · `3110a4213ce5a9843010855fd4cc3b57f7efccda729fe88301426bdec7f7b465`

15 source declarations · 13 axiom reports per check

## Producer checks

* [tools/area-powers/PowerRead31.lean](../../tools/area-powers/PowerRead31.lean) · latest for this path
  * [Log](../../tools/area-powers/Check2.log) · 0 warnings
  * Receipt SHA256 `5166513e55777226422d045cc9c5718ce697ead9945be8bcd83e6dab3000e516`
  * Object SHA256 `379806986fcb7a723b6c005bfec0efc57abde30b7a5e962e19ce56aa10bfc27f`

## Direct imports

* [TiltRead31](TiltRead31.md)
* `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.PairedArea.S`

[line 7](../../tools/area-powers/PowerRead31.lean#L7)

```lean
def S (p : ℕ) : ℝ :=
  if p=23 then 0 else (hits (power (byCylinder p) 1) (true,0) : ℝ) * Real.log p / 6
```

### `E31.PairedArea.R`

[line 10](../../tools/area-powers/PowerRead31.lean#L10)

```lean
def R (θ : ℝ) (p j : ℕ) := Real.sqrt (negArea θ (p^j))
```

### `E31.PairedArea.six_table`

[line 12](../../tools/area-powers/PowerRead31.lean#L12) · printed

```lean
theorem six_table : ∀ g : G,
    hits (power g 3) e = hits (power g 1) e + 2*hits (power g 1) (false,1) ∧
    hits (power g 2) e = hits (power g 1) e + 3*hits (power g 1) (true,0) ∧
    hits (power g 6) e = 6 ∧
    hits (power g 1) e + 2*hits (power g 1) (false,1) + 3*hits (power g 1) (true,0) = 6
```

### `E31.PairedArea.I_hits`

[line 20](../../tools/area-powers/PowerRead31.lean#L20) · printed

```lean
theorem I_hits {p : ℕ} (hp : p.Prime) (h : p ≠ 23) (k : ℕ) :
    I (p^(k+1)) = (hits (power (byCylinder p) (k+1)) e:ℝ)*Real.log p/6
```

### `E31.PairedArea.T_hits`

[line 24](../../tools/area-powers/PowerRead31.lean#L24) · printed

```lean
theorem T_hits {p : ℕ} (hp : p.Prime) (h : p ≠ 23) (k : ℕ) :
    T (p^(k+1)) = (hits (power (byCylinder p) (k+1)) (false,1):ℝ)*Real.log p/6
```

### `E31.PairedArea.I_powers`

[line 29](../../tools/area-powers/PowerRead31.lean#L29) · printed

```lean
theorem I_powers {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    I (p^3)-I p = 2*T p ∧ I (p^2)-I p = 3*S p ∧ I (p^6) = Real.log p ∧
    3*S p = Real.log p - I p - 2*T p
```

### `E31.PairedArea.T_powers`

[line 45](../../tools/area-powers/PowerRead31.lean#L45) · printed

```lean
theorem T_powers {p : ℕ} (hp : p.Prime) :
    T (p^2) = T p ∧ T (p^3) = 0 ∧ T (p^6) = 0
```

### `E31.PairedArea.reader`

[line 52](../../tools/area-powers/PowerRead31.lean#L52) · printed

```lean
theorem reader (θ : ℝ) (hl : -2 ≤ θ) (hu : θ ≤ 1) (p j : ℕ) :
    R θ p j = 2*(1-θ)*I (p^j) + 2*(2+θ)*T (p^j)
```

### `E31.PairedArea.power_gaps`

[line 57](../../tools/area-powers/PowerRead31.lean#L57) · printed

```lean
theorem power_gaps {p : ℕ} (hp : p.Prime) (h : p ≠ 23)
    (θ : ℝ) (hl : -2 ≤ θ) (hu : θ ≤ 1) :
    R θ p 1 - R θ p 3 = 6*θ*T p ∧
    R θ p 2 - R θ p 1 = 6*(1-θ)*S p ∧
    R θ p 6 = 2*(1-θ)*Real.log p
```

### `E31.PairedArea.recover_three`

[line 67](../../tools/area-powers/PowerRead31.lean#L67) · printed

```lean
theorem recover_three {p : ℕ} (hp : p.Prime) (h : p ≠ 23)
    (θ : ℝ) (hl : -2 ≤ θ) (hu : θ < 1) (hne : θ ≠ 0) :
    let t := (R θ p 1 - R θ p 3)/(6*θ)
    let s := (R θ p 2 - R θ p 1)/(6*(1-θ))
    t = T p ∧ s = S p ∧ Real.log p - 2*t - 3*s = I p
```

### `E31.PairedArea.ramified_reader`

[line 79](../../tools/area-powers/PowerRead31.lean#L79) · printed

```lean
theorem ramified_reader (θ : ℝ) (j : ℕ) :
    R θ 23 (j+1) = |1-θ| * Real.log 23 ∧
    I (23^(j+1)) = Real.log 23 / 2 ∧ T (23^(j+1)) = 0 ∧ S 23 = 0
```

### `E31.PairedArea.fixed_cos_bounds`

[line 88](../../tools/area-powers/PowerRead31.lean#L88) · printed

```lean
theorem fixed_cos_bounds {θ : ℝ} (hθ : θ = Real.cos θ) : 0 < θ ∧ θ < 1
```

### `E31.PairedArea.fixed_cos_three`

[line 101](../../tools/area-powers/PowerRead31.lean#L101) · printed

```lean
theorem fixed_cos_three {p : ℕ} (hp : p.Prime) (h : p ≠ 23)
    {θ : ℝ} (hθ : θ = Real.cos θ) :
    let t := (R θ p 1 - R θ p 3)/(6*θ)
    let s := (R θ p 2 - R θ p 1)/(6*(1-θ))
    t = T p ∧ s = S p ∧ Real.log p - 2*t - 3*s = I p
```

### `E31.PairedArea.weighted_summands`

[line 109](../../tools/area-powers/PowerRead31.lean#L109) · printed

```lean
theorem weighted_summands {p : ℕ} (hp : p.Prime) (h : p ≠ 23)
    (θ : ℝ) (hl : -2 ≤ θ) (hu : θ < 1) (hne : θ ≠ 0) :
    let w := ((p:ℝ)-1)/(p:ℝ)^2
    let t := (R θ p 1 - R θ p 3)/(6*θ)
    let s := (R θ p 2 - R θ p 1)/(6*(1-θ))
    w*t = w*T p ∧ w*s = w*S p ∧ w*(Real.log p - 2*t - 3*s) = w*I p
```

### `E31.PairedArea.fixed_mask`

[line 118](../../tools/area-powers/PowerRead31.lean#L118) · printed

```lean
theorem fixed_mask (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 23)
    (θ : ℝ) (hl : -2 ≤ θ) (hu : θ < 1) (hne : θ ≠ 0) (w : ℕ → ℝ) :
    let t := fun p => (R θ p 1 - R θ p 3)/(6*θ)
    let s := fun p => (R θ p 2 - R θ p 1)/(6*(1-θ))
    (∑ p ∈ P, w p*t p) = ∑ p ∈ P, w p*T p ∧
    (∑ p ∈ P, w p*s p) = ∑ p ∈ P, w p*S p ∧
    (∑ p ∈ P, w p*(Real.log p - 2*t p - 3*s p)) = ∑ p ∈ P, w p*I p
```
