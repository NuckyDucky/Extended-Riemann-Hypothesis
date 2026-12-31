# Lost31

[Back to the index](../README.md)

Current source · `affd2a36679c7d0866b6b918dd861e9be0b82910be4b749b2d0f41d18e39632b`

12 source declarations · 7 axiom reports per check

## Producer checks

* [review-session/growing/lost/Lost31.lean](../../review-session/growing/lost/Lost31.lean) · latest for this path
  * [Log](../../review-session/growing/lost/Check1.log) · 0 warnings
  * Receipt SHA256 `65df3a9874b4a5991edc9bd5582f9bc01dca8250c687d5a40bc7a75e2a607f06`
  * Object SHA256 `c2c527619bdd616a0bebfa23013b2bc5df9bdc83614a03d3ff39640771d665b6`

## Direct imports

* [Measurement31](Measurement31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.UnitGrid31.spiral`

[line 9](../../review-session/growing/lost/Lost31.lean#L9)

```lean
def spiral (z : ℂ) := (Complex.exp (-2 * Complex.I * Complex.log z))⁻¹
```

### `SuperZeta.UnitGrid31.genuine`

[line 11](../../review-session/growing/lost/Lost31.lean#L11)

```lean
def genuine (q : ℂ) : Prop :=
  let z := Radial31.decode ‖q‖
  0 ≤ z.re ∧ 0 < z.im ∧ Complex.cos z ^ 2 - z ^ 2 = 0 ∧ q = spiral z
```

### `SuperZeta.UnitGrid31.spiral_upper`

[line 15](../../review-session/growing/lost/Lost31.lean#L15) · printed

```lean
theorem spiral_upper (j : ℕ) : spiral (upper j) = site j
```

### `SuperZeta.UnitGrid31.radial_site`

[line 18](../../review-session/growing/lost/Lost31.lean#L18) · printed

```lean
theorem radial_site (j : ℕ) : Radial31.decode ‖site j‖ = upper j
```

### `SuperZeta.UnitGrid31.upper_cosine`

[line 21](../../review-session/growing/lost/Lost31.lean#L21) · printed

```lean
theorem upper_cosine (j : ℕ) : Complex.cos (upper j) ^ 2 - upper j ^ 2 = 0
```

### `SuperZeta.UnitGrid31.genuine_iff`

[line 26](../../review-session/growing/lost/Lost31.lean#L26) · printed

```lean
theorem genuine_iff (q : ℂ) : genuine q ↔ ∃ j, q = site j
```

### `SuperZeta.UnitGrid31.false_twin`

[line 43](../../review-session/growing/lost/Lost31.lean#L43) · printed

```lean
theorem false_twin (j : ℕ) :
    Radial31.decode ‖-site j‖ = upper j ∧ ¬ genuine (-site j)
```

### `SuperZeta.UnitGrid31.zeroFromLine`

[line 54](../../review-session/growing/lost/Lost31.lean#L54)

```lean
def zeroFromLine (D : ℂ → ℂ) : ℂ := -D 0 / (D 1 - D 0)
```

### `SuperZeta.UnitGrid31.hiddenSite`

[line 56](../../review-session/growing/lost/Lost31.lean#L56)

```lean
def hiddenSite (Y : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  zeroFromLine (estimatedFilter Y a b c d)
```

### `SuperZeta.UnitGrid31.hiddenRoot`

[line 59](../../review-session/growing/lost/Lost31.lean#L59)

```lean
def hiddenRoot (Y : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  Radial31.decode ‖hiddenSite Y a b c d‖
```

### `SuperZeta.UnitGrid31.line_zero_iff`

[line 62](../../review-session/growing/lost/Lost31.lean#L62) · printed

```lean
theorem line_zero_iff {A : ℂ → ℂ} {α β : ℂ} (hA : ∀ q, A q = α + β*q)
    (hβ : β ≠ 0) (q : ℂ) : zeroFromLine A = q ↔ A q = 0
```

### `SuperZeta.UnitGrid31.missing_recovery`

[line 72](../../review-session/growing/lost/Lost31.lean#L72) · printed

```lean
theorem missing_recovery {Y A B : ℂ → ℂ} {α β : ℂ} (hA : ∀ q, A q = α + β*q)
    (hβ : β ≠ 0) (hb : AnalyticOnNhd ℂ B (ball 0 1)) (hy : through Y A B)
    {i k j l n m : ℕ} {a b c d : ℝ}
    (hi : Annulus i a) (hk : Annulus k b) (hs : Sole A i k j)
    (hl : Annulus l c) (hn : Annulus n d) (ht : Sole A l n m) (hne : j ≠ m) :
    (genuine (hiddenSite Y a b c d) ↔ ∃ t, A (site t) = 0) ∧
    ∀ t, A (site t) = 0 → hiddenSite Y a b c d = site t ∧ hiddenRoot Y a b c d = upper t
```
