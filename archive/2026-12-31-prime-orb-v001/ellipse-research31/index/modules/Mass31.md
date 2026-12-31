# Mass31

[Back to the index](../README.md)

Current source · `5989ef3d0f425848ad31e778df53a5ddf09bb2cc6cbabcf0e0f04dbfe48dfc57`

12 source declarations · 11 axiom reports per check

## Producer checks

* [mass/Mass31.lean](../../mass/Mass31.lean) · latest for this path
  * [Log](../../mass/Check2.log) · 0 warnings
  * Receipt SHA256 `0ac3a0a517a781cb3aede547df2bb9056527522a172ade80eaadff42a79e2f9a`
  * Object SHA256 `50b836e7120af7527689eaaebb92b42b3b1d3b413f14d274f8cc1c743c0d5446`

## Direct imports

* `EllipseInverse`
* [Eps31](Eps31.md)
* [Box31](Box31.md)
* `Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Mass.prime23`

[line 10](../../mass/Mass31.lean#L10)

```lean
local instance prime23 : Fact (Nat.Prime 23) := ⟨by decide⟩
```

### `E31.Mass.reciprocity`

[line 14](../../mass/Mass31.lean#L14) · printed

```lean
theorem reciprocity {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) :
    legendreSym p (-23) = legendreSym 23 p
```

### `E31.Mass.inert_iff`

[line 24](../../mass/Mass31.lean#L24) · printed

```lean
theorem inert_iff (p : ℕ) [NeZero p] :
    Inert (p : ℤ) ↔ ¬ IsSquare ((-23 : ℤ) : ZMod p)
```

### `E31.Mass.prime_value`

[line 37](../../mass/Mass31.lean#L37) · printed

```lean
theorem prime_value {p : ℕ} (hp : p.Prime) :
    coeff false p = 1 + epsilon p
```

### `E31.Mass.determinant_eq`

[line 82](../../mass/Mass31.lean#L82) · printed

```lean
theorem determinant_eq {p : ℕ} (hp : p.Prime) : determinant p = epsilon p
```

### `E31.Mass.mass_step`

[line 85](../../mass/Mass31.lean#L85) · printed

```lean
theorem mass_step {p : ℕ} (hp : p.Prime) (j : ℕ) :
    coeff false (p^(j+1)) = coeff false (p^j) + epsilon (p^(j+1))
```

### `E31.Mass.prime_power`

[line 94](../../mass/Mass31.lean#L94) · printed

```lean
theorem prime_power {p : ℕ} (hp : p.Prime) (j : ℕ) :
    coeff false (p^j) = ∑ i ∈ Finset.range (j+1), epsilon (p^i)
```

### `E31.Mass.identity`

[line 100](../../mass/Mass31.lean#L100) · printed

```lean
theorem identity : coeff false = ones * epsilon
```

### `E31.Mass.harmonic_bound`

[line 117](../../mass/Mass31.lean#L117) · printed

```lean
theorem harmonic_bound (Y : ℕ) :
    H (coeff false) Y ≤ (5401/2520) * H ones Y
```

### `E31.Mass.count`

[line 122](../../mass/Mass31.lean#L122) · printed

```lean
theorem count {n : ℕ} (hn : n ≠ 0) :
    coeff false n = ((reps A n : ℝ) + 2 * (reps B n : ℝ)) / 2
```

### `E31.Mass.nonneg`

[line 127](../../mass/Mass31.lean#L127) · printed

```lean
theorem nonneg (n : ℕ) : 0 ≤ coeff false n
```

### `E31.Mass.inverse_square`

[line 134](../../mass/Mass31.lean#L134) · printed

```lean
theorem inverse_square (c : Bool) {p : ℕ} (hp : p.Prime) :
    invCoeff c (p^2) = epsilon p
```
