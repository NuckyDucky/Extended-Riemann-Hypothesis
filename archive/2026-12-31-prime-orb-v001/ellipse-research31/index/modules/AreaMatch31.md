# AreaMatch31

[Back to the index](../README.md)

Current source · `bc4b667c6732c6400398b0b53e023130e55d1a864eb06b8fdaefd00ea59c45ea`

16 source declarations · 16 axiom reports per check

## Producer checks

* [tools/area-match/AreaMatch31.lean](../../tools/area-match/AreaMatch31.lean) · latest for this path
  * [Log](../../tools/area-match/Check4.log) · 0 warnings
  * Receipt SHA256 `035aede9a38ede3dea4ea594e4c8ed167b4d66355c3a5c11a14e38bdf449eafe`
  * Object SHA256 `48bed0fde5e9af36d3d9862c7f46a4461f3abc6267c9b2e7cb08a05c90aa36f7`

## Direct imports

* [TiltRead31](TiltRead31.md)
* `WindingPrice`
* `FrobeniusConjugacy`
* `Discriminant23ContourWindow`
* `Discriminant23FactorialSplitMask`
* `DedekindDiscriminant23NormForms`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.AreaMatch.first`

[line 20](../../tools/area-match/AreaMatch31.lean#L20) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
theorem first (i : Bool) (p : Nat.Primes) :
    Λ i p.val = coeff i p.val * Real.log p.val
```

### `E31.AreaMatch.identity_count`

[line 24](../../tools/area-match/AreaMatch31.lean#L24) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
theorem identity_count (p : Nat.Primes) :
    Real.sqrt (negArea (-2) p.val) / 6 = Real.log p.val * ((reps A p.val : ℝ) / 4)
```

### `E31.AreaMatch.turn_count`

[line 29](../../tools/area-match/AreaMatch31.lean#L29) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
theorem turn_count (p : Nat.Primes) :
    Real.sqrt (negArea 1 p.val) / 6 = Real.log p.val * ((reps B p.val : ℝ) / 4)
```

### `E31.AreaMatch.away`

[line 35](../../tools/area-match/AreaMatch31.lean#L35) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
theorem away (p : Nat.Primes) (hp : 23 < p.val) :
    (¬ (p.val:ℤ) ∣ 2) ∧ (¬ (p.val:ℤ) ∣ 23)
```

### `E31.AreaMatch.other_count`

[line 45](../../tools/area-match/AreaMatch31.lean#L45) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
theorem other_count (p : Nat.Primes) (hp : 23 < p.val) :
    (reps B p.val : ℝ) =
      if ∃ a b : ℤ, (p.val:ℤ) = 2*a^2+a*b+3*b^2 then 2 else 0
```

### `E31.AreaMatch.turn_weight`

[line 64](../../tools/area-match/AreaMatch31.lean#L64) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
theorem turn_weight (p : Nat.Primes) (hp : 23 < p.val) :
    derivedAverage K₀ p = dLog p * ((reps B p.val : ℝ) / 4)
```

### `E31.AreaMatch.turn_pair`

[line 74](../../tools/area-match/AreaMatch31.lean#L74) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
theorem turn_pair {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 6)
    (hD : Nat.card (commutator G) = 3) :
    ∃ u x : G, x ∈ commutator G ∧ x ≠ 1 ∧
      ∀ y ∈ commutator G, y ≠ 1 → y = x ∨ y = u*x*u⁻¹
```

### `E31.AreaMatch.local_one_turn`

[line 124](../../tools/area-match/AreaMatch31.lean#L124) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
theorem local_one_turn : ∃ x : S K₀, derivedAverage K₀ = primeWeight x.val
```

### `E31.AreaMatch.fixed_turn`

[line 146](../../tools/area-match/AreaMatch31.lean#L146) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
theorem fixed_turn : ∃ x : S K₀, ∀ p : Nat.Primes, 23 < p.val →
    primeWeight x.val p = ((p.val:ℝ)-1) / p.val^2 * (Real.sqrt (negArea 1 p.val) / 6) ∧
    primeWeight x.val p = dLog p * ((reps B p.val : ℝ) / 4)
```

### `E31.AreaMatch.residue_root`

[line 161](../../tools/area-match/AreaMatch31.lean#L161) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
local notation "F23" => (discriminant23QuadraticSubfield : Type)
theorem residue_root {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 F23) = 1 ↔
      ∃ r : ZMod p, r ^ 2 - r + 6 = 0
```

### `E31.AreaMatch.quadratic_split`

[line 213](../../tools/area-match/AreaMatch31.lean#L213) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
local notation "F23" => (discriminant23QuadraticSubfield : Type)
theorem quadratic_split (p : Nat.Primes) (hp : 23 < p.val) :
    rationalPrimeSplitsCompletely F23 p.val ↔ ¬ Inert (p.val:ℤ)
```

### `E31.AreaMatch.quadratic_count`

[line 235](../../tools/area-match/AreaMatch31.lean#L235) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
local notation "F23" => (discriminant23QuadraticSubfield : Type)
theorem quadratic_count (p : Nat.Primes) (hp : 23 < p.val) :
    coeff false p.val =
      if rationalPrimeSplitsCompletely F23 p.val then 2 else 0
```

### `E31.AreaMatch.combined_weight`

[line 255](../../tools/area-match/AreaMatch31.lean#L255) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
local notation "F23" => (discriminant23QuadraticSubfield : Type)
theorem combined_weight (p : Nat.Primes) (hp : 23 < p.val) :
    primeWeight (1 : Gal(K₀/ℚ)) p + 2 * derivedAverage K₀ p =
      dLog p * (coeff false p.val / 2)
```

### `E31.AreaMatch.identity_weight`

[line 273](../../tools/area-match/AreaMatch31.lean#L273) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
local notation "F23" => (discriminant23QuadraticSubfield : Type)
theorem identity_weight (p : Nat.Primes) (hp : 23 < p.val) :
    primeWeight (1 : Gal(K₀/ℚ)) p = dLog p * ((reps A p.val : ℝ) / 4)
```

### `E31.AreaMatch.identity_area`

[line 280](../../tools/area-match/AreaMatch31.lean#L280) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
local notation "F23" => (discriminant23QuadraticSubfield : Type)
theorem identity_area (p : Nat.Primes) (hp : 23 < p.val) :
    primeWeight (1 : Gal(K₀/ℚ)) p =
      ((p.val:ℝ)-1) / p.val^2 * (Real.sqrt (negArea (-2) p.val) / 6)
```

### `E31.AreaMatch.all_tilts`

[line 286](../../tools/area-match/AreaMatch31.lean#L286) · printed

```lean
local notation "K₀" => Discriminant23GaloisField
local notation "F23" => (discriminant23QuadraticSubfield : Type)
theorem all_tilts : ∃ x : S K₀, ∀ p : Nat.Primes, 23 < p.val → ∀ θ : ℝ,
    ((p.val:ℝ)-1) / p.val^2 * Real.sqrt (negArea θ p.val) =
      2*|1-θ| * primeWeight (1 : Gal(K₀/ℚ)) p + 2*|2+θ| * primeWeight x.val p
```
