# Annulus31

[Back to the index](../README.md)

Current source · `8173441bf88b15a46608fac428568ff6901ce2c2082b40f5a124591613374c51`

5 source declarations · 4 axiom reports per check

## Producer checks

* [review-session/growing/mean/Annulus31.lean](../../review-session/growing/mean/Annulus31.lean) · latest for this path
  * [Log](../../review-session/growing/mean/Ann1.log) · 0 warnings
  * Receipt SHA256 `82657b33e73e88b71fa413c9b94e53fa067d230f9427aa21ffd820b72faa978a`
  * Object SHA256 `ec5900982daea019958851623d591b9cf60bad5f3fd5f9628498242efe183ab8`

## Direct imports

* [DiskSeries31](DiskSeries31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.UnitGrid31.Annulus`

[line 7](../../review-session/growing/mean/Annulus31.lean#L7)

```lean
def Annulus (r : ℕ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ (∀ j < r, 1 < ρ * ‖node 1 j‖) ∧ ρ * ‖node 1 r‖ < 1
```

### `SuperZeta.UnitGrid31.modulus_order`

[line 10](../../review-session/growing/mean/Annulus31.lean#L10) · printed

```lean
theorem modulus_order : StrictAnti (fun j : ℕ => ‖node 1 j‖)
```

### `SuperZeta.UnitGrid31.annulus_exists`

[line 16](../../review-session/growing/mean/Annulus31.lean#L16) · printed

```lean
theorem annulus_exists (r : ℕ) : ∃ ρ : ℝ, Annulus r ρ
```

### `SuperZeta.UnitGrid31.G_coherent`

[line 32](../../review-session/growing/mean/Annulus31.lean#L32) · printed

```lean
theorem G_coherent {r s : ℕ} (hrs : r ≤ s) {q : ℂ} (hq : ‖q‖ * ‖node 1 r‖ < 1) :
    G s q = G r q
```

### `SuperZeta.UnitGrid31.annulus_order`

[line 41](../../review-session/growing/mean/Annulus31.lean#L41) · printed

```lean
theorem annulus_order {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    ρ < σ
```
