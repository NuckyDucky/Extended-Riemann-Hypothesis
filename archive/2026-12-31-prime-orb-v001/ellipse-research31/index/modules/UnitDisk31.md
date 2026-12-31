# UnitDisk31

[Back to the index](../README.md)

Current source · `bfc6c27fd5b3fe77ee869b4db787ea3690f51b5b538d3f16fb2b642c0a225331`

5 source declarations · 5 axiom reports per check

## Producer checks

* [review-session/growing/unified/UnitDisk31.lean](../../review-session/growing/unified/UnitDisk31.lean) · latest for this path
  * [Log](../../review-session/growing/unified/Disk1.log) · 0 warnings
  * Receipt SHA256 `914721613650bd025b97138696e1311c84b23041074bcddf6227a6620a709e2b`
  * Object SHA256 `71eca7322ee6c39e261f31e7cc8b3ae4c76adddf5c0c098a1c1354889d81bfb3`

## Direct imports

* [Unified31](Unified31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.UnitGrid31.real_part_growth`

[line 8](../../review-session/growing/unified/UnitDisk31.lean#L8) · printed

```lean
theorem real_part_growth :
    Tendsto (fun j : ℕ => 3*(upper j).re) atTop atTop
```

### `SuperZeta.UnitGrid31.slope_limit`

[line 18](../../review-session/growing/unified/UnitDisk31.lean#L18) · printed

```lean
theorem slope_limit :
    Tendsto (fun j : ℕ => (upper j).im / (upper j).re) atTop (𝓝 0)
```

### `SuperZeta.UnitGrid31.angle_limit`

[line 35](../../review-session/growing/unified/UnitDisk31.lean#L35) · printed

```lean
theorem angle_limit :
    Tendsto (fun j : ℕ => (upper j).arg) atTop (𝓝 0)
```

### `SuperZeta.UnitGrid31.modulus_limit`

[line 45](../../review-session/growing/unified/UnitDisk31.lean#L45) · printed

```lean
theorem modulus_limit :
    Tendsto (fun j : ℕ => ‖node 1 j‖) atTop (𝓝 1)
```

### `SuperZeta.UnitGrid31.H_local`

[line 50](../../review-session/growing/unified/UnitDisk31.lean#L50) · printed

```lean
theorem H_local {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ r : ℕ, ‖q‖ * ‖node 1 r‖ < 1 ∧ H =ᶠ[𝓝 q] G r
```
