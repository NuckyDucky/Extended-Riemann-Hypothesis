# Cumulative31

[Back to the index](../README.md)

Current source · `9de9a303e4b31c612624e9d387d5617879deb6fc19cc4b65e2a6e61f5ec8a228`

6 source declarations · 5 axiom reports per check

## Producer checks

* [review-session/growing/mean/Cumulative31.lean](../../review-session/growing/mean/Cumulative31.lean) · latest for this path
  * [Log](../../review-session/growing/mean/Cum2.log) · 0 warnings
  * Receipt SHA256 `2ab98788965cdfc7e0cb5f8e241f8c3c1cf2f24b7463dc741b9d756cedea118b`
  * Object SHA256 `8e22434518d7ffc578dc9bf79db40c22026f52679c60de351280e21ec0947546`

## Direct imports

* [Annulus31](Annulus31.md)
* [CircleMean31](CircleMean31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.UnitGrid31.polePiece`

[line 8](../../review-session/growing/mean/Cumulative31.lean#L8)

```lean
def polePiece (j : ℕ) (q : ℂ) := amplitude j / (1-q*node 1 j)
```

### `SuperZeta.UnitGrid31.mean_G`

[line 10](../../review-session/growing/mean/Cumulative31.lean#L10) · printed

```lean
theorem mean_G {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    Real.circleAverage (G r) 0 ρ = rest r 0
```

### `SuperZeta.UnitGrid31.cumulative`

[line 33](../../review-session/growing/mean/Cumulative31.lean#L33) · printed

```lean
theorem cumulative {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    data 0 - Real.circleAverage (G r) 0 ρ = ∑ j ∈ Finset.range r, amplitude j
```

### `SuperZeta.UnitGrid31.mean_difference`

[line 38](../../review-session/growing/mean/Cumulative31.lean#L38) · printed

```lean
theorem mean_difference {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    Real.circleAverage (G r) 0 ρ - Real.circleAverage (G (r+1)) 0 σ = amplitude r
```

### `SuperZeta.UnitGrid31.mean_root`

[line 45](../../review-session/growing/mean/Cumulative31.lean#L45) · printed

```lean
theorem mean_root {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    (Real.circleAverage (G r) 0 ρ - Real.circleAverage (G (r+1)) 0 σ)^(-2:ℤ) =
      upper r
```

### `SuperZeta.UnitGrid31.two_circles`

[line 50](../../review-session/growing/mean/Cumulative31.lean#L50) · printed

```lean
theorem two_circles (r : ℕ) :
    ∃ ρ σ : ℝ, 0 < ρ ∧ ρ < σ ∧ Annulus r ρ ∧ Annulus (r+1) σ ∧
    (Real.circleAverage (G r) 0 ρ - Real.circleAverage (G (r+1)) 0 σ)^(-2:ℤ) =
      upper r
```
