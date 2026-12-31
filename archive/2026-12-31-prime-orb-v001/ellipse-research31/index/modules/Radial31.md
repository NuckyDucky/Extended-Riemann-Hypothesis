# Radial31

[Back to the index](../README.md)

Current source · `705777027c8a9420d9e087cd92ae4cc64e4a4ab0f772c3e1c34405eee40aeb1d`

15 source declarations · 7 axiom reports per check

## Producer checks

* [review-session/growing/radial/Radial31.lean](../../review-session/growing/radial/Radial31.lean) · latest for this path
  * [Log](../../review-session/growing/radial/Check1.log) · 0 warnings
  * Receipt SHA256 `48231db275f02457436de0a88d30e6e9be61479a4e151ef86d7e6184fe8d0f72`
  * Object SHA256 `fac22e1bf332742765c23db721a10aa0ae5ded751b343984922f8ba57173bb0b`

## Direct imports

* `UnitGrid31`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.Radial31.heights`

[line 11](../../review-session/growing/radial/Radial31.lean#L11)

```lean
private lemma heights : StrictMono UnitSpectrum.levelHeight
```

### `SuperZeta.Radial31.cosh_div_increases`

[line 21](../../review-session/growing/radial/Radial31.lean#L21)

```lean
private lemma cosh_div_increases : StrictMonoOn (fun t : ℝ => Real.cosh t / t)
    (Ici (9/5:ℝ))
```

### `SuperZeta.Radial31.a_decreases`

[line 38](../../review-session/growing/radial/Radial31.lean#L38)

```lean
private lemma a_decreases : StrictAntiOn QuartetRadius.a (Ici (9/5:ℝ))
```

### `SuperZeta.Radial31.slope_order`

[line 52](../../review-session/growing/radial/Radial31.lean#L52)

```lean
private lemma slope_order {y z : ℝ} (hy : (9/5:ℝ) ≤ y) (hyz : y < z) :
    RootBounds.x y / y < RootBounds.x z / z
```

### `SuperZeta.Radial31.arg_formula`

[line 73](../../review-session/growing/radial/Radial31.lean#L73)

```lean
private lemma arg_formula {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re)
```

### `SuperZeta.Radial31.x_positive`

[line 78](../../review-session/growing/radial/Radial31.lean#L78) · printed

```lean
theorem x_positive {y : ℝ} (hy : 0 < y) : 0 < RootBounds.x y
```

### `SuperZeta.Radial31.angle_decreasing`

[line 86](../../review-session/growing/radial/Radial31.lean#L86) · printed

```lean
theorem angle_decreasing :
    StrictAntiOn (fun t => (RootBounds.u t).arg) (Ici (9/5 : ℝ))
```

### `SuperZeta.Radial31.poleRadius`

[line 102](../../review-session/growing/radial/Radial31.lean#L102)

```lean
def poleRadius (t : ℝ) := Real.exp (-2 * (RootBounds.u t).arg)
```

### `SuperZeta.Radial31.radius_increasing`

[line 104](../../review-session/growing/radial/Radial31.lean#L104) · printed

```lean
theorem radius_increasing : StrictMonoOn poleRadius (Ici (9/5 : ℝ))
```

### `SuperZeta.Radial31.recoverHeight`

[line 108](../../review-session/growing/radial/Radial31.lean#L108)

```lean
def recoverHeight (R : ℝ) := Function.invFunOn poleRadius (Ici (9/5 : ℝ)) R
```

### `SuperZeta.Radial31.decode`

[line 110](../../review-session/growing/radial/Radial31.lean#L110)

```lean
def decode (R : ℝ) := RootBounds.u (recoverHeight R)
```

### `SuperZeta.Radial31.recover_height`

[line 112](../../review-session/growing/radial/Radial31.lean#L112) · printed

```lean
theorem recover_height {t : ℝ} (ht : 9/5 ≤ t) :
    recoverHeight (poleRadius t) = t
```

### `SuperZeta.Radial31.decode_radius`

[line 116](../../review-session/growing/radial/Radial31.lean#L116) · printed

```lean
theorem decode_radius {t : ℝ} (ht : 9/5 ≤ t) :
    decode (poleRadius t) = RootBounds.u t
```

### `SuperZeta.Radial31.actual_radius`

[line 120](../../review-session/growing/radial/Radial31.lean#L120) · printed

```lean
theorem actual_radius (j : ℕ) :
    ‖(node 1 j)⁻¹‖ = poleRadius (UnitSpectrum.levelHeight j)
```

### `SuperZeta.Radial31.decode_node`

[line 125](../../review-session/growing/radial/Radial31.lean#L125) · printed

```lean
theorem decode_node (j : ℕ) :
    decode ‖(node 1 j)⁻¹‖ = upper j
```
