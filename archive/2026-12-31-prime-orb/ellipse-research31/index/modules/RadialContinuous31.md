# RadialContinuous31

[Back to the index](../README.md)

Current source · `c67f3be9b3a6941b4d2a10b5583a4e5f197a27a62e7e2ce5dec8b241e39e3e67`

4 source declarations · 4 axiom reports per check

## Producer checks

* [review-session/growing/radial/RadialContinuous31.lean](../../review-session/growing/radial/RadialContinuous31.lean) · latest for this path
  * [Log](../../review-session/growing/radial/Cont1.log) · 2 warnings
  * Receipt SHA256 `69e12a83e073b2be7f41479f7a38d16e41c860220160a705c430c54fff432f42`
  * Object SHA256 `0888d534faeb238106e94d4e1c3ac6beaee3037a5d8ed234a619866935ef244e`

## Direct imports

* [Radial31](Radial31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.Radial31.curve_continuous`

[line 8](../../review-session/growing/radial/RadialContinuous31.lean#L8) · printed

```lean
theorem curve_continuous {t : ℝ} (ht : 0 < t) : ContinuousAt RootBounds.u t
```

### `SuperZeta.Radial31.radius_continuous`

[line 21](../../review-session/growing/radial/RadialContinuous31.lean#L21) · printed

```lean
theorem radius_continuous : ContinuousOn poleRadius (Ici (9/5 : ℝ))
```

### `SuperZeta.Radial31.inverse_continuous`

[line 29](../../review-session/growing/radial/RadialContinuous31.lean#L29) · printed

```lean
theorem inverse_continuous :
    ContinuousOn recoverHeight (poleRadius '' Ici (9/5 : ℝ))
```

### `SuperZeta.Radial31.decode_continuous`

[line 44](../../review-session/growing/radial/RadialContinuous31.lean#L44) · printed

```lean
theorem decode_continuous :
    ContinuousOn decode (poleRadius '' Ici (9/5 : ℝ))
```
