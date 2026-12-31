# AreaTags31

[Back to the index](../README.md)

Current source · `a9b051d73b52f04a10d497298708b4147ce9c7902900105c6e1192cdc2167e36`

2 source declarations · 2 axiom reports per check

## Producer checks

* [tools/area-memory/AreaTags31.lean](../../tools/area-memory/AreaTags31.lean) · latest for this path
  * [Log](../../tools/area-memory/Tags1.log) · 0 warnings
  * Receipt SHA256 `8611c5e5f7c395c854876464e0e2d879074fba1cab6821fb470e00c5f61d4065`
  * Object SHA256 `c1ee9f0636b62523781461278890e43207e1dd73b5f1d75949678892fdb113f5`

## Direct imports

* [AreaMemory31](AreaMemory31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.PairedArea.sixth_classes`

[line 7](../../tools/area-memory/AreaTags31.lean#L7) · printed

```lean
theorem sixth_classes {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    M (-1) (p^6) 1 = 4*Real.log p ∧
    det (-1) (p^6) = -16*(Real.log p)^2 ∧
    M (-1) (p^6) 2 =
      (if coeff true p = 0 then 40 else if coeff true p = -1 then 52 else 64) *
        (Real.log p)^2
```

### `E31.PairedArea.sixth_decode`

[line 20](../../tools/area-memory/AreaTags31.lean#L20) · printed

```lean
theorem sixth_decode {p : ℕ} (hp : p.Prime) (h : p ≠ 23) :
    Real.sqrt (negArea (-1/2) p) =
      (M (-1) (p^6) 2 - 40*(Real.log p)^2) / (8*Real.log p)
```
