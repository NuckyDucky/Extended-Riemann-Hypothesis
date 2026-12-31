# AreaCube31

[Back to the index](../README.md)

Current source · `2d61f1960db8082ba90b81842658c12695fb9c83516d5d6c2538654df341faaf`

2 source declarations · 2 axiom reports per check

## Producer checks

* [tools/area-memory/AreaCube31.lean](../../tools/area-memory/AreaCube31.lean) · latest for this path
  * [Log](../../tools/area-memory/Cube1.log) · 4 warnings
  * Receipt SHA256 `72a9f304e5275d9b46df24cb09b20541e6bff8384d8847937a2d26f34d8176bb`
  * Object SHA256 `f6bb3a081e4d0368bd29cb70fd7a56193276e07811e38a8e8fe41f7189d0eaaf`

## Direct imports

* [AreaTags31](AreaTags31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.PairedArea.cube_coeff_gap`

[line 7](../../tools/area-memory/AreaCube31.lean#L7) · printed

```lean
theorem cube_coeff_gap {p e : ℕ} (hp : p.Prime) :
    coeff false (p^(e*3)) - coeff true (p^(e*3)) =
      (e:ℝ) * (coeff false p - coeff true p)
```

### `E31.PairedArea.cube_prime_power`

[line 22](../../tools/area-memory/AreaCube31.lean#L22) · printed

```lean
theorem cube_prime_power {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    M 1 ((p^e)^3) 2 =
      2 * Real.log (↑(p^e : ℕ) : ℝ) * (Λ false p - Λ true p)
```
