# CubeRead31

[Back to the index](../README.md)

Current source · `343de5bde4dc30fc86a3fa9b01e96ab9b771814b72fc16e5eabf4ba5a79b0c1e`

9 source declarations · 8 axiom reports per check

## Producer checks

* [tools/area-all/CubeRead31.lean](../../tools/area-all/CubeRead31.lean) · latest for this path
  * [Log](../../tools/area-all/Check2.log) · 0 warnings
  * Receipt SHA256 `35db68530b0374d8085ae59566f1a483aad895d8da59f8c05fcfdccbbb142741`
  * Object SHA256 `1b44123624e32cf81cfccde87664969d6b2174c5655de8424a4d807d4adffb9b`

## Direct imports

* [AreaCube31](AreaCube31.md)
* [SecondProduct31](SecondProduct31.md)
* `Mathlib.Data.Nat.Prime.Pow`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.PairedArea.readCube`

[line 10](../../tools/area-all/CubeRead31.lean#L10)

```lean
def readCube (n : ℕ) : ℝ := M 1 (n^3) 2 / (2 * Real.log n)
```

### `E31.PairedArea.readCube_power`

[line 12](../../tools/area-all/CubeRead31.lean#L12) · printed

```lean
theorem readCube_power {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    readCube (p^e) = delta 1 p
```

### `E31.PairedArea.readCube_away`

[line 19](../../tools/area-all/CubeRead31.lean#L19) · printed

```lean
theorem readCube_away {n : ℕ} (h : ¬IsPrimePow n) : readCube n = 0
```

### `E31.PairedArea.readCube_class`

[line 22](../../tools/area-all/CubeRead31.lean#L22) · printed

```lean
theorem readCube_class (n : ℕ) :
    readCube n =
      if IsPrimePow n ∧ coeff true n.minFac = -1 then 3 * Real.log n.minFac else 0
```

### `E31.PairedArea.readCube_again`

[line 33](../../tools/area-all/CubeRead31.lean#L33) · printed

```lean
theorem readCube_again (n : ℕ) : readCube (n^3) = readCube n
```

### `E31.PairedArea.readCube_off`

[line 37](../../tools/area-all/CubeRead31.lean#L37) · printed

```lean
theorem readCube_off {n : ℕ} (h : ¬∃ r : ℕ, r^3 = n) :
    readCube n = delta 1 n
```

### `E31.PairedArea.readCube_zero_area`

[line 52](../../tools/area-all/CubeRead31.lean#L52) · printed

```lean
theorem readCube_zero_area (n : ℕ) :
    M 1 (n^3) 0 = 0 ∧ M 1 (n^3) 1 = 0 ∧ negArea 1 (n^3) = 0
```

### `E31.PairedArea.readCube_back`

[line 56](../../tools/area-all/CubeRead31.lean#L56) · printed

```lean
theorem readCube_back (n : ℕ) :
    readCube (n^3) - delta 1 (n^3) = readCube n
```

### `E31.PairedArea.readCube_window`

[line 61](../../tools/area-all/CubeRead31.lean#L61) · printed

```lean
theorem readCube_window (N : ℕ) (w : ℕ → ℝ) (hs : ∀ n, N ≤ n → w n = 0) :
    ∑ n ∈ range N, delta 1 n * w n =
    ∑ n ∈ range N, readCube n * (w n - w (n^3))
```
