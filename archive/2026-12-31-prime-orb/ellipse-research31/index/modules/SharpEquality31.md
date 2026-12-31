# SharpEquality31

[Back to the index](../README.md)

Current source · `5a8141f86630ecb1733f2d07e9661d09ccc61d25d2024660165f35c8820fea07`

3 source declarations · 2 axiom reports per check

## Producer checks

* [rows/equality/SharpEquality31.lean](../../rows/equality/SharpEquality31.lean) · latest for this path
  * [Log](../../rows/equality/Check2.log) · 0 warnings
  * Receipt SHA256 `342b6514646b64c5016d1090952dc7c3da0b6ecafe7799329949ce8ea0ae05d6`
  * Object SHA256 `af489e70934352864673f5fe4c77b945dac8c1982aa0b7d3d993e12b6c29d35d`

## Direct imports

* [Rows31](Rows31.md)
* `Mathlib.Algebra.Ring.Periodic`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.tiny_cover`

[line 8](../../rows/equality/SharpEquality31.lean#L8)

```lean
private theorem tiny_cover (D : ℕ) (hD : D ≤ 5) (s k : ℤ) (h : normRow s k ≤ D) :
    s ∈ ({-1,0,1} : Finset ℤ) ∧ k ∈ ({-1,0,1} : Finset ℤ)
```

### `E31.prefix_five`

[line 24](../../rows/equality/SharpEquality31.lean#L24) · printed

```lean
theorem prefix_five (h : ℤ → ℂ) (D : ℕ) (hD : 1 ≤ D) (hU : D ≤ 5) :
    (∑ n ∈ Icc (1 : ℕ) D, (((reps A n : ℂ) - (reps B n : ℂ))/2) * h n) =
      h 1 - (if 2 ≤ D then h 2 else 0) - (if 3 ≤ D then h 3 else 0)
```

### `E31.sharp_at_start`

[line 40](../../rows/equality/SharpEquality31.lean#L40) · printed

```lean
theorem sharp_at_start (K : ℕ) (hK : 1 ≤ K) (hU : K ≤ 5) :
    ∃ (c : ℕ) (h : ℤ → ℂ), 0 < c ∧ Function.Periodic h (c : ℤ) ∧
      (∀ n, ‖h n‖ ≤ 1) ∧
      ‖∑ n ∈ Icc (1 : ℕ) ⌊(K : ℝ)⌋₊, (((reps A n : ℂ) - (reps B n : ℂ))/2) * h n‖ =
      (c:ℝ) * Real.sqrt ((K:ℝ)/K)
```
