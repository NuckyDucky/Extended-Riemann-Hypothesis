# Rows31

[Back to the index](../README.md)

Current source · `e5ba5e76e15e097acfbb05c86cae905d1579e027209083e0ca19114ab3fad718`

18 source declarations · 7 axiom reports per check

## Producer checks

* [rows/Rows31.lean](../../rows/Rows31.lean) · latest for this path
  * [Log](../../rows/Check2.log) · 0 warnings
  * Receipt SHA256 `5e1f09ab0e80830b6579025e494f6f0ac0d787d7256601464694b8006c0fc44b`
  * Object SHA256 `927d9954ebbf45e64baf8ce40793e4f4e30d922d8b4230cd21a5cd4df839427e`

## Direct imports

* `EllipseCycle`
* `Mathlib.Analysis.Complex.Basic`
* `Mathlib.Analysis.Real.Sqrt`
* `Mathlib.Algebra.Order.Archimedean.Real.Basic`
* `Mathlib.Algebra.BigOperators.Group.Finset.Piecewise`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.normRow`

[line 11](../../rows/Rows31.lean#L11)

```lean
def normRow (s k : ℤ) : ℤ := if s % 2 = 0 then (s/2+1+2*k)^2+(s/2+1+2*k)*(s/2)+6*(s/2)^2 else 2*(s+k)^2+(s+k)*(-k)+3*(-k)^2
```

### `E31.row`

[line 12](../../rows/Rows31.lean#L12)

```lean
def row (h : ℤ → ℂ) (s k : ℤ) : ℂ := if s % 2 = 0 then h (normRow s k) else -h (normRow s k)
```

### `E31.len`

[line 13](../../rows/Rows31.lean#L13)

```lean
def len (X : ℝ) (s : ℤ) : ℝ := Real.sqrt (X - 23*(s:ℝ)^2/16)
```

### `E31.row_identity`

[line 15](../../rows/Rows31.lean#L15) · printed

```lean
theorem row_identity (s k : ℤ) :
    16 * normRow s k = (3*s + (if s%2 = 0 then 4 else 0) + 8*k)^2 + 23*s^2
```

### `E31.normRow_pos`

[line 25](../../rows/Rows31.lean#L25) · printed

```lean
theorem normRow_pos (s k : ℤ) : 0 < normRow s k
```

### `E31.shared`

[line 36](../../rows/Rows31.lean#L36)

```lean
private theorem shared (n : ℤ) :
    ((finB n).toFinset.filter fun p => (p.1+p.2)%2 = 0).card =
    ((finA n).toFinset.filter fun p => (p.1+p.2)%2 = 0).card
```

### `E31.plus`

[line 63](../../rows/Rows31.lean#L63)

```lean
private theorem plus (T : Finset Grid) (n : ℤ)
    (cover : ∀ s k, normRow s k = n → (s,k) ∈ T) :
    (T.filter fun p => normRow p.1 p.2 = n ∧ p.1%2 = 0).card =
    ((finA n).toFinset.filter fun p => ¬ (p.1+p.2)%2 = 0).card
```

### `E31.minus`

[line 87](../../rows/Rows31.lean#L87)

```lean
private theorem minus (T : Finset Grid) (n : ℤ)
    (cover : ∀ s k, normRow s k = n → (s,k) ∈ T) :
    (T.filter fun p => normRow p.1 p.2 = n ∧ ¬ p.1%2 = 0).card =
    ((finB n).toFinset.filter fun p => ¬ (p.1+p.2)%2 = 0).card
```

### `E31.row_shell`

[line 108](../../rows/Rows31.lean#L108) · printed

```lean
theorem row_shell (h : ℤ → ℂ) (T : Finset Grid) (n : ℤ)
    (cover : ∀ s k, normRow s k = n → (s,k) ∈ T) :
    ((reps A n : ℂ) - (reps B n : ℂ)) * h n =
      ∑ p ∈ T, if normRow p.1 p.2 = n then row h p.1 p.2 else 0
```

### `E31.rows_exact`

[line 129](../../rows/Rows31.lean#L129) · printed

```lean
theorem rows_exact (h : ℤ → ℂ) (D : ℕ) (S : Finset ℤ) (K : ℤ → Finset ℤ)
    (cover : ∀ s k : ℤ, normRow s k ≤ D ↔ s ∈ S ∧ k ∈ K s) :
    (∑ n ∈ Icc (1 : ℕ) D, ((reps A n : ℂ) - (reps B n : ℂ)) * h n) =
      ∑ s ∈ S, ∑ k ∈ K s, row h s k
```

### `E31.rows_generic`

[line 168](../../rows/Rows31.lean#L168) · printed

```lean
theorem rows_generic (h : ℤ → ℂ) (D : ℕ) (S K : Finset ℤ)
    (cover : ∀ s k : ℤ, normRow s k ≤ D → s ∈ S ∧ k ∈ K) :
    (∑ n ∈ Icc (1 : ℕ) D, ((reps A n : ℂ) - (reps B n : ℂ)) * h n) =
      ∑ s ∈ S, ∑ k ∈ K, if normRow s k ≤ D then row h s k else 0
```

### `E31.shift`

[line 178](../../rows/Rows31.lean#L178)

```lean
def shift (s : ℤ) : ℝ := ((3*s + (if s%2 = 0 then 4 else 0) : ℤ) : ℝ)
```

### `E31.lo`

[line 179](../../rows/Rows31.lean#L179)

```lean
def lo (X : ℝ) (s : ℤ) : ℝ := -shift s / 8 - len X s / 2
```

### `E31.hi`

[line 180](../../rows/Rows31.lean#L180)

```lean
def hi (X : ℝ) (s : ℤ) : ℝ := -shift s / 8 + len X s / 2
```

### `E31.lo_le_hi`

[line 182](../../rows/Rows31.lean#L182)

```lean
theorem lo_le_hi (X : ℝ) (s : ℤ) : lo X s ≤ hi X s
```

### `E31.hi_sub_lo`

[line 186](../../rows/Rows31.lean#L186)

```lean
theorem hi_sub_lo (X : ℝ) (s : ℤ) : hi X s - lo X s = len X s
```

### `E31.row_cover`

[line 190](../../rows/Rows31.lean#L190) · printed

```lean
theorem row_cover (X : ℝ) (N : ℕ) (hN : 23*(N:ℝ)^2 ≤ 16*X)
    (hU : 16*X < 23*((N:ℝ)+1)^2) (s k : ℤ) :
    normRow s k ≤ (⌊X⌋₊ : ℕ) ↔
      s ∈ Icc (-(N:ℤ)) N ∧ k ∈ Icc ⌈lo X s⌉ ⌊hi X s⌋
```

### `E31.rows_eq`

[line 229](../../rows/Rows31.lean#L229) · printed

```lean
theorem rows_eq (h : ℤ → ℂ) (X : ℝ) (N : ℕ) (hN : 23*(N:ℝ)^2 ≤ 16*X)
    (hU : 16*X < 23*((N:ℝ)+1)^2) :
    (∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, ((reps A n : ℂ) - (reps B n : ℂ)) * h n) =
      ∑ s ∈ Icc (-(N:ℤ)) N, ∑ k ∈ Icc ⌈lo X s⌉ ⌊hi X s⌋, row h s k
```
