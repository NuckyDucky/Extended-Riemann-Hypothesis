# Means31

[Back to the index](../README.md)

Current source · `2a6823a0d786f6a35a72002da09af680733eced7475ac0b87efd7de76a1a6678`

16 source declarations · 7 axiom reports per check

## Producer checks

* [crt/Means31.lean](../../crt/Means31.lean) · latest for this path
  * [Log](../../crt/Check2.log) · 0 warnings
  * Receipt SHA256 `88a68cb47363a70d497f2aa03749204cd674ccf37a0933cff0fc25f1470cb65e`
  * Object SHA256 `ecca6d517fc7c0fd9ea056b3d0c7289171eadc17d359279541706cc12a22273c`

## Direct imports

* `EllipseCRT30`
* `Mathlib.Analysis.Complex.Norm`
* `Mathlib.Algebra.Ring.Periodic`
* `Mathlib.Data.Fintype.BigOperators`
* `Mathlib.Algebra.BigOperators.Field`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.normRow`

[line 11](../../crt/Means31.lean#L11)

```lean
def normRow (s k : ℤ) : ℤ := if s % 2 = 0 then (s/2+1+2*k)^2+(s/2+1+2*k)*(s/2)+6*(s/2)^2 else 2*(s+k)^2+(s+k)*(-k)+3*(-k)^2
```

### `E31.row`

[line 12](../../crt/Means31.lean#L12)

```lean
def row (h : ℤ → ℂ) (s k : ℤ) : ℂ := if s % 2 = 0 then h (normRow s k) else -h (normRow s k)
```

### `E31.mean`

[line 13](../../crt/Means31.lean#L13)

```lean
def mean (c : ℕ) (w : ℤ → ℂ) : ℂ := (∑ k ∈ range c, w k) / c
```

### `E31.periodic_eq_cast`

[line 17](../../crt/Means31.lean#L17) · printed

```lean
variable {c : ℕ} {h : ℤ → ℂ}
theorem periodic_eq_cast (hp : Function.Periodic h (c : ℤ)) {a b : ℤ}
    (he : (a : ZMod c) = (b : ZMod c)) : h a = h b
```

### `E31.row_periodic`

[line 23](../../crt/Means31.lean#L23) · printed

```lean
variable {c : ℕ} {h : ℤ → ℂ}
theorem row_periodic (hp : Function.Periodic h (c : ℤ)) (s : ℤ) :
    Function.Periodic (row h s) (c : ℤ)
```

### `E31.row_periodic_s`

[line 32](../../crt/Means31.lean#L32) · printed

```lean
variable {c : ℕ} {h : ℤ → ℂ}
theorem row_periodic_s (hp : Function.Periodic h (c : ℤ)) (s : ℤ) :
    row h (s+2*c) = row h s
```

### `E31.mean_periodic`

[line 43](../../crt/Means31.lean#L43) · printed

```lean
variable {c : ℕ} {h : ℤ → ℂ}
theorem mean_periodic (hp : Function.Periodic h (c : ℤ)) :
    Function.Periodic (fun s => mean c (row h s)) (2 * (c : ℤ))
```

### `E31.row_norm`

[line 48](../../crt/Means31.lean#L48) · printed

```lean
variable {c : ℕ} {h : ℤ → ℂ}
theorem row_norm (hb : ∀ n, ‖h n‖ ≤ 1) (s k : ℤ) : ‖row h s k‖ ≤ 1
```

### `E31.mean_norm`

[line 52](../../crt/Means31.lean#L52) · printed

```lean
variable {c : ℕ} {h : ℤ → ℂ}
theorem mean_norm (hc : 0 < c) (hb : ∀ n, ‖h n‖ ≤ 1) (s : ℤ) :
    ‖mean c (row h s)‖ ≤ 1
```

### `E31.pair_sum`

[line 59](../../crt/Means31.lean#L59)

```lean
variable {c : ℕ} {h : ℤ → ℂ}
private theorem pair_sum (f : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range (2*n), f i) = ∑ i ∈ range n, (f (2*i) + f (2*i+1))
```

### `E31.sum_mod`

[line 67](../../crt/Means31.lean#L67)

```lean
variable {c : ℕ} {h : ℤ → ℂ}
variable [NeZero c]
private theorem sum_mod (f : ZMod c → ℂ) :
    (∑ i ∈ range c, f i) = ∑ i : ZMod c, f i
```

### `E31.double_mod`

[line 73](../../crt/Means31.lean#L73)

```lean
variable {c : ℕ} {h : ℤ → ℂ}
variable [NeZero c]
private theorem double_mod (f : ZMod c → ℂ) :
    (∑ i : ZMod c, (f (2*i) + f (2*i+1))) = 2 * ∑ i : ZMod c, f i
```

### `E31.pos_grid`

[line 81](../../crt/Means31.lean#L81)

```lean
variable {c : ℕ} {h : ℤ → ℂ}
variable [NeZero c]
private theorem pos_grid (f : ZMod c × ZMod c → ℂ) :
    (∑ j : ZMod c, ∑ k : ZMod c, (f (j+2*k,j) + f (j+(2*k+1),j))) =
    2 * ∑ p, f p
```

### `E31.neg_grid`

[line 89](../../crt/Means31.lean#L89)

```lean
variable {c : ℕ} {h : ℤ → ℂ}
variable [NeZero c]
private theorem neg_grid (f : ZMod c × ZMod c → ℂ) :
    (∑ j : ZMod c, ∑ k : ZMod c, (f (2*j+k,-k) + f (2*j+1+k,-k))) =
    2 * ∑ p, f p
```

### `E31.grid_cancel`

[line 98](../../crt/Means31.lean#L98)

```lean
variable {c : ℕ} {h : ℤ → ℂ}
variable [NeZero c]
private theorem grid_cancel (F : ZMod c → ℂ) :
    (∑ j : ZMod c, ∑ k : ZMod c,
      (F (Q0 (j+1+2*k,j)) + -F (Q1 (2*j+1+k,-k)))) = 0
```

### `E31.mean_sum_zero`

[line 114](../../crt/Means31.lean#L114) · printed

```lean
variable {c : ℕ} {h : ℤ → ℂ}
variable [NeZero c]
omit [NeZero c] in
theorem mean_sum_zero (hc : 0 < c) (hp : Function.Periodic h (c : ℤ)) :
    (∑ s ∈ range (2*c), mean c (row h s)) = 0
```
