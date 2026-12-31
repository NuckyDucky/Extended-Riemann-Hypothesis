# Round31

[Back to the index](../README.md)

Current source · `2d152f00dfbb97c1d1b9785da3b6c503e7ee309ef0158742189300e3a626214b`

14 source declarations · 7 axiom reports per check

## Producer checks

* [interval/Round31.lean](../../interval/Round31.lean) · latest for this path
  * [Log](../../interval/Check2.log) · 0 warnings
  * Receipt SHA256 `d949a1bdc25f92e82c4efc5dc30ed60a0847cd8bd643f43734f6027f660d1620`
  * Object SHA256 `e39fe6dc71945090331d9d16e4805f124b28715dedd70bdd25120a8ca11f59e9`

## Direct imports

* `Mathlib.Algebra.Ring.Periodic`
* `Mathlib.Analysis.Complex.Basic`
* `Mathlib.Algebra.Order.Archimedean.Real.Basic`
* `Mathlib.Data.Int.Interval`
* `Mathlib.Tactic.FieldSimp`
* `Mathlib.Tactic.Linarith`
* `Mathlib.Tactic.Ring`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.mean`

[line 13](../../interval/Round31.lean#L13)

```lean
def mean (c : ℕ) (w : ℤ → ℂ) : ℂ := (∑ k ∈ range c, w k) / c
```

### `E31.block`

[line 14](../../interval/Round31.lean#L14)

```lean
def block (w : ℤ → ℂ) (i : ℤ) (n : ℕ) : ℂ := ∑ k ∈ range n, w (i + k)
```

### `E31.block_add`

[line 18](../../interval/Round31.lean#L18)

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem block_add (i : ℤ) (m n : ℕ) :
    block w i (m+n) = block w i m + block w (i+m) n
```

### `E31.block_period`

[line 22](../../interval/Round31.lean#L22) · printed

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem block_period (hp : Function.Periodic w (c : ℤ)) (i : ℤ) :
    block w i c = ∑ k ∈ range c, w k
```

### `E31.block_reduce`

[line 37](../../interval/Round31.lean#L37)

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem block_reduce (hp : Function.Periodic w (c : ℤ)) (i : ℤ) (t q : ℕ) :
    block w i (t+c*q) = block w i t + (q : ℂ) * (∑ k ∈ range c, w k)
```

### `E31.block_norm`

[line 45](../../interval/Round31.lean#L45)

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem block_norm (hw : ∀ n, ‖w n‖ ≤ 1) (i : ℤ) (t : ℕ) :
    ‖block w i t‖ ≤ (t : ℝ)
```

### `E31.closed_block`

[line 50](../../interval/Round31.lean#L50)

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem closed_block (a b : ℝ) :
    (∑ k ∈ Icc ⌈a⌉ ⌊b⌋, w k) = block w ⌈a⌉ (⌊b⌋+1-⌈a⌉).toNat
```

### `E31.closed_delta`

[line 65](../../interval/Round31.lean#L65) · printed

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem closed_delta {a b : ℝ} (hab : a ≤ b) :
    |b-a-((⌊b⌋+1-⌈a⌉).toNat : ℝ)| ≤ 1
```

### `E31.rounding_scalar`

[line 77](../../interval/Round31.lean#L77) · printed

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem rounding_scalar {t : ℕ} (ht : t < c) {d : ℝ} (hd : |d| ≤ 1) :
    |(c : ℝ)-t-d| * t + |(t : ℝ)+d| * ((c : ℝ)-t) ≤
      2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t|
```

### `E31.rounding_parity`

[line 94](../../interval/Round31.lean#L94) · printed

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem rounding_parity (c t : ℕ) :
    2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t| ≤
    ((c : ℝ)^2 + (if Even c then 0 else 1)) / 2
```

### `E31.rounding_cap`

[line 124](../../interval/Round31.lean#L124)

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem rounding_cap {t : ℕ} (ht : t < c) :
    2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t| ≤
    (if c = 1 then (1 : ℝ) else 5 * (c : ℝ) / 9) * c
```

### `E31.round_discrepancy`

[line 141](../../interval/Round31.lean#L141) · printed

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem round_discrepancy (hc : 0 < c) (hp : Function.Periodic w (c : ℤ))
    (hw : ∀ n, ‖w n‖ ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    let t := (⌊b⌋+1-⌈a⌉).toNat % c
    ‖(∑ k ∈ Icc ⌈a⌉ ⌊b⌋, w k) - ((b-a : ℝ) : ℂ) * mean c w‖ * c ≤
      2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t|
```

### `E31.round_closed`

[line 182](../../interval/Round31.lean#L182) · printed

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem round_closed (hc : 0 < c) (hp : Function.Periodic w (c : ℤ))
    (hw : ∀ n, ‖w n‖ ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    ‖(∑ k ∈ Icc ⌈a⌉ ⌊b⌋, w k) - ((b-a : ℝ) : ℂ) * mean c w‖ ≤
      if c = 1 then (1 : ℝ) else 5 * (c : ℝ) / 9
```

### `E31.rounding_threshold`

[line 191](../../interval/Round31.lean#L191) · printed

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem rounding_threshold {X : ℝ} {N : ℕ} (hX : 4225 / 81 ≤ X)
    (hN : 23*(N : ℝ)^2 ≤ 16*X) :
    (2*(N : ℝ)+1) * (5/9) ≤ Real.sqrt X
```
