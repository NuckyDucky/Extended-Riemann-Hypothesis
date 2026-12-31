# Sharp31

[Back to the index](../README.md)

Current source · `d778809cd7f911bdb6f7a0e802fe7a6f56ecd15826abb751a583c0df7d4120d9`

129 source declarations · 59 axiom reports per check

## Producer checks

* [core/Sharp31.lean](../../core/Sharp31.lean) · latest for this path
  * [Log](../../core/Check2.log) · 1 warnings
  * Receipt SHA256 `f0c363b03b36fad9f774f5110e32d500eb546ce863deb8235e40dbb81d4bdd49`
  * Object SHA256 `58695bdc9af224a9af5492940a08190a65bb673044bd860ada68b3e62a380116`

## Direct imports

* `EllipseCycle`
* `Mathlib.Analysis.Complex.Basic`
* `Mathlib.Analysis.Real.Sqrt`
* `Mathlib.Algebra.Order.Archimedean.Real.Basic`
* `Mathlib.Algebra.BigOperators.Group.Finset.Piecewise`
* `EllipseCRT30`
* `Mathlib.Analysis.Complex.Norm`
* `Mathlib.Algebra.Ring.Periodic`
* `Mathlib.Data.Fintype.BigOperators`
* `Mathlib.Algebra.BigOperators.Field`
* `Mathlib.Data.Int.Interval`
* `Mathlib.Tactic.FieldSimp`
* `Mathlib.Tactic.Linarith`
* `Mathlib.Tactic.Ring`
* `Mathlib.Tactic.Positivity`
* `Mathlib.Algebra.BigOperators.ModEq`
* `Mathlib.Tactic.IntervalCases`
* `Mathlib.Algebra.BigOperators.Intervals`
* `Mathlib.Tactic.NormNum`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.normRow`

[line 26](../../core/Sharp31.lean#L26)

```lean
def normRow (s k : ℤ) : ℤ := if s % 2 = 0 then (s/2+1+2*k)^2+(s/2+1+2*k)*(s/2)+6*(s/2)^2 else 2*(s+k)^2+(s+k)*(-k)+3*(-k)^2
```

### `E31.row`

[line 27](../../core/Sharp31.lean#L27)

```lean
def row (h : ℤ → ℂ) (s k : ℤ) : ℂ := if s % 2 = 0 then h (normRow s k) else -h (normRow s k)
```

### `E31.len`

[line 28](../../core/Sharp31.lean#L28)

```lean
def len (X : ℝ) (s : ℤ) : ℝ := Real.sqrt (X - 23*(s:ℝ)^2/16)
```

### `E31.row_identity`

[line 30](../../core/Sharp31.lean#L30) · printed

```lean
theorem row_identity (s k : ℤ) :
    16 * normRow s k = (3*s + (if s%2 = 0 then 4 else 0) + 8*k)^2 + 23*s^2
```

### `E31.normRow_pos`

[line 40](../../core/Sharp31.lean#L40) · printed

```lean
theorem normRow_pos (s k : ℤ) : 0 < normRow s k
```

### `E31.shared`

[line 51](../../core/Sharp31.lean#L51)

```lean
private theorem shared (n : ℤ) :
    ((finB n).toFinset.filter fun p => (p.1+p.2)%2 = 0).card =
    ((finA n).toFinset.filter fun p => (p.1+p.2)%2 = 0).card
```

### `E31.plus`

[line 78](../../core/Sharp31.lean#L78)

```lean
private theorem plus (T : Finset Grid) (n : ℤ)
    (cover : ∀ s k, normRow s k = n → (s,k) ∈ T) :
    (T.filter fun p => normRow p.1 p.2 = n ∧ p.1%2 = 0).card =
    ((finA n).toFinset.filter fun p => ¬ (p.1+p.2)%2 = 0).card
```

### `E31.minus`

[line 102](../../core/Sharp31.lean#L102)

```lean
private theorem minus (T : Finset Grid) (n : ℤ)
    (cover : ∀ s k, normRow s k = n → (s,k) ∈ T) :
    (T.filter fun p => normRow p.1 p.2 = n ∧ ¬ p.1%2 = 0).card =
    ((finB n).toFinset.filter fun p => ¬ (p.1+p.2)%2 = 0).card
```

### `E31.row_shell`

[line 123](../../core/Sharp31.lean#L123) · printed

```lean
theorem row_shell (h : ℤ → ℂ) (T : Finset Grid) (n : ℤ)
    (cover : ∀ s k, normRow s k = n → (s,k) ∈ T) :
    ((reps A n : ℂ) - (reps B n : ℂ)) * h n =
      ∑ p ∈ T, if normRow p.1 p.2 = n then row h p.1 p.2 else 0
```

### `E31.rows_exact`

[line 144](../../core/Sharp31.lean#L144) · printed

```lean
theorem rows_exact (h : ℤ → ℂ) (D : ℕ) (S : Finset ℤ) (K : ℤ → Finset ℤ)
    (cover : ∀ s k : ℤ, normRow s k ≤ D ↔ s ∈ S ∧ k ∈ K s) :
    (∑ n ∈ Icc (1 : ℕ) D, ((reps A n : ℂ) - (reps B n : ℂ)) * h n) =
      ∑ s ∈ S, ∑ k ∈ K s, row h s k
```

### `E31.rows_generic`

[line 183](../../core/Sharp31.lean#L183) · printed

```lean
theorem rows_generic (h : ℤ → ℂ) (D : ℕ) (S K : Finset ℤ)
    (cover : ∀ s k : ℤ, normRow s k ≤ D → s ∈ S ∧ k ∈ K) :
    (∑ n ∈ Icc (1 : ℕ) D, ((reps A n : ℂ) - (reps B n : ℂ)) * h n) =
      ∑ s ∈ S, ∑ k ∈ K, if normRow s k ≤ D then row h s k else 0
```

### `E31.shift`

[line 193](../../core/Sharp31.lean#L193)

```lean
def shift (s : ℤ) : ℝ := ((3*s + (if s%2 = 0 then 4 else 0) : ℤ) : ℝ)
```

### `E31.lo`

[line 194](../../core/Sharp31.lean#L194)

```lean
def lo (X : ℝ) (s : ℤ) : ℝ := -shift s / 8 - len X s / 2
```

### `E31.hi`

[line 195](../../core/Sharp31.lean#L195)

```lean
def hi (X : ℝ) (s : ℤ) : ℝ := -shift s / 8 + len X s / 2
```

### `E31.lo_le_hi`

[line 197](../../core/Sharp31.lean#L197)

```lean
theorem lo_le_hi (X : ℝ) (s : ℤ) : lo X s ≤ hi X s
```

### `E31.hi_sub_lo`

[line 201](../../core/Sharp31.lean#L201)

```lean
theorem hi_sub_lo (X : ℝ) (s : ℤ) : hi X s - lo X s = len X s
```

### `E31.row_cover`

[line 205](../../core/Sharp31.lean#L205) · printed

```lean
theorem row_cover (X : ℝ) (N : ℕ) (hN : 23*(N:ℝ)^2 ≤ 16*X)
    (hU : 16*X < 23*((N:ℝ)+1)^2) (s k : ℤ) :
    normRow s k ≤ (⌊X⌋₊ : ℕ) ↔
      s ∈ Icc (-(N:ℤ)) N ∧ k ∈ Icc ⌈lo X s⌉ ⌊hi X s⌋
```

### `E31.rows_eq`

[line 244](../../core/Sharp31.lean#L244) · printed

```lean
theorem rows_eq (h : ℤ → ℂ) (X : ℝ) (N : ℕ) (hN : 23*(N:ℝ)^2 ≤ 16*X)
    (hU : 16*X < 23*((N:ℝ)+1)^2) :
    (∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, ((reps A n : ℂ) - (reps B n : ℂ)) * h n) =
      ∑ s ∈ Icc (-(N:ℤ)) N, ∑ k ∈ Icc ⌈lo X s⌉ ⌊hi X s⌋, row h s k
```

### `E31.mean`

[line 268](../../core/Sharp31.lean#L268)

```lean
def mean (c : ℕ) (w : ℤ → ℂ) : ℂ := (∑ k ∈ range c, w k) / c
```

### `E31.periodic_eq_cast`

[line 272](../../core/Sharp31.lean#L272) · printed

```lean
variable {c : ℕ} {h : ℤ → ℂ}
theorem periodic_eq_cast (hp : Function.Periodic h (c : ℤ)) {a b : ℤ}
    (he : (a : ZMod c) = (b : ZMod c)) : h a = h b
```

### `E31.row_periodic`

[line 278](../../core/Sharp31.lean#L278) · printed

```lean
variable {c : ℕ} {h : ℤ → ℂ}
theorem row_periodic (hp : Function.Periodic h (c : ℤ)) (s : ℤ) :
    Function.Periodic (row h s) (c : ℤ)
```

### `E31.row_periodic_s`

[line 287](../../core/Sharp31.lean#L287) · printed

```lean
variable {c : ℕ} {h : ℤ → ℂ}
theorem row_periodic_s (hp : Function.Periodic h (c : ℤ)) (s : ℤ) :
    row h (s+2*c) = row h s
```

### `E31.mean_periodic`

[line 298](../../core/Sharp31.lean#L298) · printed

```lean
variable {c : ℕ} {h : ℤ → ℂ}
theorem mean_periodic (hp : Function.Periodic h (c : ℤ)) :
    Function.Periodic (fun s => mean c (row h s)) (2 * (c : ℤ))
```

### `E31.row_norm`

[line 303](../../core/Sharp31.lean#L303) · printed

```lean
variable {c : ℕ} {h : ℤ → ℂ}
theorem row_norm (hb : ∀ n, ‖h n‖ ≤ 1) (s k : ℤ) : ‖row h s k‖ ≤ 1
```

### `E31.mean_norm`

[line 307](../../core/Sharp31.lean#L307) · printed

```lean
variable {c : ℕ} {h : ℤ → ℂ}
theorem mean_norm (hc : 0 < c) (hb : ∀ n, ‖h n‖ ≤ 1) (s : ℤ) :
    ‖mean c (row h s)‖ ≤ 1
```

### `E31.pair_sum`

[line 314](../../core/Sharp31.lean#L314)

```lean
variable {c : ℕ} {h : ℤ → ℂ}
private theorem pair_sum (f : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range (2*n), f i) = ∑ i ∈ range n, (f (2*i) + f (2*i+1))
```

### `E31.sum_mod`

[line 322](../../core/Sharp31.lean#L322)

```lean
variable {c : ℕ} {h : ℤ → ℂ}
variable [NeZero c]
private theorem sum_mod (f : ZMod c → ℂ) :
    (∑ i ∈ range c, f i) = ∑ i : ZMod c, f i
```

### `E31.double_mod`

[line 328](../../core/Sharp31.lean#L328)

```lean
variable {c : ℕ} {h : ℤ → ℂ}
variable [NeZero c]
private theorem double_mod (f : ZMod c → ℂ) :
    (∑ i : ZMod c, (f (2*i) + f (2*i+1))) = 2 * ∑ i : ZMod c, f i
```

### `E31.pos_grid`

[line 336](../../core/Sharp31.lean#L336)

```lean
variable {c : ℕ} {h : ℤ → ℂ}
variable [NeZero c]
private theorem pos_grid (f : ZMod c × ZMod c → ℂ) :
    (∑ j : ZMod c, ∑ k : ZMod c, (f (j+2*k,j) + f (j+(2*k+1),j))) =
    2 * ∑ p, f p
```

### `E31.neg_grid`

[line 344](../../core/Sharp31.lean#L344)

```lean
variable {c : ℕ} {h : ℤ → ℂ}
variable [NeZero c]
private theorem neg_grid (f : ZMod c × ZMod c → ℂ) :
    (∑ j : ZMod c, ∑ k : ZMod c, (f (2*j+k,-k) + f (2*j+1+k,-k))) =
    2 * ∑ p, f p
```

### `E31.grid_cancel`

[line 353](../../core/Sharp31.lean#L353)

```lean
variable {c : ℕ} {h : ℤ → ℂ}
variable [NeZero c]
private theorem grid_cancel (F : ZMod c → ℂ) :
    (∑ j : ZMod c, ∑ k : ZMod c,
      (F (Q0 (j+1+2*k,j)) + -F (Q1 (2*j+1+k,-k)))) = 0
```

### `E31.mean_sum_zero`

[line 369](../../core/Sharp31.lean#L369) · printed

```lean
variable {c : ℕ} {h : ℤ → ℂ}
variable [NeZero c]
omit [NeZero c] in
theorem mean_sum_zero (hc : 0 < c) (hp : Function.Periodic h (c : ℤ)) :
    (∑ s ∈ range (2*c), mean c (row h s)) = 0
```

### `E31.block`

[line 410](../../core/Sharp31.lean#L410)

```lean
def block (w : ℤ → ℂ) (i : ℤ) (n : ℕ) : ℂ := ∑ k ∈ range n, w (i + k)
```

### `E31.block_add`

[line 414](../../core/Sharp31.lean#L414)

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem block_add (i : ℤ) (m n : ℕ) :
    block w i (m+n) = block w i m + block w (i+m) n
```

### `E31.block_period`

[line 418](../../core/Sharp31.lean#L418) · printed

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem block_period (hp : Function.Periodic w (c : ℤ)) (i : ℤ) :
    block w i c = ∑ k ∈ range c, w k
```

### `E31.block_reduce`

[line 433](../../core/Sharp31.lean#L433)

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem block_reduce (hp : Function.Periodic w (c : ℤ)) (i : ℤ) (t q : ℕ) :
    block w i (t+c*q) = block w i t + (q : ℂ) * (∑ k ∈ range c, w k)
```

### `E31.block_norm`

[line 441](../../core/Sharp31.lean#L441)

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem block_norm (hw : ∀ n, ‖w n‖ ≤ 1) (i : ℤ) (t : ℕ) :
    ‖block w i t‖ ≤ (t : ℝ)
```

### `E31.closed_block`

[line 446](../../core/Sharp31.lean#L446)

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem closed_block (a b : ℝ) :
    (∑ k ∈ Icc ⌈a⌉ ⌊b⌋, w k) = block w ⌈a⌉ (⌊b⌋+1-⌈a⌉).toNat
```

### `E31.closed_delta`

[line 461](../../core/Sharp31.lean#L461) · printed

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem closed_delta {a b : ℝ} (hab : a ≤ b) :
    |b-a-((⌊b⌋+1-⌈a⌉).toNat : ℝ)| ≤ 1
```

### `E31.rounding_scalar`

[line 473](../../core/Sharp31.lean#L473) · printed

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem rounding_scalar {t : ℕ} (ht : t < c) {d : ℝ} (hd : |d| ≤ 1) :
    |(c : ℝ)-t-d| * t + |(t : ℝ)+d| * ((c : ℝ)-t) ≤
      2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t|
```

### `E31.rounding_parity`

[line 490](../../core/Sharp31.lean#L490) · printed

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem rounding_parity (c t : ℕ) :
    2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t| ≤
    ((c : ℝ)^2 + (if Even c then 0 else 1)) / 2
```

### `E31.rounding_cap`

[line 520](../../core/Sharp31.lean#L520)

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem rounding_cap {t : ℕ} (ht : t < c) :
    2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t| ≤
    (if c = 1 then (1 : ℝ) else 5 * (c : ℝ) / 9) * c
```

### `E31.round_discrepancy`

[line 537](../../core/Sharp31.lean#L537) · printed

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem round_discrepancy (hc : 0 < c) (hp : Function.Periodic w (c : ℤ))
    (hw : ∀ n, ‖w n‖ ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    let t := (⌊b⌋+1-⌈a⌉).toNat % c
    ‖(∑ k ∈ Icc ⌈a⌉ ⌊b⌋, w k) - ((b-a : ℝ) : ℂ) * mean c w‖ * c ≤
      2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t|
```

### `E31.round_closed`

[line 578](../../core/Sharp31.lean#L578) · printed

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem round_closed (hc : 0 < c) (hp : Function.Periodic w (c : ℤ))
    (hw : ∀ n, ‖w n‖ ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    ‖(∑ k ∈ Icc ⌈a⌉ ⌊b⌋, w k) - ((b-a : ℝ) : ℂ) * mean c w‖ ≤
      if c = 1 then (1 : ℝ) else 5 * (c : ℝ) / 9
```

### `E31.rounding_threshold`

[line 587](../../core/Sharp31.lean#L587) · printed

```lean
variable {c : ℕ} {w : ℤ → ℂ}
theorem rounding_threshold {X : ℝ} {N : ℕ} (hX : 4225 / 81 ≤ X)
    (hN : 23*(N : ℝ)^2 ≤ 16*X) :
    (2*(N : ℝ)+1) * (5/9) ≤ Real.sqrt X
```

### `E31.seg`

[line 615](../../core/Sharp31.lean#L615)

```lean
private def seg (μ : ℤ → ℂ) (a : ℤ) (n : ℕ) := ∑ j ∈ range n, μ (a + j)
```

### `E31.seg_add`

[line 617](../../core/Sharp31.lean#L617)

```lean
private theorem seg_add (μ : ℤ → ℂ) (a : ℤ) (n m : ℕ) :
    seg μ a (n+m) = seg μ a n + seg μ (a+n) m
```

### `E31.period_sum_shift`

[line 623](../../core/Sharp31.lean#L623) · printed

```lean
theorem period_sum_shift {μ : ℤ → ℂ} {p : ℕ}
    (hp : Function.Periodic μ (p : ℤ))
    (hz : ∑ j ∈ range p, μ j = 0) (a : ℤ) :
    ∑ j ∈ range p, μ (a+j) = 0
```

### `E31.consecutive_bound`

[line 643](../../core/Sharp31.lean#L643) · printed

```lean
theorem consecutive_bound {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) (a : ℤ) (n : ℕ) :
    ‖∑ j ∈ range n, μ (a+j)‖ ≤ (c : ℝ)
```

### `E31.centered_bound`

[line 667](../../core/Sharp31.lean#L667) · printed

```lean
theorem centered_bound {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) (N : ℕ) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, μ s‖ ≤ (c : ℝ)
```

### `E31.radial_bound`

[line 684](../../core/Sharp31.lean#L684) · printed

```lean
theorem radial_bound {μ : ℤ → ℂ} {C : ℝ}
    (hb : ∀ n : ℕ, ‖∑ s ∈ Icc (-(n:ℤ)) n, μ s‖ ≤ C)
    {f : ℕ → ℝ} (hf : Antitone f)
    (N : ℕ) (b : ℝ) (h : b ≤ f N) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, ((f s.natAbs - b : ℝ) : ℂ) * μ s‖ ≤
      (f 0 - b) * C
```

### `E31.weighted_layers`

[line 720](../../core/Sharp31.lean#L720) · printed

```lean
theorem weighted_layers {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) (X : ℝ) (N : ℕ) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, (len X s : ℂ) * μ s‖ ≤ (c : ℝ) * Real.sqrt X
```

### `E31.sharp_row_cutoff`

[line 745](../../core/Sharp31.lean#L745) · printed

```lean
theorem sharp_row_cutoff {X : ℝ} (hX : (65/9:ℝ)^2 ≤ X) {N : ℕ}
    (hn : 23*(N:ℝ)^2 ≤ 16*X) (c : ℕ) :
    ((c : ℝ) * Real.sqrt X + (2*(N:ℝ)+1) * (5*c/9)) / 2 ≤
      (c : ℝ) * Real.sqrt X
```

### `E31.large_cutoff`

[line 761](../../core/Sharp31.lean#L761) · printed

```lean
theorem large_cutoff {X : ℝ} (hX : 64 ≤ X) {N : ℕ}
    (hn : 23*(N:ℝ)^2 ≤ 16*X) (c : ℕ) :
    ((c : ℝ) * Real.sqrt X + (2*(N:ℝ)+1) * (5*c/9)) / 2 ≤
      (c : ℝ) * Real.sqrt X
```

### `E31.rounded_layers`

[line 768](../../core/Sharp31.lean#L768) · printed

```lean
theorem rounded_layers {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) {X : ℝ} (hX : (65/9:ℝ)^2 ≤ X)
    {N : ℕ} (hn : 23*(N:ℝ)^2 ≤ 16*X)
    (W : ℤ → ℂ)
    (hr : ∀ s ∈ Icc (-(N:ℤ)) N, ‖W s - (len X s : ℂ) * μ s‖ ≤ 5*(c:ℝ)/9) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, W s‖ / 2 ≤ (c:ℝ) * Real.sqrt X
```

### `E31.parity31`

[line 817](../../core/Sharp31.lean#L817)

```lean
private def parity31 (s : ℤ) : ℝ := if s % 2 = 0 then 1 else -1
```

### `E31.altLength`

[line 819](../../core/Sharp31.lean#L819)

```lean
def altLength (X : ℝ) (N : ℕ) : ℝ :=
  ∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), len X s * parity31 s
```

### `E31.oriented`

[line 822](../../core/Sharp31.lean#L822)

```lean
private def oriented (X : ℝ) (N : ℕ) : ℝ := parity31 N * altLength X N
```

### `E31.orient_step`

[line 824](../../core/Sharp31.lean#L824)

```lean
private theorem orient_step (X : ℝ) (n : ℕ) :
    oriented X (n+1) = 2 * len X (↑(n+1 : ℕ)) - oriented X n
```

### `E31.square31`

[line 854](../../core/Sharp31.lean#L854)

```lean
private theorem square31 {a b : ℝ} (hb : 0 ≤ b) (hs : a^2 ≤ b^2) : a ≤ b
```

### `E31.len_nat_sq`

[line 858](../../core/Sharp31.lean#L858)

```lean
private theorem len_nat_sq (X : ℝ) (n : ℕ) (hn : 23*(n:ℝ)^2 ≤ 16*X) :
    (len X n)^2 = X - 23*(n:ℝ)^2/16
```

### `E31.len_nn31`

[line 863](../../core/Sharp31.lean#L863)

```lean
private theorem len_nn31 (X : ℝ) (n : ℕ) : 0 ≤ len X n
```

### `E31.orient_sandwich`

[line 867](../../core/Sharp31.lean#L867)

```lean
private theorem orient_sandwich (X B : ℝ) (hB : 0 ≤ B) (n : ℕ)
    (hn : 23*(n:ℝ)^2 ≤ 16*X) (hcap : 23*(2*(n:ℝ)+1) ≤ 16*B^2) :
    oriented X n ≤ len X n ∧
    len X n - oriented X n ≤ B ∧
    (23*((n:ℝ)+1)^2 ≤ 16*X → len X (↑(n+1 : ℕ)) ≤ oriented X n)
```

### `E31.altLength_le`

[line 905](../../core/Sharp31.lean#L905) · printed

```lean
theorem altLength_le (X : ℝ) (N : ℕ) (hlo : 23*(N:ℝ)^2 ≤ 16*X)
    (hhi : 16*X < 23*((N:ℝ)+1)^2) :
    |altLength X N| ≤ Real.sqrt (23*(2*(N:ℝ)+1)/16)
```

### `E31.cutoff24`

[line 919](../../core/Sharp31.lean#L919) · printed

```lean
theorem cutoff24 (X : ℝ) (N : ℕ) (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hN : 24 ≤ N) :
    Real.sqrt (23*(2*(N:ℝ)+1)/16) + (2*(N:ℝ)+1) ≤ 2*Real.sqrt X
```

### `E31.one_weighted`

[line 932](../../core/Sharp31.lean#L932) · printed

```lean
theorem one_weighted (X : ℝ) (N : ℕ) (h : ℤ → ℂ)
    (hp : Function.Periodic h (1 : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hhi : 16*X < 23*((N:ℝ)+1)^2) (hN : 24 ≤ N) :
    ‖∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), (len X s : ℂ) * mean 1 (row h s)‖ +
      (2*(N:ℝ)+1) ≤ 2*Real.sqrt X
```

### `E31.rowCost`

[line 958](../../core/Sharp31.lean#L958)

```lean
def rowCost (s : ℤ) : ℝ := if s%4 = 0 then 1 else if s%2 = 0 then 1/2 else 3/4
```

### `E31.shift_gap`

[line 960](../../core/Sharp31.lean#L960)

```lean
private theorem shift_gap (s t : ℤ) :
    4*(1-rowCost s) ≤ 4*(t:ℝ) + shift s ∨ 4*(t:ℝ) + shift s ≤ -4*(1-rowCost s)
```

### `E31.closed_row_cost`

[line 977](../../core/Sharp31.lean#L977) · printed

```lean
theorem closed_row_cost (X : ℝ) (s : ℤ) :
    |((Icc ⌈lo X s⌉ ⌊hi X s⌋).card : ℝ) - len X s| ≤ rowCost s
```

### `E31.debit`

[line 1004](../../core/Sharp31.lean#L1004)

```lean
private def debit (N : ℕ) : ℝ := if N%4 < 2 then 0 else 1/2
```

### `E31.cost_step`

[line 1006](../../core/Sharp31.lean#L1006)

```lean
private theorem cost_step (N : ℕ) :
    debit N + 3/2 = rowCost (-(↑(N+1 : ℕ):ℤ)) + rowCost (↑(N+1 : ℕ)) + debit (N+1)
```

### `E31.cost_total`

[line 1012](../../core/Sharp31.lean#L1012) · printed

```lean
theorem cost_total (N : ℕ) :
    (∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), rowCost s) ≤ 3*(N:ℝ)/2+1
```

### `E31.cutoff6`

[line 1038](../../core/Sharp31.lean#L1038) · printed

```lean
theorem cutoff6 (X : ℝ) (N : ℕ) (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hN : 6 ≤ N) :
    Real.sqrt (23*(2*(N:ℝ)+1)/16) + (3*(N:ℝ)/2+1) ≤ 2*Real.sqrt X
```

### `E31.one_closed`

[line 1051](../../core/Sharp31.lean#L1051) · printed

```lean
theorem one_closed (X : ℝ) (N : ℕ) (h : ℤ → ℂ)
    (hp : Function.Periodic h (1 : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hhi : 16*X < 23*((N:ℝ)+1)^2) (hN : 6 ≤ N) :
    ‖∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), ∑ k ∈ Icc ⌈lo X s⌉ ⌊hi X s⌋, row h s k‖ ≤ 2*Real.sqrt X
```

### `E31.Short.rectangle`

[line 1107](../../core/Sharp31.lean#L1107)

```lean
def rectangle (a b : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(a:ℤ)) a ×ˢ Icc (-(b:ℤ)) b
```

### `E31.Short.height`

[line 1110](../../core/Sharp31.lean#L1110)

```lean
def height (c : ℕ) : ℕ := if c = 1 then 23 else 6
```

### `E31.Short.width`

[line 1111](../../core/Sharp31.lean#L1111)

```lean
def width (c : ℕ) : ℕ := if c = 1 then 28 else 6
```

### `E31.Short.limit`

[line 1112](../../core/Sharp31.lean#L1112)

```lean
def limit (c : ℕ) : ℕ := if c = 1 then 827 else 63
```

### `E31.Short.box`

[line 1113](../../core/Sharp31.lean#L1113)

```lean
def box (c : ℕ) := rectangle (height c) (width c)
```

### `E31.Short.size`

[line 1115](../../core/Sharp31.lean#L1115)

```lean
theorem size (c : ℕ) : (box c).card < 4095
```

### `E31.Short.cover`

[line 1119](../../core/Sharp31.lean#L1119)

```lean
theorem cover {s k : ℤ} {D c : ℕ} (hd : D ≤ limit c)
    (hn : normRow s k ≤ (D:ℤ)) : (s,k) ∈ box c
```

### `E31.Short.prefixCount`

[line 1156](../../core/Sharp31.lean#L1156)

```lean
def prefixCount (z D : ℕ) : ℕ := z % 4096^(D+1) % 4095
```

### `E31.Short.decode`

[line 1159](../../core/Sharp31.lean#L1159) · printed

```lean
theorem decode {α : Type*} (S : Finset α) (hS : S.card < 4095)
    (f : α → ℕ) (D : ℕ) :
    prefixCount (∑ x ∈ S, 4096^f x) D =
      ∑ x ∈ S, if f x ≤ D then 1 else 0
```

### `E31.Short.accum`

[line 1196](../../core/Sharp31.lean#L1196)

```lean
def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accum f n + f n
```

### `E31.Short.accum_eq`

[line 1200](../../core/Sharp31.lean#L1200)

```lean
theorem accum_eq (f : ℕ → ℕ) (n : ℕ) : accum f n = ∑ i ∈ range n, f i
```

### `E31.Short.symmSum`

[line 1205](../../core/Sharp31.lean#L1205)

```lean
def symmSum (a : ℕ) (f : ℤ → ℕ) : ℕ :=
  accum (fun i => f ((i:ℤ) - a)) (2*a+1)
```

### `E31.Short.symm_eq`

[line 1208](../../core/Sharp31.lean#L1208)

```lean
theorem symm_eq (a : ℕ) (f : ℤ → ℕ) :
    symmSum a f = ∑ i ∈ Icc (-(a:ℤ)) a, f i
```

### `E31.Short.index`

[line 1222](../../core/Sharp31.lean#L1222)

```lean
def index (c r : ℕ) (t : ℤ) (x : ℤ × ℤ) : ℕ :=
  if x.1 % 2 = t ∧ (normRow x.1 x.2).toNat % c = r
    then (normRow x.1 x.2).toNat else limit c + 1
```

### `E31.Short.packed`

[line 1226](../../core/Sharp31.lean#L1226)

```lean
def packed (c r : ℕ) (t : ℤ) : ℕ :=
  symmSum (height c) fun s => symmSum (width c) fun k => 4096 ^ index c r t (s,k)
```

### `E31.Short.count`

[line 1229](../../core/Sharp31.lean#L1229)

```lean
def count (c D r : ℕ) (t : ℤ) : ℕ := prefixCount (packed c r t) D
```

### `E31.Short.count_eq`

[line 1231](../../core/Sharp31.lean#L1231)

```lean
theorem count_eq (c D r : ℕ) (t : ℤ) :
    count c D r t = ∑ x ∈ box c, if index c r t x ≤ D then 1 else 0
```

### `E31.Short.variation`

[line 1236](../../core/Sharp31.lean#L1236)

```lean
def variation (c D : ℕ) : ℕ :=
  accum (fun r => (count c D r 0 - count c D r 1) + (count c D r 1 - count c D r 0)) c
```

### `E31.Short.point`

[line 1239](../../core/Sharp31.lean#L1239)

```lean
private theorem point (c D : ℕ) (h : ℤ → ℂ) (hc : 0 < c) (hd : D ≤ limit c)
    (hp : ∀ i : ℕ, i ≤ D → h i = h (i % c : ℕ)) (x : ℤ × ℤ) :
    (if normRow x.1 x.2 ≤ (D:ℤ) then row h x.1 x.2 else 0) =
      ∑ r ∈ range c,
        (((if index c r 0 x ≤ D then 1 else 0 : ℕ) : ℂ) -
         ((if index c r 1 x ≤ D then 1 else 0 : ℕ) : ℂ)) * h r
```

### `E31.Short.total`

[line 1274](../../core/Sharp31.lean#L1274)

```lean
def total (D : ℕ) (h : ℤ → ℂ) : ℂ :=
  ∑ s ∈ Icc (-23:ℤ) 23, ∑ k ∈ Icc (-28:ℤ) 28,
    if normRow s k ≤ (D : ℤ) then row h s k else 0
```

### `E31.Short.total_eq`

[line 1278](../../core/Sharp31.lean#L1278)

```lean
theorem total_eq (c D : ℕ) (h : ℤ → ℂ) (hc : 0 < c) (hd : D ≤ limit c)
    (hp : ∀ i : ℕ, i ≤ D → h i = h (i % c : ℕ)) :
    total D h = ∑ r ∈ range c, ((count c D r 0 : ℂ) - count c D r 1) * h r
```

### `E31.Short.estimate`

[line 1301](../../core/Sharp31.lean#L1301)

```lean
theorem estimate (c D : ℕ) (h : ℤ → ℂ) (hc : 0 < c) (hd : D ≤ limit c)
    (hp : ∀ i : ℕ, i ≤ D → h i = h (i % c : ℕ)) (hw : ∀ n, ‖h n‖ ≤ 1) :
    ‖total D h‖ ≤ variation c D
```

### `E31.Short.check`

[line 1314](../../core/Sharp31.lean#L1314)

```lean
def check (c u : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => check c u i && decide (variation c (i+1)^2 ≤ 4*u^2*(i+1))
```

### `E31.Short.check_spec`

[line 1318](../../core/Sharp31.lean#L1318)

```lean
theorem check_spec {c u n : ℕ} (h : check c u n = true)
    {d : ℕ} (hd : 1 ≤ d) (hle : d ≤ n) : variation c d ^ 2 ≤ 4*u^2*d
```

### `E31.Short.one_ok`

[line 1331](../../core/Sharp31.lean#L1331) · printed

```lean
theorem one_ok : check 1 1 827 = true
```

### `E31.Short.two_ok`

[line 1332](../../core/Sharp31.lean#L1332) · printed

```lean
theorem two_ok : check 2 2 63 = true
```

### `E31.Short.three_ok`

[line 1333](../../core/Sharp31.lean#L1333) · printed

```lean
theorem three_ok : check 3 3 63 = true
```

### `E31.Short.many_ok`

[line 1334](../../core/Sharp31.lean#L1334) · printed

```lean
theorem many_ok : check 64 4 63 = true
```

### `E31.Short.periodic_mod`

[line 1336](../../core/Sharp31.lean#L1336)

```lean
theorem periodic_mod {c : ℕ} {h : ℤ → ℂ} (hp : Function.Periodic h (c:ℤ)) (i : ℕ) :
    h i = h (i % c : ℕ)
```

### `E31.Short.twenty_three`

[line 1341](../../core/Sharp31.lean#L1341) · printed

```lean
theorem twenty_three (n : ℕ) (hn : n ∈ Icc 1 23) :
    ((count 64 23 n 0 : ℤ) - count 64 23 n 1) =
      2 * (if n ∈ ({1,6,8,23} : Finset ℕ) then 1 else
        if n ∈ ({2,3,13,16} : Finset ℕ) then -1 else 0)
```

### `E31.finite_table`

[line 1351](../../core/Sharp31.lean#L1351) · printed

```lean
theorem finite_table (a : ℕ → ℝ)
    (hrec : ∀ h : ℤ → ℂ, (∑ n ∈ Icc 1 23, (2 * (a n : ℂ)) * h n) = total 23 h)
    (n : ℕ) (hn : n ∈ Icc 1 23) :
    a n = if n ∈ ({1,6,8,23} : Finset ℕ) then 1 else
        if n ∈ ({2,3,13,16} : Finset ℕ) then -1 else 0
```

### `E31.finite_cover`

[line 1372](../../core/Sharp31.lean#L1372) · printed

```lean
theorem finite_cover (s k : ℤ) (D : ℕ) (hd : D ≤ 827) (hn : normRow s k ≤ (D:ℤ)) :
    s ∈ Icc (-23:ℤ) 23 ∧ k ∈ Icc (-28:ℤ) 28
```

### `E31.finite_rows`

[line 1377](../../core/Sharp31.lean#L1377) · printed

```lean
theorem finite_rows (D c : ℕ) (h : ℤ → ℂ) (hD : 1 ≤ D) (hc : 0 < c)
    (hp : Function.Periodic h (c : ℤ)) (hw : ∀ n, ‖h n‖ ≤ 1)
    (hs : D ≤ 63 ∨ c = 1 ∧ D ≤ 827) :
    ‖∑ s ∈ Icc (-23:ℤ) 23, ∑ k ∈ Icc (-28:ℤ) 28,
      if normRow s k ≤ (D : ℤ) then row h s k else 0‖ ≤ 2 * c * Real.sqrt D
```

### `E31.Signed.S`

[line 1423](../../core/Sharp31.lean#L1423)

```lean
def S (a : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Icc 1 n, a j
```

### `E31.Signed.H`

[line 1424](../../core/Sharp31.lean#L1424)

```lean
def H (a : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Icc 1 n, a j / j
```

### `E31.Signed.energy`

[line 1425](../../core/Sharp31.lean#L1425)

```lean
def energy (a : ℕ → ℝ) (n : ℕ) := H a n - S a n / n + 2 / Real.sqrt n
```

### `E31.Signed.scalar`

[line 1427](../../core/Sharp31.lean#L1427) · printed

```lean
theorem scalar {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hs : s ≤ Real.sqrt x) :
    s / x - s / y ≤ 2 / Real.sqrt x - 2 / Real.sqrt y
```

### `E31.Signed.step`

[line 1443](../../core/Sharp31.lean#L1443)

```lean
theorem step {a : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (hs : S a n ≤ Real.sqrt n) :
    energy a (n+1) ≤ energy a n
```

### `E31.Signed.tail`

[line 1454](../../core/Sharp31.lean#L1454) · printed

```lean
theorem tail {a : ℕ → ℝ} {m N : ℕ} (hm : 0 < m) (h : m ≤ N)
    (hs : ∀ n, m ≤ n → S a n ≤ Real.sqrt n) :
    H a N ≤ H a m - S a m / m + 2 / Real.sqrt m - 1 / Real.sqrt N
```

### `E31.Signed.Initial`

[line 1466](../../core/Sharp31.lean#L1466)

```lean
def Initial (a : ℕ → ℝ) : Prop :=
  ∀ n ∈ Icc 1 23, a n = if n ∈ ({1,6,8,23} : Finset ℕ) then 1
    else if n ∈ ({2,3,13,16} : Finset ℕ) then -1 else 0
```

### `E31.Signed.eval23`

[line 1470](../../core/Sharp31.lean#L1470)

```lean
theorem eval23 {a : ℕ → ℝ} (hi : Initial a) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 23, a n * f n) =
      (f 1 + (f 6 + (f 8 + f 23))) - (f 2 + (f 3 + (f 13 + f 16)))
```

### `E31.Signed.values`

[line 1497](../../core/Sharp31.lean#L1497) · printed

```lean
theorem values {a : ℕ → ℝ} (hi : Initial a) :
    S a 23 = 0 ∧ H a 23 = 5201/14352
```

### `E31.Signed.small`

[line 1506](../../core/Sharp31.lean#L1506) · printed

```lean
theorem small {a : ℕ → ℝ} (hi : Initial a) {N : ℕ} (hn : N ≤ 23) :
    H a N ≤ 1
```

### `E31.Signed.signed_tail`

[line 1519](../../core/Sharp31.lean#L1519) · printed

```lean
theorem signed_tail {a : ℕ → ℝ} (hi : Initial a)
    (hs : ∀ n, 23 ≤ n → (∑ j ∈ Icc 1 n, a j) ≤ Real.sqrt n)
    {N : ℕ} (hn : 23 ≤ N) :
    (∑ j ∈ Icc 1 N, a j / j) ≤ 5201/14352 + 2 / Real.sqrt 23 - 1 / Real.sqrt N
```

### `E31.Signed.signed_bound`

[line 1528](../../core/Sharp31.lean#L1528) · printed

```lean
theorem signed_bound {a : ℕ → ℝ} (hi : Initial a)
    (hs : ∀ n, 23 ≤ n → (∑ j ∈ Icc 1 n, a j) ≤ Real.sqrt n)
    (N : ℕ) : (∑ j ∈ Icc 1 N, a j / j) ≤ 1
```

### `E31.radius`

[line 1552](../../core/Sharp31.lean#L1552) · printed

```lean
theorem radius (X : ℝ) (hx : 1 ≤ X) :
    ∃ N : ℕ, 23*(N:ℝ)^2 ≤ 16*X ∧ 16*X < 23*((N:ℝ)+1)^2
```

### `E31.twice_sharp`

[line 1561](../../core/Sharp31.lean#L1561) · printed

```lean
theorem twice_sharp (X : ℝ) (hx : 1 ≤ X) (c : ℕ) (hc : 0 < c)
    (h : ℤ → ℂ) (hp : Function.Periodic h (c:ℤ)) (hw : ∀ n, ‖h n‖ ≤ 1) :
    ‖∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, ((reps A n : ℂ) - (reps B n : ℂ)) * h n‖ ≤
      2 * c * Real.sqrt X
```

### `E31.signed`

[line 1591](../../core/Sharp31.lean#L1591)

```lean
def signed (n : ℕ) : ℝ := ((reps A n : ℝ) - (reps B n : ℝ))/2
```

### `E31.sharp`

[line 1593](../../core/Sharp31.lean#L1593) · printed

```lean
theorem sharp (X : ℝ) (hx : 1 ≤ X) (c : ℕ) (hc : 0 < c)
    (h : ℤ → ℂ) (hp : Function.Periodic h (c:ℤ)) (hw : ∀ n, ‖h n‖ ≤ 1) :
    ‖∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, (signed n : ℂ) * h n‖ ≤ c * Real.sqrt X
```

### `E31.initial`

[line 1612](../../core/Sharp31.lean#L1612) · printed

```lean
theorem initial : Signed.Initial signed
```

### `E31.sharp_one`

[line 1622](../../core/Sharp31.lean#L1622) · printed

```lean
theorem sharp_one (n : ℕ) (hn : 1 ≤ n) :
    |∑ i ∈ Icc 1 n, signed i| ≤ Real.sqrt n
```

### `E31.harmonic`

[line 1629](../../core/Sharp31.lean#L1629) · printed

```lean
theorem harmonic (n : ℕ) : (∑ i ∈ Icc 1 n, signed i / i) ≤ 1
```

### `E31.sharp_at_one`

[line 1632](../../core/Sharp31.lean#L1632) · printed

```lean
theorem sharp_at_one : |∑ i ∈ Icc 1 1, signed i| = Real.sqrt 1
```

### `E31.residue`

[line 1635](../../core/Sharp31.lean#L1635)

```lean
def residue (X : ℝ) (c r : ℕ) : ℝ :=
  ∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, if n % c = r then signed n else 0
```

### `E31.residue_l1`

[line 1638](../../core/Sharp31.lean#L1638) · printed

```lean
theorem residue_l1 (X : ℝ) (hx : 1 ≤ X) (c : ℕ) (hc : 0 < c) :
    ∑ r ∈ range c, |residue X c r| ≤ (c : ℝ) * Real.sqrt X
```
