# FreeMask31

[Back to the index](../README.md)

Current source · `2e36ccd393bbb40226a0723dd87b2be9586fd5ca15f85a515ef60b2de723df70`

6 source declarations · 5 axiom reports per check

## Producer checks

* [basemask/FreeMask31.lean](../../basemask/FreeMask31.lean) · latest for this path
  * [Log](../../basemask/Mask.log) · 0 warnings
  * Receipt SHA256 `a9b8baa6dd87fb4bb5375496f50d979927f2a0f1e431a8687b252b4458b5ecc9`
  * Object SHA256 `38dbc37d89cc33f57b419e4429f260256c88beaf386776b9eac643e1e7bfc0dc`
* [delete/FreeMask31.lean](../../delete/FreeMask31.lean) · latest for this path
  * [Log](../../delete/Mask3.log) · 0 warnings
  * Receipt SHA256 `53bf32d50d0565743ea4f765d569d3748291e37527900ab30d20b728c4e01a0c`
  * Object SHA256 `38dbc37d89cc33f57b419e4429f260256c88beaf386776b9eac643e1e7bfc0dc`

## Direct imports

* [Deletion31](Deletion31.md)
* `Mathlib.Algebra.Order.Floor.Semiring`
* `Mathlib.Algebra.Order.Archimedean.Real.Basic`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Deletion.mask`

[line 10](../../basemask/FreeMask31.lean#L10)

```lean
def mask (Q : Finset ℕ) (h : ℤ → ℂ) (n : ℤ) :=
  if ∀ p ∈ Q, ¬(p : ℤ) ∣ n then h n else 0
```

### `E31.Deletion.mask_period`

[line 13](../../basemask/FreeMask31.lean#L13) · printed

```lean
theorem mask_period {Q : Finset ℕ} {h : ℤ → ℂ} {c : ℕ}
    (hQ : ∀ p ∈ Q, p ∣ c) (hp : Function.Periodic h (c : ℤ)) :
    Function.Periodic (mask Q h) (c : ℤ)
```

### `E31.Deletion.mask_le`

[line 25](../../basemask/FreeMask31.lean#L25) · printed

```lean
theorem mask_le (Q : Finset ℕ) {h : ℤ → ℂ} (hh : ∀ n, ‖h n‖ ≤ 1) (n : ℤ) :
    ‖mask Q h n‖ ≤ 1
```

### `E31.Deletion.mask_eq`

[line 32](../../basemask/FreeMask31.lean#L32) · printed

```lean
theorem mask_eq {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) (h : ℤ → ℂ) (n : ℕ) :
    mask Q h n = if n.Coprime (∏ p ∈ Q, p) then h n else 0
```

### `E31.Deletion.mask_sum`

[line 40](../../basemask/FreeMask31.lean#L40) · printed

```lean
theorem mask_sum {P Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p)
    (a : ArithmeticFunction ℝ) (h : ℤ → ℂ) (N : ℕ) :
    (∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime (∏ p ∈ P, p) ∧ n.Coprime (∏ p ∈ Q, p)),
        (a n : ℂ) * h n) =
    partialSum (cut (fun n => n.Coprime (∏ p ∈ P, p)) a) (mask Q h) N
```

### `E31.Deletion.free_mask`

[line 58](../../basemask/FreeMask31.lean#L58) · printed

```lean
theorem free_mask {a b : ArithmeticFunction ℝ} (ha : a.IsMultiplicative)
    (hb : b.IsMultiplicative) (hi : b*a = 1)
    (hdeg : ∀ p : ℕ, p.Prime → ∀ j : ℕ, b (p^(j+3)) = 0)
    (hs : Sharp a) (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ p ∈ Q, Nat.Prime p) {c : ℕ} (hc : 0 < c) (hd : ∀ p ∈ Q, p ∣ c)
    {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ)) (hh : ∀ n, ‖h n‖ ≤ 1)
    {X : ℝ} (hX : 0 ≤ X) :
    ‖∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n => n.Coprime (∏ p ∈ P, p) ∧ n.Coprime (∏ p ∈ Q, p)),
        (a n : ℂ) * h n‖ ≤
      c * Real.sqrt X * ∑ d ∈ ((∏ p ∈ P, p)^2).divisors.filter (fun d => d ≤ ⌊X⌋₊),
        cost c b d
```
