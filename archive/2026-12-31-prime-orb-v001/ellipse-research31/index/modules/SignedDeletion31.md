# SignedDeletion31

[Back to the index](../README.md)

Current source · `8e741d5f6b7d9d46ac624db71be89f27bcbfc1cea4046a792fac513bed06e0f4`

4 source declarations · 4 axiom reports per check

## Producer checks

* [delete/SignedDeletion31.lean](../../delete/SignedDeletion31.lean) · latest for this path
  * [Log](../../delete/Signed2.log) · 0 warnings
  * Receipt SHA256 `798c55319508a698526c9bf8d7a20be359422481ddc7310cba0f220eb0423e63`
  * Object SHA256 `94f89c00be59db71a6ff5f749cbbd09b6f8d6342477d69a07a04ed2925cdb16c`

## Direct imports

* [FreeMask31](FreeMask31.md)
* `EllipseInverse`

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.Deletion.signed_delete`

[line 7](../../delete/SignedDeletion31.lean#L7) · printed

```lean
theorem signed_delete (D n : ℕ) :
    (cut (supported D) (invCoeff true) * coeff true) n =
      if n.Coprime D then coeff true n else 0
```

### `E31.Deletion.signed_bound`

[line 13](../../delete/SignedDeletion31.lean#L13) · printed

```lean
theorem signed_bound (hs : Sharp (coeff true)) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {c : ℕ} (hc : 0 < c) {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ))
    (hh : ∀ n, ‖h n‖ ≤ 1) (N : ℕ) :
    ‖∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime (∏ p ∈ P, p)), (coeff true n : ℂ) * h n‖ ≤
      c * Real.sqrt N * ∏ p ∈ P, (1 + |coeff true p| / (Real.sqrt p * Nat.gcd c p)
        + |coeff false p - 1| / ((p:ℝ) * Nat.gcd c (p^2)))
```

### `E31.Deletion.signed_free`

[line 32](../../delete/SignedDeletion31.lean#L32) · printed

```lean
theorem signed_free (hs : Sharp (coeff true))
    (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQ : ∀ p ∈ Q, Nat.Prime p) {c : ℕ} (hc : 0 < c) (hd : ∀ p ∈ Q, p ∣ c)
    {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ)) (hh : ∀ n, ‖h n‖ ≤ 1)
    {X : ℝ} (hX : 0 ≤ X) :
    ‖∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n => n.Coprime (∏ p ∈ P, p) ∧ n.Coprime (∏ p ∈ Q, p)),
        (coeff true n : ℂ) * h n‖ ≤
      c * Real.sqrt X * ∑ d ∈ ((∏ p ∈ P, p)^2).divisors.filter (fun d => d ≤ ⌊X⌋₊),
        cost c (invCoeff true) d
```

### `E31.Deletion.ramified`

[line 46](../../delete/SignedDeletion31.lean#L46) · printed

```lean
theorem ramified : coeff false 23 - 1 = 0
```
