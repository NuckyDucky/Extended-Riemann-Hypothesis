# Joint31

[Back to the index](../README.md)

Current source · `7e4addf85259fff47b3f0480a022a3bea0c4b892446c619ab08f39f4875a8536`

11 source declarations · 10 axiom reports per check

## Producer checks

* [joint/Joint31.lean](../../joint/Joint31.lean) · latest for this path
  * [Log](../../joint/CheckPinned.log) · 0 warnings
  * Receipt SHA256 `851d71054ddc936c696ce74b8e92f727a7c4e44f524e07e770dcb2b9f3d26af9`
  * Object SHA256 `825965063265e2545c15e27609efe13efe8de96e149f0e8bf29ea13eb0335eda`
* [joint/Joint31.lean](../../joint/Joint31.lean) · earlier check of this source
  * [Log](../../joint/Check1.log) · 0 warnings
  * Receipt SHA256 `902bf6b2917f75fa3e72435b5917e5d953aaf7d900f9a302f9edf7fabf088bd1`
  * Object SHA256 `825965063265e2545c15e27609efe13efe8de96e149f0e8bf29ea13eb0335eda`

## Direct imports

* [Sharp31](Sharp31.md)
* [Mass31](Mass31.md)
* [Cube31](Cube31.md)
* [Mixture31](Mixture31.md)
* [SignedDeletion31](SignedDeletion31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `E31.signed_at`

[line 12](../../joint/Joint31.lean#L12) · printed

```lean
theorem signed_at {n : ℕ} (hn : 1 ≤ n) : coeff true n = signed n
```

### `E31.periodic_actual`

[line 16](../../joint/Joint31.lean#L16) · printed

```lean
theorem periodic_actual : Box.PeriodicBound (coeff true)
```

### `E31.sharp_actual`

[line 24](../../joint/Joint31.lean#L24) · printed

```lean
theorem sharp_actual : Deletion.Sharp (coeff true)
```

### `E31.harmonic_actual`

[line 27](../../joint/Joint31.lean#L27) · printed

```lean
theorem harmonic_actual (N : ℕ) : Box.H (coeff true) N ≤ 1
```

### `E31.inverse_harmonic`

[line 33](../../joint/Joint31.lean#L33) · printed

```lean
theorem inverse_harmonic {D : ℕ} (hd : 1 ≤ D) :
    Box.H u D ^ 3 ≤ (5401/2520 : ℝ)^2 *
      (1 + 6*Real.log D + 9/2*(Real.log D)^2)
```

### `E31.optimal_mixture`

[line 39](../../joint/Joint31.lean#L39) · printed

```lean
theorem optimal_mixture (v w : ℕ) :
    (∀ n, (u^(v+w)) n ≤ (coeff false ^ v * coeff true ^ w) n) ↔ 2*w ≤ v
```

### `E31.deletion`

[line 43](../../joint/Joint31.lean#L43) · printed

```lean
theorem deletion (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {c : ℕ} (hc : 0 < c) {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ))
    (hh : ∀ n, ‖h n‖ ≤ 1) {X : ℝ} (hx : 0 ≤ X) :
    ‖∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n => n.Coprime (∏ p ∈ P, p)), (coeff true n : ℂ) * h n‖ ≤
      c * Real.sqrt X * ∏ p ∈ P, (1 + |coeff true p| / (Real.sqrt p * Nat.gcd c p)
        + |Eps.epsilon p| / ((p:ℝ) * Nat.gcd c (p^2)))
```

### `E31.squarefree`

[line 58](../../joint/Joint31.lean#L58)

```lean
def squarefree (n : ℕ) : ℝ := Box.q (invCoeff true) (coeff true) n
```

### `E31.sqrt_floor`

[line 60](../../joint/Joint31.lean#L60) · printed

```lean
theorem sqrt_floor {X : ℝ} (hx : 1 ≤ X) :
    1 ≤ ⌊Real.sqrt X⌋₊ ∧ ⌊Real.sqrt X⌋₊^2 ≤ ⌊X⌋₊ ∧
      ⌊X⌋₊ < (⌊Real.sqrt X⌋₊+1)^2
```

### `E31.squarefree_reduced`

[line 71](../../joint/Joint31.lean#L71) · printed

```lean
theorem squarefree_reduced {X : ℝ} (hx : 1 ≤ X)
    {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ) (hp : Function.Periodic h (c:ℤ)) (hw : ∀ n, ‖h n‖ ≤ 1) :
    ‖Box.W squarefree h ⌊X⌋₊‖ ≤ c * Real.sqrt X *
      ∑ d ∈ Icc 1 ⌊Real.sqrt X⌋₊, |invCoeff true d| / (d * (c.gcd (d^2) : ℝ))
```

### `E31.squarefree_bound`

[line 81](../../joint/Joint31.lean#L81) · printed

```lean
theorem squarefree_bound {X : ℝ} (hx : 1 ≤ X)
    {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ) (hp : Function.Periodic h (c:ℤ)) (hw : ∀ n, ‖h n‖ ≤ 1) :
    ‖Box.W squarefree h ⌊X⌋₊‖ ^ 3 ≤ (c * Real.sqrt X)^3 *
      ((5401/2520 : ℝ)^2 * (1 + 6*Real.log ⌊Real.sqrt X⌋₊ + 9/2*(Real.log ⌊Real.sqrt X⌋₊)^2))
```
