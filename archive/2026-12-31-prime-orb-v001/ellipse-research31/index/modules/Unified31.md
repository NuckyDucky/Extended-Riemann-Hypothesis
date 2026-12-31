# Unified31

[Back to the index](../README.md)

Current source · `716246bec1c60beef7cdfeda7b07a348fa937922c34cbfe4181b49e85db80a46`

8 source declarations · 6 axiom reports per check

## Producer checks

* [review-session/growing/unified/Unified31.lean](../../review-session/growing/unified/Unified31.lean) · latest for this path
  * [Log](../../review-session/growing/unified/Check1.log) · 1 warnings
  * Receipt SHA256 `eca9a88dbbff0f9080056916563327168f31b3980db45786047df12a815ade0e`
  * Object SHA256 `c4bebc2c11468b74c72552faa199dd1335d0422c114bec0e49c62c467f9627c6`

## Direct imports

* [Observed31](Observed31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.UnitGrid31.H`

[line 8](../../review-session/growing/unified/Unified31.lean#L8)

```lean
def H (q : ℂ) : ℂ :=
  if h : ∃ r : ℕ, ‖q‖ * ‖node 1 r‖ < 1 then G (Nat.find h) q else 0
```

### `SuperZeta.UnitGrid31.observedH`

[line 11](../../review-session/growing/unified/Unified31.lean#L11)

```lean
def observedH (e : ℕ → ℂ) (q : ℂ) := H q + ∑' k, e k * q^k
```

### `SuperZeta.UnitGrid31.H_eq_G`

[line 13](../../review-session/growing/unified/Unified31.lean#L13) · printed

```lean
theorem H_eq_G {r : ℕ} {q : ℂ} (h : ‖q‖ * ‖node 1 r‖ < 1) :
    H q = G r q
```

### `SuperZeta.UnitGrid31.H_germ`

[line 19](../../review-session/growing/unified/Unified31.lean#L19) · printed

```lean
theorem H_germ {r : ℕ} {q : ℂ} (h : ‖q‖ * ‖node 1 r‖ < 1) :
    H =ᶠ[𝓝 q] G r
```

### `SuperZeta.UnitGrid31.H_origin`

[line 25](../../review-session/growing/unified/Unified31.lean#L25) · printed

```lean
theorem H_origin {q : ℂ} (hq : ‖q‖ * ‖node 1 0‖ < 1) :
    HasSum (fun k : ℕ => data k * q^k) (H q)
```

### `SuperZeta.UnitGrid31.H_mean`

[line 35](../../review-session/growing/unified/Unified31.lean#L35) · printed

```lean
theorem H_mean {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    Real.circleAverage H 0 ρ = Real.circleAverage (G r) 0 ρ
```

### `SuperZeta.UnitGrid31.observedH_mean`

[line 42](../../review-session/growing/unified/Unified31.lean#L42) · printed

```lean
theorem observedH_mean (e : ℕ → ℂ) {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    Real.circleAverage (observedH e) 0 ρ = Real.circleAverage (observedG e r) 0 ρ
```

### `SuperZeta.UnitGrid31.unified_recovery`

[line 50](../../review-session/growing/unified/Unified31.lean#L50) · printed

```lean
theorem unified_recovery :
    (∀ᶠ q : ℂ in 𝓝 0, HasSum (fun k : ℕ => data k * q^k) (H q)) ∧
    (∀ r : ℕ, ∀ q : ℂ, ‖q‖ * ‖node 1 r‖ < 1 → H q = G r q) ∧
    (∀ j : ℕ, ∃ ρ σ : ℝ, 0 < ρ ∧ ρ < σ ∧ Annulus j ρ ∧ Annulus (j+1) σ ∧
      (Real.circleAverage H 0 ρ - Real.circleAverage H 0 σ)^(-2:ℤ) = upper j ∧
      ∀ e : ℕ → ℂ, Summable (fun k => ‖e k‖ * σ^k) →
        (Real.circleAverage (observedH e) 0 ρ -
          Real.circleAverage (observedH e) 0 σ)^(-2:ℤ) = upper j)
```
