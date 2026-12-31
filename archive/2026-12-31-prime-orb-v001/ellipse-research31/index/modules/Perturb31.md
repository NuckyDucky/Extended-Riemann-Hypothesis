# Perturb31

[Back to the index](../README.md)

Current source · `a9815783d35b19e7f61f5b40afb9a6f60f4a33ca8f30e2161175dbc9dd0a4f7b`

7 source declarations · 6 axiom reports per check

## Producer checks

* [review-session/growing/lean/Perturb31.lean](../../review-session/growing/lean/Perturb31.lean) · latest for this path
  * [Log](../../review-session/growing/lean/Perturb2.log) · 0 warnings
  * Receipt SHA256 `39c642bea25fe73f4ab2db3598af5d70dc321aef53a362ba4035e10b79ae7294`
  * Object SHA256 `be8761dd6469c0a291b9e7b3dfa55ab8fa1980ef25c9fda3af6427adbdefe7f3`

## Direct imports

* [Growing31](Growing31.md)

The JSON records first-resolved paths and hashes per check.

## Source declarations

These are source statements. Section variables are shown as written, including variables that Lean may omit. The printed label marks an explicit axiom report in the producer log.

### `SuperZeta.UnitGrid31.Energy`

[line 7](../../review-session/growing/lean/Perturb31.lean#L7)

```lean
def Energy (ρ : ℝ) (f : ℕ → ℂ) : Prop :=
  Summable (fun k : ℕ => ‖(ρ:ℂ)^k * f k‖^2)
```

### `SuperZeta.UnitGrid31.Energy.plus`

[line 10](../../review-session/growing/lean/Perturb31.lean#L10) · printed

```lean
theorem Energy.plus {ρ : ℝ} {f g : ℕ → ℂ} (hf : Energy ρ f) (hg : Energy ρ g) :
    Energy ρ (fun k => f k + g k)
```

### `SuperZeta.UnitGrid31.Energy.shift_mul`

[line 20](../../review-session/growing/lean/Perturb31.lean#L20) · printed

```lean
theorem Energy.shift_mul {ρ : ℝ} {f : ℕ → ℂ} (hf : Energy ρ f) (hp : 0 < ρ)
    (i : ℕ) (a : ℂ) : Energy ρ (fun k => a*f (k+i))
```

### `SuperZeta.UnitGrid31.Energy.filtered`

[line 31](../../review-session/growing/lean/Perturb31.lean#L31) · printed

```lean
theorem Energy.filtered {ρ : ℝ} {f : ℕ → ℂ} (hf : Energy ρ f) (hp : 0 < ρ)
    (P : Polynomial ℂ) : Energy ρ (act P f)
```

### `SuperZeta.UnitGrid31.act_add`

[line 41](../../review-session/growing/lean/Perturb31.lean#L41) · printed

```lean
theorem act_add (P : Polynomial ℂ) (f g : ℕ → ℂ) :
    act P (fun k => f k + g k) = fun k => act P f k + act P g k
```

### `SuperZeta.UnitGrid31.perturb_iff`

[line 46](../../review-session/growing/lean/Perturb31.lean#L46) · printed

```lean
theorem perturb_iff (P : Polynomial ℂ) (f g : ℕ → ℂ) {ρ : ℝ} (hp : 0 < ρ)
    (hg : Energy ρ g) :
    Energy ρ (act P (fun k => f k + g k)) ↔ Energy ρ (act P f)
```

### `SuperZeta.UnitGrid31.perturbed_interval`

[line 58](../../review-session/growing/lean/Perturb31.lean#L58) · printed

```lean
theorem perturbed_interval (P : Polynomial ℂ) (ρ : ℝ) (r : ℕ) (g : ℕ → ℂ)
    (hr : 0 < r)
    (hl : 1 / ‖node 1 (r-1)‖ ≤ ρ) (hu : ρ < 1 / ‖node 1 r‖)
    (hg : Summable (fun k : ℕ => ‖(ρ:ℂ)^k * g k‖^2)) :
    Summable (fun k : ℕ => ‖(ρ:ℂ)^k * act P (fun l => data l + g l) k‖^2) ↔
      ∀ j < r, P.eval (node 1 j) = 0
```
