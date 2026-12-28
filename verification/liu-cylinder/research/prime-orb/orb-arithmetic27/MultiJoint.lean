import MultiLower

/-! ## Simultaneous activation with different reserves and supported tags

Adapts OpenAI math Activation/Gain/Global, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Simultaneous
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open Activation Activation.Gain
open scoped Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K L : Type} [Field K] [NumberField K]
variable {V : View Plane L} {S T : Sensors (𝓞 K) L}
variable {peak goal ε : ℝ} {d u : T.I → ℝ}

variable [Sensors.Law] [Mask.Law] [Finite L] [Nonempty L] {A : Type} [Field A] [IsAlgClosed A]
    {H : ColdPrice A} {i : K →+* A} {U h x y : ℝ} {r p : T.I → ℝ}

open scoped Classical

open OrbArithmetic.Level
open Real

theorem step (heat : Thermal) (hPF : H.ProductFormulaAt i)
    (old : S.Charged V (H.global i) U) (hU : 0 ≤ U) (hh : 0 ≤ h)
    (hr : ∀ j, 1 ≤ r j) (hp : 0 < peak)
    (hw : ∀ j l, WidthLE (T.z j l) h)
    (window : ∀ j, (T.tent j).Window (d j) (u j) (p j))
    (gain : ∀ x : ℝ, 0 ≤ x → ∀ j, Gains (S ++ T.lower (fun _ => x)) V (T.z j)
      ((T.tent j).lower x) (d j) (u j) (h+r j))
    (top : ∀ j, p j ≤ peak)
    (D : Finset T.I) (hx : 0 ≤ x) (hy : x ≤ y) (gone : ∀ j ∉ D, p j ≤ x) :
    level S T V H i x - level S T V H i y ≤
      (y-x)*(U+4*∑ j ∈ D, exp (-(r j-1))/d j) := by
  have hy' : Supported (T.lower (fun _ => x)) (subfamily T D x) := by
    intro j
    by_cases hj : j ∈ D
    · exact .inr ⟨⟨j,hj⟩,rfl,fun _ => le_max_left ..⟩
    · refine .inl (fun v => ?_)
      change ((T.tent j).lower x).W v ≤ 0
      rw [Tent.W_lower,max_eq_left hx]
      exact sub_nonpos.mpr (((window j).bound v).le.trans (gone j hj))
  have hc := lower (T := subfamily T D x) (d := fun j => d j.val)
    (u := fun j => u j.val) (r := fun j => r j.val) heat hPF old hU hh (fun j => hr j.val)
    hp (sub_nonneg.mpr hy)
    (fun j => hw j.val) (fun j => window_at (window j.val) (top j.val) hx)
    hy' (fun j => gain x hx j.val)
  refine (sub_le_sub (covered D hx (fun j => (window j).bound) gone) (shifted D hx hy)).trans ?_
  rw [← D.sum_attach (fun j => exp (-(r j-1))/d j)]
  exact hc

theorem joint (heat : Thermal) (hPF : H.ProductFormulaAt i)
    (old : S.Charged V (H.global i) U) (hU : 0 ≤ U) (hh : 0 ≤ h)
    (hr : ∀ j, 1 ≤ r j) (hp : 0 < peak)
    (hw : ∀ j l, WidthLE (T.z j l) h)
    (window : ∀ j, (T.tent j).Window (d j) (u j) (p j))
    (gain : ∀ x : ℝ, 0 ≤ x → ∀ j, Gains (S ++ T.lower (fun _ => x)) V (T.z j)
      ((T.tent j).lower x) (d j) (u j) (h+r j))
    (top : ∀ j, p j ≤ peak)
    (pos : ∀ j, 0 ≤ p j) :
    (S ++ T).bar V (H.global i) ≤ S.bar V (H.global i) + peak*U +
      4 * ∑ j, exp (-(r j-1)) * (p j / d j) := by
  have exhausted : ∀ x, 0 ≤ x → (∀ j, p j ≤ x) →
      level S T V H i x ≤ S.bar V (H.global i) := by
    intro x hx small
    exact S.bar_append_le (T := T.lower (fun _ => x)) V (H.global i) (fun j s => by
      change ((T.tent j).lower x).W s ≤ 0
      rw [Tent.W_lower,max_eq_left hx]
      exact sub_nonpos.mpr (((window j).bound s).le.trans (small j)))
  let a j := d j * exp (r j-1)
  have ident (j : T.I) (v : ℝ) : v / a j = exp (-(r j-1)) * (v / d j) := by
    simp only [a, exp_neg,div_eq_mul_inv, mul_inv]
    ring
  have part (D : Finset T.I) (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) (gone : ∀ j ∉ D, p j ≤ x) :
      level S T V H i x - level S T V H i y ≤
        (y-x)*(U + 4 * ∑ j ∈ D, 1 / a j) := by
    simp_rw [ident,mul_one_div]
    exact step heat hPF old hU hh hr hp hw window gain top D hx hy gone
  have z := telescope (level S T V H i) p a (c := 4) hU top exhausted part
    Finset.univ 0 le_rfl hp.le (fun j _ => pos j) (by simp)
  simpa only [level,Sensors.lower_zero,sub_zero,ident] using z

#print axioms step
#print axioms joint
end OrbArithmetic.Simultaneous
