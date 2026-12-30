import ResidualChance

/-! ## An exact finite public random seed from a cyclic shift

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Residual
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

open OrbArithmetic.Channel
variable {T Y : Type} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

variable {S : Type} {g : E → Y} {z : E → S} {M H : ℕ} {α : ℝ}

lemma shifted [NeZero H] (mh : M ≤ H) (i : Fin H) :
    (M:ℝ) / H ≤ ∑ r : Fin H,
        (1 / (H:ℝ)) * (if (r + i).val < M then (1:ℝ) else 0) := by
  let C := {s : Fin H // s.val < M}
  let u : Fin M → C := fun x => ⟨⟨x.val,x.isLt.trans_le mh⟩,x.isLt⟩
  have hi : Function.Injective u := by
    intro x y h
    have e := congrArg (fun a : C => a.val.val) h
    exact Fin.ext e
  have bound := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin] at bound
  let w (a : Fin H) : ℝ := if a.val < M then 1 else 0
  have e : (∑ r : Fin H, w (r+i)) = ∑ a : Fin H, w a :=
    Equiv.sum_comp (Equiv.addRight i) w
  rw [← Finset.mul_sum]
  change (M:ℝ) / H ≤ (1 / (H:ℝ)) * ∑ r, w (r+i)
  rw [e]
  unfold w
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,div_mul_eq_mul_div,one_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (by simpa only [C,Fintype.card_subtype] using bound)

theorem randomize (hm : 0 < M) (mh : M ≤ H) (score : α * H ≤ M) (c : E → Fin H)
    (read : ∀ u v, g u = g v → c u = c v → z u = z v) :
    Chance g z M α := by
  have hn := hm.trans_le mh
  have : NeZero H := ⟨hn.ne'⟩
  let ok (r : Fin H) := {u : E | (r + c u).val < M}
  let reply (r : Fin H) (u : E) : Fin M :=
    if h : (r + c u).val < M then ⟨_,h⟩ else ⟨0,hm⟩
  refine ⟨Fin H,inferInstance,fun _ => 1/H,reply,ok,⟨fun _ => by positivity,?_⟩,?_,?_⟩
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  · intro r u v hu hv hg hc
    apply read u v hg
    change (r + c u).val < M at hu
    change (r + c v).val < M at hv
    simp only [reply,dite_eq_left hu,dite_eq_left hv] at hc
    have he := congrArg (fun a : Fin M => a.val) hc
    have hr : r + c u = r + c v := Fin.ext he
    exact add_left_cancel hr
  · intro u
    apply ((le_div_iff₀ (by positivity : (0:ℝ)<H)).mpr score).trans
    apply (shifted mh (c u)).trans
    unfold average
    apply Finset.sum_le_sum
    intro r _
    by_cases h : (r + c u).val < M <;> simp [win,ok,h]

#print axioms shifted
#print axioms randomize
end OrbArithmetic.Residual
