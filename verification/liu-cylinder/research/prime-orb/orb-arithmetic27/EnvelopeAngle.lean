import EnvelopeRest

/-! ## Comparing low copying widths to the angular budget

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Envelope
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

variable {α ℓ : ℝ}

lemma width_nonneg (t : Low Q E) : 0 ≤ widthAt α ℓ t :=
  sub_nonneg.mpr (Cell.width_mono le_sup_left)

/-- Homothetic comparison of the increase at depth D with the one at 2v. -/
lemma angular_cost (t : Low Q E) (ha : 0 ≤ α) (hl : 0 < ℓ) :
    widthAt α ℓ t ≤ depth α ℓ t / (2*t.v) *
      ∫ P : Plane, max (2*t.v*P 0 - t.cell.support P) 0 ∂angular := by
  let r := depth α ℓ t / (2*t.v)
  have hv := t.v_pos
  have hd : 0 ≤ depth α ℓ t := le_min hv.le (div_nonneg (mul_nonneg ha hl.le) t.s_pos.le)
  have hr : 0 ≤ r := div_nonneg hd (by positivity)
  have h₁ : r ≤ 1 := (div_le_one (by positivity : 0 < 2*t.v)).mpr
    ((min_le_left ..).trans (by linarith))
  have hr' : r*(2*t.v) = depth α ℓ t := div_mul_cancel₀ _ (by positivity)
  rw [widthAt,Cell.width_sup_seg_sub,← integral_const_mul]
  apply integral_mono (Continuous.integrable_angular (by fun_prop))
    (Continuous.integrable_angular (by fun_prop))
  intro P
  dsimp only
  rw [site,real_inner_smul_left,axis_inner,← hr',mul_div_cancel_right₀ _ (by positivity : (2:ℝ)*t.v ≠ 0)]
  change max (r * (2*t.v) * P 0 - t.cell.support P) 0 ≤
    r * max (2*t.v*P 0 - t.cell.support P) 0
  refine max_le (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left ..) hr))
    (mul_nonneg hr (le_max_right ..))
  linear_combination mul_le_mul_of_nonneg_right h₁ (t.cell.support_nonneg_apply P)

lemma unit_bound (t : Low Q E) (ha : 0 ≤ α) (hl : 0 < ℓ) :
    widthAt α ℓ t * (1+t.h) ≤ α*ℓ/2 * t.budget := by
  have hv := t.v_pos
  have h := t.h_nonneg
  let I := ∫ P : Plane, max (2*t.v*P 0 - t.cell.support P) 0 ∂angular
  have hi : 0 ≤ I := integral_nonneg fun _ => le_max_right ..
  have hD : depth α ℓ t ≤ α*ℓ/t.s := min_le_right ..
  calc
    _ ≤ depth α ℓ t / (2*t.v) * I * (1+t.h) :=
      mul_le_mul_of_nonneg_right (angular_cost _ ha hl) (by positivity)
    _ ≤ (α*ℓ/t.s) / (2*t.v) * I * (1+t.h) := by gcongr
    _ = _ := by rw [Low.budget];unfold I;ring

lemma full_bound [Finite E] [Nonempty E] (t : Low Q E) :
    log (fullCount t) ≤ Module.finrank ℚ K * log 3 * (1+t.h) := by
  let c : Set.range t.x → WidthBox K t.h :=
    fun u => ⟨u.1,by obtain ⟨x,e,rfl⟩ := u;exact t.width e⟩
  have hc : Function.Injective c := fun _ _ e => Subtype.ext (congrArg (fun z : WidthBox K t.h => z.val) e)
  have hp : 0 < fullCount t := Nat.card_pos
  refine (log_le_log (by positivity : 0 < (fullCount t:ℝ))
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective c hc))).trans
      ((log_card_widthBox_le K t.h_nonneg).trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr exp_one_lt_three.le
  linear_combination mul_le_mul_of_nonneg_right h t.h_nonneg

#print axioms angular_cost
#print axioms unit_bound
#print axioms full_bound
end OrbArithmetic.Envelope
