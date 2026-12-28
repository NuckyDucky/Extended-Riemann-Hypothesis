import WidthStep

/-! ## A finite price independent of the aspect ratio -/
noncomputable section
namespace OrbArithmetic.Width
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}
variable {j m : ℕ} {w x y c t p : ℝ}

variable [Mask.Law] [Sensors.Law] [Finite L] [Nonempty L] {g : Gal(K/ℚ)} {U : ℝ}

theorem Supports.all_levels (supply : Supports s g V S T z B j h b w)
    (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i)
    (old : T.Charged V (H.global i) U) (hU : 0 ≤ U)
    (ha : 0 < a) (hb : 0 < b) (m : ℕ) (limit : a ≤ span b w m) :
    (T ++ deck z ha hb (span b w m-a)).bar V (H.global i) ≤
      T.bar V (H.global i) + (b-span b w m)*U + n*(4*w^2+2)*2*(1-decay m) := by
  induction m with
  | zero =>
    rw [span_zero] at limit ⊢
    simpa [decay] using folded V (H.global i) T z ha hb limit
  | succ m ih =>
    have earlier := ih (limit.trans (span_anti hb supply.st.1 (Nat.le_succ m)))
    have price := supply.step heat hPF old hU ha hb m limit
    have nonneg : 0 ≤ (n:ℝ)*(4*w^2+2) := by positivity
    linarith only [earlier,price,mul_le_mul_of_nonneg_left (decay_next m) nonneg]

theorem Supports.direct (supply : Supports s g V S T z B j h b w)
    (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i)
    (old : T.Charged V (H.global i) U) (hU : 0 ≤ U)
    (hb : 0 < b) {ε : ℝ} (he : 0 < ε) :
    ∃ (W : Sensors (𝓞 K) L) (a : ℝ) (ha : 0 < a), a ≤ ε ∧
      Preserves T W ∧ (∀ l, W.Has (z l) (broad ha hb)) ∧
      W.bar V (H.global i) ≤ T.bar V (H.global i) + b*U + n*(8*w^2+4) := by
  obtain ⟨m,hm⟩ := span_small b supply.st.1 he
  have ha := span_pos hb supply.st.1 m
  let D := deck z ha hb 0
  refine ⟨T ++ D,_,ha,hm,fun _ _ h => h.inl D,?_,?_⟩
  · intro l
    have hw := (D.has l).inr T
    change (T ++ D).Has (z l) ((broad ha hb).lower 0) at hw
    rwa [Tent.lower_zero] at hw
  · have charge := supply.all_levels heat hPF old hU ha hb m le_rfl
    rw [sub_self] at charge
    have fee : 0 ≤ (n:ℝ)*(4*w^2+2)*decay m := by have := decay_pos m; positivity
    unfold D
    linarith only [charge,fee,mul_nonneg ha.le hU]

#print axioms Supports.all_levels
#print axioms Supports.direct
end OrbArithmetic.Width
