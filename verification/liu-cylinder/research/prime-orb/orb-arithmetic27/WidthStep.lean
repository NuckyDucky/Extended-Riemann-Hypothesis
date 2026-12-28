import WidthSpan

/-! ## Cost of one level and the empty initial profile -/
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

theorem Supports.step (supply : Supports s g V S T z B j h b w)
    (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i)
    (old : T.Charged V (H.global i) U) (hU : 0 ≤ U)
    (ha : 0 < a) (hb : 0 < b) (m : ℕ) (limit : a ≤ span b w (m+1)) :
    (T ++ deck z ha hb (span b w (m+1)-a)).bar V (H.global i) ≤
      (T ++ deck z ha hb (span b w m-a)).bar V (H.global i) +
      (span b w m - span b w (m+1))*U + n*(4*w^2+2)*decay m := by
  have anti := span_anti hb supply.st.1
  have sub : span b w (m+1) ≤ span b w m := anti (Nat.le_succ m)
  have bound : span b w (m+1) ≤ b := by simpa using anti (Nat.zero_le (m+1))
  have h := supply.shift heat hPF old hU ha hb (sub_nonneg.mpr limit)
    (by linarith only [bound]) (sub_le_sub sub (le_refl a)) m
  rw [show a+(span b w (m+1)-a)=span b w (m+1) by ring,sub_sub_sub_cancel_right] at h
  have z := span_bill (n:=n) hb supply.st.1 m
  linarith only [h,z]

omit [NumberField K] [IsAlgClosed A] [Mask.Law] in
lemma folded (V : View Plane L) (P : Pricing (𝓞 K) A)
    (T : Sensors (𝓞 K) L) (z : Fin n → L → 𝓞 K)
    (ha : 0 < a) (hb : 0 < b) (ab : a ≤ b) :
    (T ++ deck z ha hb (b-a)).bar V P ≤ T.bar V P := by
  apply Sensors.Law.mono
  rintro (l|l)
  · exact .inr ⟨_,T.has l,fun _ => le_max_left ..⟩
  · refine .inl fun u => ?_
    change ((broad ha hb).lower (b-a)).W u ≤ 0
    rw [Tent.W_lower,max_eq_left (sub_nonneg.mpr ab),broad_value,sub_nonpos,min_le_iff]
    rcases le_or_gt (1/100*u) b with h|h
    · exact .inl (by linarith)
    · exact .inr (by linarith)

#print axioms Supports.step
#print axioms folded
end OrbArithmetic.Width
