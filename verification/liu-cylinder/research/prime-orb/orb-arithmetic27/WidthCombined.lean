import WidthInner

/-! ## The combined cost of distinct surpluses on disjoint intervals -/
noncomputable section
namespace OrbArithmetic.Width.Intervals
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical
open OrbArithmetic.Points OrbArithmetic.Layers
open Activation.Extraction Activation.LowSensors
open OAI.NumberTheory.Transcendence.Tensor



namespace Family

variable {I : Type} {R : Family I}
  {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {φ : K →+* A} {V : View Plane L} {S : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {g : Gal(K/ℚ)} {C E : ℝ} {r : I → ℝ}

namespace Trim
variable (T : Trim R) [Fintype I]

open private small hi_pos from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed

/-- Only the actual core is used. All windows may have different surplus. -/
theorem gain (hot : R.Hot s d g E r)
    (eq : C * √(log s.m) = E) {l : Fin n} (he : Eligible s g V S (z l))
    (i : I) (j : Bool) {t : ℝ} (ht : 0 ≤ t) :
    Gain.Gains (S ++ (T.panel z).lower (fun _ => t)) V (z l)
      (((T.pair i).t j).lower t) (R.left i) (R.right i) (height s d C + r i) := by
  let U := (T.panel z).lower (fun _ => t)
  obtain ⟨ρ,hρ,cert⟩ := he (S ++ U) (fun _ _ h => h.inl U)
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have a : 0 < R.left i := exp_pos _
  refine ⟨ρ,hρ,R.left i/24,by positivity,?_⟩
  intro x hx
  have hx₀ := a.trans_le hx.1
  obtain ⟨top,wt⟩ := hot.raw i hx
  have enough : height s d C + r i ≤ s.m*s.core.weight x (primeWeight g) := by
    have h := mul_le_mul_of_nonneg_left wt hm.le
    rw [mul_add,mul_div_cancel₀ _ hm.ne'] at h
    rw [height,eq,add_assoc]
    exact h
  have none : Width.empty.primes x = ∅ := by
    ext p
    simp [Band.mem_primes]
  obtain ⟨M,tag,weight,places⟩ := select_places s.core Width.empty
    (by simp) g s.m x
  rw [show Width.empty.weight x (primeWeight (1 : Gal(K/ℚ))) = 0 from
    by simp [Band.weight,none],add_zero] at weight
  refine ⟨M,tag,enough.trans_eq weight.symm,?_⟩
  intro v hv
  rcases places v hv with ⟨htag,hp,hf⟩ | ⟨_,hp,_⟩
  · have cut : s.m < v.resPrime.val := by
      have h : x * s.m < x * v.resPrime.val :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right top hm.le)
          ((small s).trans_le (s.regL.subset (s.regL.core_subset (s.core.mem_primes.mp hp))).1)
      exact_mod_cast (mul_lt_mul_iff_right₀ hx₀).mp h
    rw [htag]
    refine ⟨cut.le,?_⟩
    apply Bose.VTag.mono (@cert v hf cut x hx₀ (s.core.mem_primes.mp hp))
    intro f hcert y hy hnear
    rw [Tent.W_lower,max_eq_left ht]
    exact (add_le_add (sub_le_self _ ht) le_rfl).trans
      (((T.pair i).under j _ hy).trans (hcert y (a.trans_le hy.1) hnear))
  · simp [none] at hp

def total (R : Family I) (r : I → ℝ) :=
  8 * ∑ i, exp (R.w i + 1 - r i)

lemma panel_sum (R : Family I) (r : I → ℝ) (n : ℕ) :
    4 * ∑ a : (I × Bool) × Fin n, exp (-(r a.1.1 - 1)) * (R.right a.1.1 / R.left a.1.1) =
      total R r*n := by
  have eq (i : I) : exp (-(r i - 1)) * (R.right i / R.left i) =
      exp (R.w i + 1 - r i) := by
    rw [right,left,← exp_sub,← exp_add]
    congr 1
    ring
  simp_rw [eq]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [total,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [Finite L] [Nonempty L] [Sensors.Law] [Mask.Law]

theorem cost (heat : Gain.Thermal) (hPF : H.ProductFormulaAt φ)
    (hr : ∀ i, 1 ≤ r i) (hot : R.Hot s d g E r)
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (ch : S.Charged V (H.global φ) (n * budget s))
    (eligible : ∀ l, Eligible s g V S (z l)) (heq : C*√(log s.m) = E) :
    (S ++ T.panel z).bar V (H.global φ) ≤
      S.bar V (H.global φ) + (1/(s.b:ℝ)^39 + total R r)*n := by
  have hu : 0 ≤ (n:ℝ)*budget s := by unfold budget;positivity
  have hh' := Simultaneous.joint (T := T.panel z) (peak := s.b / s.X)
    (d := fun a => R.left a.1.1) (u := fun a => R.right a.1.1)
    (p := fun a => R.right a.1.1) (r := fun a => r a.1.1)
    heat hPF ch hu hh (fun a => hr a.1.1) (hi_pos s)
    (fun a => width a.2) (fun a => (T.pair a.1.1).win a.1.2)
    (fun _ ht a => T.gain hot heq (eligible a.2) a.1.1 a.1.2 ht)
    (fun a => hot.cap a.1.1) (fun _ => (exp_pos _).le)
  have old : ((s.b:ℝ)/s.X)*(n*budget s) = (1/(s.b:ℝ)^39)*n := by
    rw [mul_comm (n:ℝ),← mul_assoc,OrbitSchedule.first_charge]
  rw [old] at hh'
  refine hh'.trans ?_
  rw [add_mul,← add_assoc]
  exact add_le_add le_rfl (panel_sum R r n).le

end Trim
end Family

#print axioms Family.Trim.gain
#print axioms Family.Trim.panel_sum
#print axioms Family.Trim.cost
end OrbArithmetic.Width.Intervals
