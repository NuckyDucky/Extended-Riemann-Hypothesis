import LayerBill
import LayerGain
import MultiJoint

/-! ## The price of the complete installation -/
noncomputable section
namespace OrbArithmetic.Layers
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points

namespace Row
variable {c : ℝ} {N : ℕ} (R : Row c N)
variable {i j : Fin N} {I : Finset (Fin N)} {x : ℝ}
variable {K L : Type} [Field K] [NumberField K] {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {V : View Plane L} {S : Sensors (𝓞 K) L} {z : Fin n → L → 𝓞 K} {g : Gal(K/ℚ)}
  {C E F τ : ℝ} {D : ℕ}
open private hi_pos from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed

abbrev nodeBatch (a : R.Node) := R.batch a.1 a.2
abbrev nodeLeft (a : R.Node) := (R.nodeBatch a).left (rad R.pos a.1)
abbrev nodeRight (a : R.Node) := (R.nodeBatch a).right (rad R.pos a.1)

lemma total (hd : 0 < d) (hD : 2 ≤ D) (n : ℕ) (τ : ℝ) :
    4 * ∑ a : R.Node × Fin n,
      exp (-(fee c d D (toll c d D + τ) a.1.1 - 1)) *
        ((R.nodeBatch a.1).scale / R.nodeLeft a.1) ≤ exp (-τ)*n := by
  let g (i : Fin N) := exp (-(fee c d D (toll c d D + τ) i - 1))
  calc
    _ ≤ 4 * ∑ a : R.Node × Fin n, g a.1.1 * 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num)
      intro a _
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [div_le_iff₀ ((R.nodeBatch _).left_pos _)]
      linarith only [(R.nodeBatch a.1).half_scale_le_left (rad R.pos a.1.1)]
    _ = (8 * ∑ i, (R.size i:ℝ)*g i)*n := by
      rw [Fintype.sum_prod_type,Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (R.bill hd hD τ) (Nat.cast_nonneg _)

variable [Finite L] [Nonempty L] [Sensors.Law] [Mask.Law]
  {A : Type} [Field A] [IsAlgClosed A] {H : ColdPrice A} {φ : K →+* A}

theorem cost (heat : Gain.Thermal) (hPF : H.ProductFormulaAt φ)
    (hd : 0 < d) (hD : 2 ≤ D) (ht : 0 ≤ τ)
    (sup : Supports c d (primeWeight (1 : Gal(K/ℚ))) D)
    (hot : R.Runs (HighPoint s d (primeWeight g) (E+(toll c d D+τ))))
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (ch : S.Charged V (H.global φ) (n * budget s))
    (eligible : ∀ l, Eligible s g V S (z l)) (heq : C*√(log s.m) = E) :
    (S ++ R.panel z).bar V (H.global φ) ≤
      S.bar V (H.global φ) + (1/(s.b:ℝ)^39 + exp (-τ))*n := by
  have hu : 0 ≤ (n:ℝ)*budget s := by unfold budget;positivity
  have hr (i : Fin N) : 1 ≤ fee c d D (toll c d D + τ) i := by
    unfold fee
    exact (toll_one R.pos d D).trans
      ((le_add_of_nonneg_right ht).trans (le_add_of_nonneg_right
        (mul_nonneg (credit_pos R.pos hd).le (Nat.cast_nonneg _))))
  have hh' := Simultaneous.joint (T := R.panel z) (peak := s.b / s.X) (d := fun a => R.nodeLeft a.1)
    (u := fun a => R.nodeRight a.1) (p := fun a => (R.nodeBatch a.1).scale)
    (r := fun a => fee c d D (toll c d D + τ) a.1.1)
    heat hPF ch hu hh (fun a => hr a.1.1) (hi_pos s)
    (fun a => width a.2) (fun a => roof_window (rad R.pos a.1.1) a.1.1 le_rfl)
    (fun _ ht' a => R.gain hD sup hot heq (eligible a.2) a.1.1 a.1.2 ht')
    (fun a => R.cap hot a.1.1 a.1.2) (fun a => (R.nodeBatch a.1).scale_pos.le)
  have old : ((s.b:ℝ)/s.X)*(n*budget s) = (1/(s.b:ℝ)^39)*n := by
    rw [mul_comm (n:ℝ),← mul_assoc,OrbitSchedule.first_charge]
  rw [old] at hh'
  refine hh'.trans ?_
  rw [add_mul,← add_assoc]
  exact add_le_add le_rfl (R.total hd hD n τ)
end Row

#print axioms Row.total
#print axioms Row.cost
end OrbArithmetic.Layers
