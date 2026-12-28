import LayerPrice

/-! ## Install all labelled directions with a single old charge -/
noncomputable section
namespace OrbArithmetic.Directions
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
open OrbArithmetic.Points OrbArithmetic.Layers
open OAI.NumberTheory.Transcendence.Arith

open Row
variable {c : ℝ} {N : ℕ} (R : Row c N)
variable {K L : Type} [Field K] [NumberField K] {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {V : View Plane L} {S : Sensors (𝓞 K) L} {z : Fin n → L → 𝓞 K} {g : Gal(K/ℚ)}
  {C E F τ : ℝ} {D : ℕ}
open private hi_pos from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed
variable [Finite L] [Nonempty L] [Sensors.Law] [Mask.Law]
  {A : Type} [Field A] [IsAlgClosed A] {H : ColdPrice A} {φ : K →+* A}

theorem cost {n₀ : ℕ} (heat : Gain.Thermal) (hPF : H.ProductFormulaAt φ)
    (hd : 0 < d) (hD : 2 ≤ D) (ht : 0 ≤ τ)
    (sup : Supports c d (primeWeight (1 : Gal(K/ℚ))) D)
    (hot : R.Runs (HighPoint s d (primeWeight g) (E+(toll c d D+τ))))
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (ch : S.Charged V (H.global φ) (n₀ * budget s))
    (eligible : ∀ l, ∃ u : Gal(K/ℚ), Eligible s u V S (z l) ∧
      R.Runs (HighPoint s d (primeWeight u) (E+(toll c d D+τ)))) (heq : C*√(log s.m) = E) :
    (S ++ R.panel z).bar V (H.global φ) ≤
      S.bar V (H.global φ) + (1/(s.b:ℝ)^39)*n₀ + exp (-τ)*n := by
  have hu : 0 ≤ (n₀:ℝ)*budget s := by unfold budget;positivity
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
    (fun _ ht' a => by
      obtain ⟨u,hu,hot'⟩ := eligible a.2
      exact R.gain hD sup hot' heq hu a.1.1 a.1.2 ht')
    (fun a => R.cap hot a.1.1 a.1.2) (fun a => (R.nodeBatch a.1).scale_pos.le)
  have old : ((s.b:ℝ)/s.X)*(n₀*budget s) = (1/(s.b:ℝ)^39)*n₀ := by
    rw [mul_comm (n₀:ℝ),← mul_assoc,OrbitSchedule.first_charge]
  rw [old] at hh'
  refine hh'.trans ?_
  exact add_le_add le_rfl (R.total hd hD n τ)

#print axioms cost
end OrbArithmetic.Directions
