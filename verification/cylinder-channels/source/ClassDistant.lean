import FarPressure
import ClassReadout

namespace CylinderBand
open MeasureTheory Set Real
noncomputable section

variable (S : Finset ℕ) (w : ℕ → ℝ) (a b l c : ℝ)

open Filter PrimeHorn FieldTarget.PrimePairs.ClassReadout
open scoped Classical

inductive Kind where
  | identity | swap | turn
  deriving DecidableEq

def Kind.mark : Kind → ℝ
  | .identity => -2
  | .swap => 0
  | .turn => 1

def Kind.size : Kind → ℝ
  | .identity => 1
  | .swap => 3
  | .turn => 2

def primeFactor (p : ℕ) := ((p:ℝ)-1)/(p:ℝ)^2 * log p

variable (P : PlaceChoices) (r : ℕ) (k : Kind)
abbrev selected (p : ℕ) := p%12=r%12 ∧ signedPrimeCoefficient P p = k.mark

def classWeight (p : ℕ) :=
  if selected P r k p then primeFactor p / k.size else 0

def decoded (v : ℕ → ℝ) :=
  let tr := signedPrimeCoefficient P
  let t := project r (packet S v)
  let d := project r (packet S (fun p => v p * parity (tr p)))
  let z := project r (packet S (fun p => v p * tr p))
  match k with
  | .identity => (t+d-2*z)/6
  | .swap => (t-d)/6
  | .turn => (t+d+z)/6

def masked (l : ℝ) (E : Set ℝ) (u : ℝ) (p : ℕ) :=
  E.indicator (fun _ => primeFactor p) (u+(log p-l))

theorem decoded_sum (hr : unit12 r) (hs : ∀ p ∈ S, unit12 p) (v : ℕ → ℝ) :
    decoded S P r k v =
      (∑ p ∈ S, if selected P r k p then v p else 0) / k.size := by
  obtain ⟨hi,hsw,ht⟩ := recover hr S hs v P
  cases k
  · rw [Kind.size,div_one]
    exact hi
  · exact hsw
  · exact ht

theorem decoded_dilation (hr : unit12 r) (hs : ∀ p ∈ S, unit12 p) (E : Set ℝ) (u : ℝ) :
    decoded S P r k (masked l E u) = dilation S (classWeight P r k) l E u := by
  rw [decoded_sum S P r k hr hs,Finset.sum_div,dilation]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hm : u+(log p-l) ∈ E
  · simp only [masked,classWeight,Set.indicator_of_mem hm]
    split <;> simp
  · simp [masked,hm]

theorem class_bound {p : ℕ} (hp : 1 ≤ p) :
    |classWeight P r k p| ≤ log p / p := by
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (0:ℝ) < p := by linarith
  have hlog := Real.log_natCast_nonneg p
  have hs : 1 ≤ k.size := by cases k <;> norm_num [Kind.size]
  have hpos : 0 ≤ primeFactor p := mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) hlog
  unfold classWeight
  split
  · rw [abs_of_nonneg (div_nonneg hpos (by linarith))]
    refine (div_le_self hpos hs).trans ?_
    unfold primeFactor
    field_simp
    nlinarith
  · rw [abs_zero]
    positivity

/-- Universal in the chosen residue, class, dilation and band.
The finite sample must contain the primes contributing to the intended test. -/
theorem decoder_pressure {δ η B ε : ℝ} (hη : 0 ≤ η) (hgap : η < 2*δ)
    (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ (S : Finset ℕ) (P : PlaceChoices) (r : ℕ) (k : Kind)
      (H N : ℕ) (l R : ℝ) (E : Set ℝ),
      unit12 r → (∀ p ∈ S, unit12 p) →
      log N ≤ 2*T → (H:ℝ) ≤ exp (η*T) → S ⊆ Finset.Icc 1 N →
      MeasurableSet E → E ⊆ Icc (T-2*R) (T+2*R) → 0 ≤ l → volume.real E ≤ B →
      (∀ u ∈ Icc 0 l, B*(1/24)+gap T R δ ≤ decoded S P r k (masked l E u)) →
      (l^2-ε)*exp (2*δ*T) ≤ B * far S (classWeight P r k) (T-2*R) (T+2*R) l (1/24) H := by
  filter_upwards [far_pressure hη hgap hB he] with T hT
  intro S P r k H N l R E hr hs hn hh hS hE hsub hl hb h
  refine hT S _ H N l (1/24) R E hn hh hS
    (fun p hp => class_bound P r k (Finset.mem_Icc.mp (hS hp)).1) hE hsub hl (by norm_num) hb ?_
  intro u hu
  rw [← decoded_dilation S l P r k hr hs]
  exact h u hu

end
end CylinderBand

#print axioms CylinderBand.decoded_sum
#print axioms CylinderBand.decoded_dilation
#print axioms CylinderBand.class_bound
#print axioms CylinderBand.decoder_pressure
