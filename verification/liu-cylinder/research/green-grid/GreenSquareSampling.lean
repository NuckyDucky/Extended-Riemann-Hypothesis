import GreenSparseRead
import GreenSampleSharp

/-! Observation spacing up to the square root of the original left endpoint.
The tolerance is linear in the logarithmic endpoint. The actual arithmetic
response still has to be bounded on cofinally many proportional windows. -/
noncomputable section
namespace GreenSquareSampling
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenRankCarry
open GreenWindowTensor GreenPreviousSigns GreenReverseBudget GreenSparseRead
open GreenSparseCylinder (grid grid_age)
open GreenSampleDrift (sample)
open GreenSampleSharp (tail)

variable (P : PlaceChoices)

def E (C u v : ℝ) := C * 4 * (tail u - tail v)

theorem joint (g : ℕ → ℕ) (hg : ∀ k, g k ≤ k) {u v C : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hc : ∀ k ∈ s u v, ((k+1-g k : ℕ):ℝ) ≤ C) :
    wrong u v (sample P g) ≤ E C u v ∧
    |area P u v - price g u v| ≤ E C u v ∧
    0 ≤ fit u v - R u v (sample P g) ∧
    fit u v - R u v (sample P g) ≤ 4 * E C u v := by
  have he := GreenSampleSharp.l1 P g hg hu hv hc
  have hf := (wrong_le P g u v).trans he
  rw [← exact_price]
  exact ⟨hf,(GreenSparseCylinder.compare P g hu hv).trans he,
    sub_nonneg.mpr ((le_abs_self _).trans (GreenSignEnvelope.envelope _ _ _)),
    (le_abs_self _).trans ((GreenSignEnvelope.error_bound _ _ _).trans
      (mul_le_mul_of_nonneg_left hf (by norm_num)))⟩

theorem live {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    wrong u v (paint P) ≤ E 1 u v ∧
    |area P u v - price id u v| ≤ E 1 u v ∧
    0 ≤ fit u v - R u v (paint P) ∧ fit u v - R u v (paint P) ≤ 4 * E 1 u v :=
  joint P id (fun _ => le_rfl) hu hv (fun k _ => by simp)

theorem stability (g d : ℕ → ℕ) (hg : ∀ k, g k ≤ k) (hd : ∀ k, d k ≤ k)
    {u v C : ℝ} (hu : 0 ≤ u) (hv : u ≤ v)
    (hc : ∀ k ∈ s u v, ((k+1-g k : ℕ):ℝ) ≤ C)
    (hc' : ∀ k ∈ s u v, ((k+1-d k : ℕ):ℝ) ≤ C) :
    |R u v (sample P g) - R u v (sample P d)| ≤ 4 * E C u v := by
  obtain ⟨hm,hM⟩ := (joint P g hg hu hv hc).2.2
  obtain ⟨hn,hN⟩ := (joint P d hd hu hv hc').2.2
  exact abs_le.mpr ⟨by linarith only [hM,hn], by linarith only [hN,hm]⟩

theorem linear {u v : ℝ} (hv : 0 ≤ v) : E (Real.exp (u/2)) u v ≤ 4*(u+3) := by
  unfold E
  calc
    _ ≤ Real.exp (u/2) * 4 * tail u :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold tail; positivity)) (by positivity)
    _ = 4*(u+3) := by
      unfold tail
      rw [show Real.exp (u/2)*4*((u+3)*Real.exp (-u/2)) =
        4*(u+3)*(Real.exp (u/2)*Real.exp (-u/2)) by ring,
        ← Real.exp_add, show u/2 + -u/2 = 0 by ring, Real.exp_zero, mul_one]

theorem cofinal (g : ℝ → ℕ → ℕ) (hg : ∀ u k, g u k ≤ k)
    (hc : ∀ u : ℝ, 0 ≤ u → ∀ k, ((k+1-g u k : ℕ):ℝ) ≤ Real.exp (u/2)) :
    (CofinalGreenRankArea P ↔ small (fun u v => price (g u) u v)) ∧
    (CofinalGreenRankArea P ↔ small (fun u v => R u v (sample P (g u)))) := by
  have aux {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
      wrong u v (sample P (g u)) ≤ 4*(u+3) ∧ |area P u v - price (g u) u v| ≤ 4*(u+3) := by
    have h := joint P (g u) (hg u) hu hv (fun k _ => hc u hu k)
    exact ⟨h.1.trans (linear (hu.trans hv)),h.2.1.trans (linear (hu.trans hv))⟩
  constructor
  · constructor
    · apply linear_error (g := area P)
      intro u v hu hv
      linarith only [(abs_le.mp (aux hu hv).2).1]
    · apply linear_error (f := area P)
      intro u v hu hv
      linarith only [(abs_le.mp (aux hu hv).2).2]
  · constructor
    · exact transfer (g := area P) (by norm_num : (0:ℝ)<4)
        (fun {u v} hu hv => (le_abs_self _).trans
          (GreenSignEnvelope.area_bound u v (sample P (g u)) P hu hv))
    · intro hs
      have hh : small (fun u v => R u v (sample P (g u))/2) :=
        transfer (by norm_num : (0:ℝ)<1/2) (fun _ _ => by ring_nf; exact le_rfl) hs
      refine linear_error (f := area P) ?_ hh
      intro u v hu hv
      linarith only [GreenSignPrice.sharp_upper u v (sample P (g u)) P hu hv, (aux hu hv).1]

def stride (u : ℝ) := max 1 ⌊Real.exp (u/2)⌋₊

theorem positive (u : ℝ) : 0 < stride u :=
  lt_of_lt_of_le (by decide : 0 < (1:ℕ)) (le_max_left _ _)

theorem stride_le {u : ℝ} (hu : 0 ≤ u) : (stride u : ℝ) ≤ Real.exp (u/2) := by
  unfold stride
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (Real.one_le_exp (by linarith)) (Nat.floor_le (Real.exp_pos _).le)

theorem single_class (a : ℝ → ℕ) :
    (CofinalGreenRankArea P ↔ small (fun u v => price (grid (stride u) (a u)) u v)) ∧
    (CofinalGreenRankArea P ↔ small (fun u v => R u v (sample P (grid (stride u) (a u))))) := by
  apply cofinal P (fun u => grid (stride u) (a u)) (fun _ _ => Nat.sub_le _ _)
  intro u hu k
  exact (Nat.cast_le.mpr (grid_age (a u) k (positive u))).trans (stride_le hu)

theorem green_class (a : ℝ → ℕ) :
    (CofinalGreenRankArea P ↔ small (fun u v =>
      price (GreenSampleClock.clock P (stride u) (a u)) u v)) ∧
    (CofinalGreenRankArea P ↔ small (fun u v =>
      R u v (GreenSampleClock.sampled P (stride u) (a u)))) := by
  apply cofinal P (fun u => GreenSampleClock.clock P (stride u) (a u))
    (fun _ => GreenSampleClock.clock_le _ _ _)
  intro u hu k
  exact (Nat.cast_le.mpr (GreenSampleClock.age P _ _ (positive u) k)).trans (stride_le hu)

#print axioms joint
#print axioms live
#print axioms stability
#print axioms linear
#print axioms cofinal
#print axioms positive
#print axioms stride_le
#print axioms single_class
#print axioms green_class
end GreenSquareSampling
