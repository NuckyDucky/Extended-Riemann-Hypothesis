import GreenOffsetMean
import GreenOffsetTurns
import GreenOffsetCancel

/-! Separate all nonconstant phase tests from the one signed scalar left
by the offset average. No tensor bound is assumed in this module. -/
noncomputable section
namespace GreenOffsetDecision
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenPreviousSigns
open GreenRankCarry GreenSquareSampling GreenOffsetMean GreenReverseBudget

variable (P : PlaceChoices) (u v : ℝ)

theorem rotating (hu : 0 ≤ u) (hv : u ≤ v) (z : ℂ)
    (hz : z ^ stride u = 1) (hne : z ≠ 1) :
    ‖(∑ a ∈ range (stride u), z^a * (R u v (offset P u a) : ℂ)) /
      (stride u : ℂ)‖ ≤ 8*(u+3) := by
  apply GreenOffsetCancel.normalized P hu hv (positive u) (stride_le hu) (fun a => z^a)
  · rw [geom_sum_eq hne, hz, sub_self, zero_div]
  · intro a _
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz (positive u).ne', one_pow]

def lag := (∑ k ∈ s u v, GreenSignTurns.prefix u v (k+1) *
    (label (paint P) (k+1-stride u) - label (paint P) (k+1))) / (stride u : ℝ)

theorem constant (hv : u ≤ v) : avg P u v = lag P u v := by
  unfold avg offset lag
  rw [GreenOffsetTurns.response P u v _ (positive u) hv]

theorem signed_prime (hv : u ≤ v) :
    lag P u v = GreenPrimeTest.response u v (test P u v) :=
  (constant P u v hv).symm.trans (prime P u v)

theorem sandwich (hu : 0 ≤ u) (hv : u ≤ v) :
    area P u v - 4*(u+3) ≤ lag P u v / 2 ∧ lag P u v / 2 ≤ 2 * area P u v := by
  rw [← constant P u v hv]
  constructor
  · linarith only [lower P u v hu hv]
  · linarith only [(le_abs_self _).trans (upper P u v hu hv)]

theorem exact_target : CofinalGreenRankArea P ↔ small (lag P) := by
  rw [criterion P]
  constructor
  · exact transfer (by norm_num : (0:ℝ)<1) (fun _ hv => by rw [constant P _ _ hv,one_mul])
  · exact transfer (by norm_num : (0:ℝ)<1) (fun _ hv => by rw [constant P _ _ hv,one_mul])

/-- A fixed threshold suffices after allowing an arbitrarily small positive exponent. -/
def exceeds (η δ a : ℝ) : Prop :=
  5 * Real.exp (η*a) < lag P a ((1+δ)*a) / 2

theorem persistent (bad : ¬ CofinalGreenRankArea P) :
    ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧ ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∀ a ≥ t, exceeds P η δ a := by
  rw [exact_target P] at bad
  unfold small at bad
  push Not at bad
  obtain ⟨κ,hk,hk',H⟩ := bad
  have hp : 0 < κ/2 := by linarith
  refine ⟨κ/2,hp,by linarith,fun δ hd => ?_⟩
  obtain ⟨t,ht⟩ := H δ hd
  refine ⟨max t (10/(κ/2)),fun a ha => ?_⟩
  obtain ⟨ha₁,ha₂⟩ := max_le_iff.mp ha
  have he : 10 ≤ Real.exp (κ/2*a) := by
    linarith only [(div_le_iff₀ hp).mp ha₂,Real.add_one_le_exp (κ/2*a)]
  have h := ht a ha₁
  rw [show κ*a = κ/2*a+κ/2*a by ring,Real.exp_add] at h
  unfold exceeds
  linarith only [h,mul_le_mul_of_nonneg_right he (Real.exp_pos (κ/2*a)).le]

theorem fixed_cap : CofinalGreenRankArea P ↔
    ∀ η : ℝ, 0 < η → η < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ a ≥ t,
      lag P a ((1+δ)*a) / 2 ≤ 5*Real.exp (η*a) := by
  constructor
  · intro good η hp hh
    obtain ⟨δ,hd,H⟩ := (exact_target P).mp good η hp hh
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨a,ha,hr⟩ := H t
    exact ⟨a,ha,by linarith only [hr,Real.exp_pos (η*a)]⟩
  · intro h
    by_contra bad
    obtain ⟨η,hp,hh,H⟩ := persistent P bad
    obtain ⟨δ,hd,H'⟩ := h η hp hh
    obtain ⟨t,ht⟩ := H δ hd
    obtain ⟨a,ha,hr⟩ := H' t
    exact (not_lt.mpr hr) (ht a ha)

#print axioms rotating
#print axioms constant
#print axioms signed_prime
#print axioms sandwich
#print axioms exact_target
#print axioms persistent
#print axioms fixed_cap
end GreenOffsetDecision
