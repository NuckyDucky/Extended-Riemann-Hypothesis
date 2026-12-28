import WidthMeshPatch

/-! ## Finite split-prime supplies from qualitative density alone -/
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

/-- A supply of identity places at bounded relative scale. -/
def Stock (K : Type) [Field K] [NumberField K] (w : ℝ) : Prop :=
  exp 2 ≤ w ∧ ∀ m : ℕ, ∃ P : Finset Nat.Primes,
    (∀ p ∈ P, 2*(p.val:ℝ) ≤ w^m) ∧ (m:ℝ) ≤ ∑ p ∈ P, primeWeight (1 : Gal(K/ℚ)) p

variable {K : Type} [Field K] [NumberField K] {d : ℕ}

theorem stock (hd : 0 < d) (den : Density d (primeWeight (1 : Gal(K/ℚ)))) :
    ∃ w, Stock K w := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  let r := exp (2*d)
  have hr : 1 < r := Real.one_lt_exp_iff.mpr (by positivity)
  let B := Band.single one_pos hr
  have len : 1 < B.logLength/d := by
    rw [lt_div_iff₀ dp]
    unfold B r
    rw [Band.logLength_single,log_exp,log_one]
    linarith
  obtain ⟨v,hv,good⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (den B 1 len)
  change 0 < v at hv
  let A := 1+1/v
  have ha : 1 < A := lt_add_of_pos_right _ (one_div_pos.mpr hv)
  have ha' := zero_lt_one.trans ha
  have cutoff : 1/A < v := by
    rw [div_lt_iff₀ ha']
    unfold A
    rw [mul_add,mul_one,mul_one_div_cancel hv.ne']
    linarith
  let w := max (exp 2) (2*r*A)
  have hw : exp 2 ≤ w := le_max_left ..
  have wp : 1 < w := lt_of_lt_of_le (one_lt_exp_iff.mpr (by norm_num)) hw
  refine ⟨w,hw,?_⟩
  intro m
  induction m with
  | zero => exact ⟨∅,by simp⟩
  | succ m ih =>
    obtain ⟨P,hP,bill⟩ := ih
    have pow : 0 < w^m := pow_pos (zero_lt_one.trans wp) _
    let y := A*w^m
    have hy : 0 < y := mul_pos ha' pow
    have ylo : w^m < y := lt_mul_of_one_lt_left pow ha
    have yhi : 1/y < v :=
      (one_div_le_one_div_of_le ha' (le_mul_of_one_le_right ha'.le (one_le_pow₀ wp.le))).trans_lt cutoff
    have weight : 1 ≤ B.weight (1/y) (primeWeight (1 : Gal(K/ℚ))) :=
      good (show 1/y ∈ Set.Ioo 0 v from ⟨by positivity,yhi⟩)
    have bounds (p : Nat.Primes) (hp : p ∈ B.primes (1/y)) :
        y ≤ p.val ∧ (p.val:ℝ) ≤ r*y := by
      rw [Band.mem_primes] at hp
      change 1/y * (p.val:ℝ) ∈ (Band.single one_pos hr).carrier at hp
      rw [Band.carrier_single,one_div,← div_eq_inv_mul] at hp
      exact ⟨by simpa using (le_div_iff₀ hy).mp hp.1,(div_le_iff₀ hy).mp hp.2⟩
    have dis : Disjoint P (B.primes (1/y)) := by
      refine Finset.disjoint_left.mpr fun p hp hp' => ?_
      linarith only [pow,ylo,(bounds p hp').1,hP p hp]
    refine ⟨P ∪ B.primes (1/y),?_,?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with h|h
      · exact (hP p h).trans (pow_le_pow_right₀ wp.le (Nat.le_succ m))
      · rw [pow_succ]
        have lim := mul_le_mul_of_nonneg_left (show 2*r*A ≤ w from le_max_right ..) pow.le
        have bnd := (bounds p h).2
        unfold y at bnd
        linarith only [bnd,lim]
    · rw [Finset.sum_union dis,Nat.cast_succ]
      exact add_le_add bill weight

#print axioms stock
end OrbArithmetic.Width
