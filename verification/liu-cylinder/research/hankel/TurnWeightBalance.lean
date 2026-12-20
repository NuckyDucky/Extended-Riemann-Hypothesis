import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
Divide each base by a pivot between the two stretches. The sign is unchanged.
The normalized comparison is strictly decreasing and crosses zero once.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnBalance
open Finset

def mass (S : Finset ℕ) (b : ℕ → ℝ) (s : ℝ) := ∑ p ∈ S, b p ^ s
def gap (A B : Finset ℕ) (b : ℕ → ℝ) (s : ℝ) := 8 * mass A b s - mass B b s

variable {A B : Finset ℕ} {b : ℕ → ℝ}

theorem mass_at_zero (S : Finset ℕ) (b : ℕ → ℝ) : mass S b 0 = S.card := by
  simp [mass]

theorem normalize (A B : Finset ℕ) (b : ℕ → ℝ) (s : ℝ) {c : ℝ}
    (hc : 0 < c) (ha : ∀ p ∈ A, 0 < b p) (hb : ∀ p ∈ B, 0 < b p) :
    gap A B (fun p => b p / c) s = gap A B b s / c^s := by
  have aux (S : Finset ℕ) (h : ∀ p ∈ S, 0 < b p) :
      mass S (fun p => b p / c) s = mass S b s / c^s := by
    rw [mass,mass,Finset.sum_div]
    exact sum_congr rfl fun i hi => Real.div_rpow (h i hi).le hc.le s
  rw [gap,gap,aux A ha,aux B hb]
  ring

theorem single_crossing (ha : A.Nonempty) (hb : B.Nonempty)
    (hl : ∀ i ∈ A, 0 < b i ∧ b i < 1) (hr : ∀ i ∈ B, 1 < b i) :
    StrictAnti (gap A B b) ∧ ∃! s : ℝ, gap A B b s = 0 := by
  have h₁ : StrictAnti (mass A b) := by
    intro s t h
    exact sum_lt_sum_of_nonempty ha fun i hi =>
      Real.rpow_lt_rpow_of_exponent_gt (hl i hi).1 (hl i hi).2 h
  have h₂ : StrictMono (mass B b) := by
    intro s t h
    exact sum_lt_sum_of_nonempty hb fun i hi =>
      Real.rpow_lt_rpow_of_exponent_lt (hr i hi) h
  have h : StrictAnti (gap A B b) := by
    intro s t hst
    unfold gap
    linarith [h₁ hst,h₂ hst]
  refine ⟨h,?_⟩
  have cont : Continuous (gap A B b) := by
    apply Continuous.sub
    · exact continuous_const.mul (continuous_finsetSum _ (fun i hi =>
        Real.continuous_const_rpow (hl i hi).1.ne'))
    · exact continuous_finsetSum _ (fun i hi =>
        Real.continuous_const_rpow (zero_lt_one.trans (hr i hi)).ne')
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (mass B b 0)
    (one_lt_inv₀ (hl p hp).1 |>.mpr (hl p hp).2)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (8 * mass A b 0) (hr q hq)
  have left : 0 ≤ gap A B b (-(m:ℝ)) := by
    have hh : b p ^ (-(m:ℝ)) ≤ mass A b (-(m:ℝ)) :=
      single_le_sum (f:=fun i => b i ^ (-(m:ℝ)))
        (fun i hi => (Real.rpow_pos_of_pos (hl i hi).1 _).le) hp
    rw [Real.rpow_neg (hl p hp).1.le,Real.rpow_natCast,←inv_pow] at hh
    have ht := h₂.monotone (show -(m:ℝ) ≤ 0 by simp)
    have hh' : 0 ≤ mass B b 0 := by rw [mass_at_zero];positivity
    unfold gap
    linarith
  have right : gap A B b (n:ℝ) ≤ 0 := by
    have hh : b q ^ (n:ℝ) ≤ mass B b (n:ℝ) :=
      single_le_sum (f:=fun i => b i ^ (n:ℝ))
        (fun i hi => (Real.rpow_pos_of_pos (zero_lt_one.trans (hr i hi)) _).le) hq
    rw [Real.rpow_natCast] at hh
    have ht := h₁.antitone (show 0 ≤ (n:ℝ) by positivity)
    unfold gap
    linarith
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc' (show -(m:ℝ) ≤ n by
    exact (neg_nonpos.mpr (Nat.cast_nonneg m)).trans (Nat.cast_nonneg n))
    cont.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨right,left⟩)
  exact ⟨s,hs,fun r hr' => h.injective (hr'.trans hs.symm)⟩

/-- On either side of the crossing, the sign is fixed for every exponent.
Use c = 8*n for consecutive intervals of split primes at integral starts. -/
theorem log_turns (ha : A.Nonempty) (hb : B.Nonempty) {c : ℝ} (hc : 1 < c)
    (hl : ∀ i ∈ A, 1 < (i:ℝ) ∧ (i:ℝ) < c)
    (hr : ∀ i ∈ B, c < (i:ℝ)) :
    ∃ r : ℝ, ∀ s : ℝ,
      (0 < gap A B (fun p => Real.log p) s ↔ s < r) ∧
      (gap A B (fun p => Real.log p) s = 0 ↔ s = r) ∧
      (gap A B (fun p => Real.log p) s < 0 ↔ r < s) := by
  let b : ℕ → ℝ := fun i => Real.log (i:ℝ)
  let w := fun i => b i / Real.log c
  have hp := Real.log_pos hc
  have hpA (i : ℕ) (hi : i ∈ A) : 0 < b i := Real.log_pos (hl i hi).1
  have hpB (i : ℕ) (hi : i ∈ B) : 0 < b i := Real.log_pos (hc.trans (hr i hi))
  have hA (i : ℕ) (hi : i ∈ A) : 0 < w i ∧ w i < 1 :=
    ⟨div_pos (hpA i hi) hp,(div_lt_one hp).mpr
      (Real.log_lt_log (zero_lt_one.trans (hl i hi).1) (hl i hi).2)⟩
  have hB (i : ℕ) (hi : i ∈ B) : 1 < w i :=
    (one_lt_div hp).mpr (Real.log_lt_log (zero_lt_one.trans hc) (hr i hi))
  obtain ⟨anti,r,hr₀,_⟩ := single_crossing ha hb hA hB
  refine ⟨r,fun s => ?_⟩
  have h₁ : 0 < gap A B w s ↔ s < r := by
    rw [←hr₀,anti.lt_iff_gt]
  have h₂ : gap A B w s = 0 ↔ s = r := by rw [←hr₀,anti.injective.eq_iff]
  have h₃ : gap A B w s < 0 ↔ r < s := by rw [←hr₀,anti.lt_iff_gt]
  have hq := Real.rpow_pos_of_pos hp s
  have hn : gap A B w s = gap A B b s / Real.log c ^ s := normalize A B b s hp hpA hpB
  rw [hn,lt_div_iff₀ hq,zero_mul] at h₁
  rw [hn,div_eq_zero_iff,or_iff_left hq.ne'] at h₂
  rw [hn,div_lt_iff₀ hq,zero_mul] at h₃
  exact ⟨h₁,h₂,h₃⟩

#print axioms log_turns
#print axioms normalize
#print axioms single_crossing
end FieldTarget.CylinderThesis.TurnBalance
