import OrbKernel
import Batteries.Tactic.OpenPrivate

/-!
# Picking one row of the sample table

Where a coordinate is too far from its nearest integer, the large
kernel is at most a quarter of the gain on that coordinate. Sum
over coordinates after raising this ratio to the p-th power.
-/
noncomputable section
namespace PrimeOrb.Kernel
open Finset FieldTarget.AxisFejer
open private FieldTarget.AxisFejer.bump FieldTarget.AxisFejer.zero_mode from AxisFejer
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {C I : Type} [Fintype C] [Fintype I]
variable {m p : ℕ} {t : I → C → ℝ}

theorem quarter (hm : 0 < m) (x : ℝ) (bad : (m:ℝ)⁻¹ < |x - round x|) :
    4 * kernel (2*m) x ≤ (m:ℝ)^2 := by
  have hm' : 0 < (m:ℝ) := by positivity
  have h : (4:ℝ) ≤ (m:ℝ)*‖turn x-1‖ := by
    have e := (inv_lt_iff_one_lt_mul₀ hm').mp bad
    linarith only [e,mul_le_mul_of_nonneg_left (chord x) hm'.le]
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 2)
    (kernel_nonneg (2*m) x)
  rw [mul_pow] at u
  linarith only [u,mul_le_mul_of_nonneg_left (cap (2*m) x) (sq_nonneg (m:ℝ))]

def base (m p : ℕ) (t : I → C → ℝ) (i : I) (c : C) : ℝ :=
  ((m:ℝ)^2)^p * (batch m p t (univ.erase i) c * kernel m (t i c))

omit [Fintype C] in
theorem base_nn (m p : ℕ) (t : I → C → ℝ) (i : I) (c : C) :
    0 ≤ base m p t i c :=
  mul_nonneg (by positivity) (mul_nonneg (nonnegative ..) (kernel_nonneg ..))

theorem budget (pos : Ready m p t) (hm : 0 < m) (i : I) :
    ∑ c, base m p t i c ≤ ∑ c, batch m p t univ c := by
  let s := (univ : Finset I).erase i
  let f := batch m p t s
  have eq (c) : batch m p t univ c = f c * factor m p (t i c) :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  have nn (k : ℤ) (hk : |k| ≤ (((2*p+1)*m:ℕ):ℤ)) :
      0 ≤ reading f (fun c => (k:ℝ) * t i c) := by
    have bnd (j : I) : |(Pi.single i k : I → ℤ) j| ≤ (((2*p+1)*m:ℕ):ℤ) := by
      by_cases hj : j = i
      · simpa [hj] using hk
      · simp [hj]
    have h := (pos _ bnd).trans (layers pos hm s _ bnd (by
      intro j hj
      simp [(mem_erase.mp hj).1]))
    have ed := FieldTarget.AxisFejer.bump t 0 i k
    simp only [zero_add,FieldTarget.AxisFejer.zero_mode] at ed
    rw [← ed]
    exact h
  simp_rw [eq,base]
  rw [← Finset.mul_sum]
  exact iterate f (t i) hm nn

omit [Fintype C] in
theorem expensive (hm : 0 < m) (p : ℕ) (i : I) (c : C)
    (bad : (m:ℝ)⁻¹ < |t i c - round (t i c)|) :
    4^p * batch m p t univ c ≤ base m p t i c := by
  have eq : batch m p t univ c =
      batch m p t (univ.erase i) c * factor m p (t i c) :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  rw [eq,base,factor]
  have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (kernel_nonneg _ _))
    (quarter hm _ bad) p
  rw [mul_pow] at h
  apply le_trans _ (mul_le_mul_of_nonneg_right h
    (mul_nonneg (nonnegative _ _ _ _ _) (kernel_nonneg _ _)))
  exact le_of_eq (by ring)

theorem choose [Nonempty C] (pos : Ready m p t) (hm : 0 < m)
    (size : Fintype.card I < 4^p) :
    ∃ c, ∀ i, |t i c - round (t i c)| ≤ (m:ℝ)⁻¹ := by
  have positive : 0 < ∑ c, batch m p t univ c :=
    lt_of_lt_of_le (by exact_mod_cast Fintype.card_pos) (total pos hm)
  by_contra! fail
  have h : ∀ c, (4:ℝ)^p * batch m p t univ c ≤ ∑ i, base m p t i c := by
    intro c
    obtain ⟨i,hi⟩ := fail c
    exact (expensive hm p i c hi).trans (single_le_sum (f := fun i => base m p t i c)
      (fun _ _ => base_nn ..) (mem_univ i))
  have z := sum_le_sum (s := univ) (fun c _ => h c)
  rw [← Finset.mul_sum,sum_comm] at z
  have r := z.trans (sum_le_sum fun i _ => budget pos hm i)
  rw [sum_const,card_univ,nsmul_eq_mul] at r
  exact r.not_gt (mul_lt_mul_of_pos_right (by exact_mod_cast size) positive)

end PrimeOrb.Kernel
end
#print axioms PrimeOrb.Kernel.quarter
#print axioms PrimeOrb.Kernel.budget
#print axioms PrimeOrb.Kernel.expensive
#print axioms PrimeOrb.Kernel.choose
