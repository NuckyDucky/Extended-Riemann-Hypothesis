import InnerMotionS3
import Mathlib

/-! Shared exact local identities and bound consumers for the historical
rank, norm, ordered-pair, Adams, overlap, moment and telescope routes. -/
namespace InnerMotion.Routes
open Finset
noncomputable section

theorem rank_wait_bound (C H : ℕ → ℕ) {m h : ℕ}
    (hC : C (m+h) ≤ C m+h) (hH : H (m+h) ≤ H m+h)
    (hc : C m ≤ 2*H (m+h)) (hh : 2*H m ≤ C (m+h)) :
    |(C m:ℝ)-2*(H m:ℝ)|≤2*(h:ℝ) := by
  have ha : C m ≤ 2*H m+2*h := by omega
  have hb : 2*H m ≤ C m+h := by omega
  have ra : (C m:ℝ) ≤ 2*(H m:ℝ)+2*(h:ℝ) := by exact_mod_cast ha
  have rb : 2*(H m:ℝ) ≤ (C m:ℝ)+(h:ℝ) := by exact_mod_cast hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem signed_log_product {s t : Finset ℕ}
    (hs : ∀ p ∈ s, 0<p) (ht : ∀ p ∈ t, 0<p) :
    (∑ p ∈ s, Real.log p)-2*(∑ p ∈ t, Real.log p) =
      Real.log ((∏ p ∈ s,(p:ℝ))/(∏ p ∈ t,(p:ℝ))^2) := by
  have hS : 0 < ∏ p ∈ s,(p:ℝ) := prod_pos (fun p hp => Nat.cast_pos.mpr (hs p hp))
  have hT : 0 < ∏ p ∈ t,(p:ℝ) := prod_pos (fun p hp => Nat.cast_pos.mpr (ht p hp))
  rw [Real.log_div hS.ne' (pow_ne_zero _ hT.ne'),Real.log_pow,
    Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hs p hp))),
    Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (ht p hp)))]
  norm_num

theorem norm_witness_upper {S L D r B : ℝ}
    (hr : 0<r) (hdiv : r*S≤L) (hsize : L≤r*D+B) :
    S-D≤B/r := by
  apply (le_div_iff₀ hr).mpr
  nlinarith only [hdiv,hsize]

theorem ordered_pair_trace : ∀ g h : Perm3,
    (-trace g)*(-trace h) = trace (g*h)+sign h*trace (g*h⁻¹) := by
  decide +kernel

theorem adams_trace : ∀ g : Perm3,
    trace (g^2)=trace g+1-sign g ∧ trace (g^3)=1+sign g ∧ trace (g^6)=2 := by
  decide +kernel

theorem four_mask : ∀ r : Fin 6,
    (1:ℤ)-(if 2 ∣ r.val then 1 else 0)-(if 3 ∣ r.val then 1 else 0)+
      (if 6 ∣ r.val then 1 else 0) = (if r.val=1 ∨ r.val=5 then 1 else 0) := by
  decide +kernel

theorem weighted_pair_square {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    (∑ p ∈ s,v p)^2 = ∑ p ∈ s,∑ q ∈ s,v p*v q := by
  rw [pow_two,Finset.sum_mul_sum]

def positiveMass {ι : Type*} (s : Finset ι) (w v : ι → ℝ) : ℝ :=
  ∑ i ∈ s,w i*max (v i) 0

def negativeMass {ι : Type*} (s : Finset ι) (w v : ι → ℝ) : ℝ :=
  ∑ i ∈ s,w i*max (-v i) 0

theorem signed_mass_identity {ι : Type*} (s : Finset ι) (w v : ι → ℝ) :
    positiveMass s w v-negativeMass s w v = ∑ i ∈ s,w i*v i := by
  unfold positiveMass negativeMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0≤v i
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
    ring

theorem absolute_mass_identity {ι : Type*} (s : Finset ι) (w v : ι → ℝ) :
    positiveMass s w v+negativeMass s w v = ∑ i ∈ s,w i*|v i| := by
  unfold positiveMass negativeMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0≤v i
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]
    ring
  · rw [max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h)),
      abs_of_nonpos (le_of_not_ge h)]
    ring

theorem smaller_mass_second_moment {ι : Type*} (s : Finset ι) (w v : ι → ℝ)
    (hw : ∀ i ∈ s,0≤w i) :
    let M := min (positiveMass s w v) (negativeMass s w v)
    let D := ∑ i ∈ s,w i*v i
    4*M*(M+|D|) ≤ (∑ i ∈ s,w i)*(∑ i ∈ s,w i*v i^2)-D^2 := by
  dsimp only
  have hs := signed_mass_identity s w v
  have ha := absolute_mass_identity s w v
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f := w) (g := fun i => w i*v i^2) (r := fun i => w i*|v i|)
    hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (fun i _ => by
      rw [mul_pow,sq_abs]
      exact le_of_eq (by ring))
  rw [← ha] at hcs
  rw [← hs]
  by_cases h : positiveMass s w v ≤ negativeMass s w v
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [hcs]
  · have h' := le_of_not_ge h
    rw [min_eq_right h',abs_of_nonneg (sub_nonneg.mpr h')]
    nlinarith only [hcs]

theorem combine_smaller_bounds {P N O E R : ℝ}
    (hOverlap : min P N+O≤E) (hOther : min P N≤R) :
    min P N ≤ min (E-O) R :=
  le_min (by linarith only [hOverlap]) hOther

theorem positive_of_smaller_and_net {P N B D : ℝ}
    (hM : min P N≤B) (hD : P-N≤D) :
    P≤B+max D 0 := by
  by_cases h : P≤N
  · rw [min_eq_left h] at hM
    linarith [le_max_right D 0]
  · rw [min_eq_right (le_of_not_ge h)] at hM
    linarith [le_max_left D 0]

theorem endpoint_combine {p r c A B₁ B₂ : ℝ}
    (heq : p=r+c) (hr : r≤A) (h₁ : c≤B₁) (h₂ : c≤B₂) :
    p≤A+min B₁ B₂ := by
  linarith only [heq,hr,le_min h₁ h₂]

theorem finite_cutoff_telescope (reading : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ range N,(reading j-reading (j+1))) = reading 0-reading N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    ring

end
end InnerMotion.Routes

#print axioms InnerMotion.Routes.rank_wait_bound
#print axioms InnerMotion.Routes.signed_log_product
#print axioms InnerMotion.Routes.norm_witness_upper
#print axioms InnerMotion.Routes.ordered_pair_trace
#print axioms InnerMotion.Routes.adams_trace
#print axioms InnerMotion.Routes.four_mask
#print axioms InnerMotion.Routes.weighted_pair_square
#print axioms InnerMotion.Routes.signed_mass_identity
#print axioms InnerMotion.Routes.absolute_mass_identity
#print axioms InnerMotion.Routes.smaller_mass_second_moment
#print axioms InnerMotion.Routes.combine_smaller_bounds
#print axioms InnerMotion.Routes.positive_of_smaller_and_net
#print axioms InnerMotion.Routes.endpoint_combine
#print axioms InnerMotion.Routes.finite_cutoff_telescope
