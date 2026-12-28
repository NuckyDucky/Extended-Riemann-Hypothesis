import RayBox
import RayPeriod
import RayMass

/-! ## Moving averages of a wide interval and the exact period bound -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

def smooth (a b L v : ℝ) := ∫ u in (0:ℝ)..L, parity u * box a b (v+u)

lemma edge_box (a b v y : ℝ) : ∃ l r : ℝ, l ≤ r ∧ r-l = |v-y| ∧
    ∀ u, parity u * box a b (v+u) ≤ parity u * box a b (y+u) + box l r u := by
  rcases le_total v y with le | le
  · refine ⟨b-y,b-v,by linarith,by rw [abs_of_nonpos (by linarith : v-y ≤ 0)]; ring,?_⟩
    intro u
    unfold box
    have hi := parity_le u
    have lo := parity_nonneg u
    split_ifs <;> grind
  · refine ⟨a-v,a-y,by linarith,by rw [abs_of_nonneg (sub_nonneg.mpr le)];ring,?_⟩
    intro u
    unfold box
    have hi := parity_le u
    have lo := parity_nonneg u
    split_ifs <;> grind

variable {L a b h : ℝ} {N : ℕ}

lemma smooth_drift (hL : 0 ≤ L) (a b v y : ℝ) :
    smooth a b L v ≤ smooth a b L y + |v-y| := by
  obtain ⟨l,r,lr,eq,bd⟩ := edge_box a b v y
  have e := intervalIntegral.integral_mono_on hL (parity_box_add_int v a b _ _)
    ((parity_box_add_int y a b _ _).add (box_int l r _ _)) (fun u _ => bd u)
  rw [intervalIntegral.integral_add (parity_box_add_int ..) (box_int ..)] at e
  exact e.trans (add_le_add le_rfl ((box_cost hL lr).trans_eq eq))

lemma smooth_nonneg (hL : 0 ≤ L) (a b v : ℝ) : 0 ≤ smooth a b L v :=
  intervalIntegral.integral_nonneg_of_forall hL fun u => mul_nonneg (parity_nonneg u) (box_nonneg ..)

lemma int_sum {ι : Type} {S : Finset ι} {f : ι → ℝ → ℝ} {x y : ℝ}
    (fi : ∀ i ∈ S, IntervalIntegrable (f i) volume x y) :
    IntervalIntegrable (fun u => ∑ i ∈ S, f i u) volume x y := by
  have eq : (fun u => ∑ i ∈ S, f i u) = ∑ i ∈ S, f i := by funext u; rw [Finset.sum_apply]
  rw [eq]
  exact IntervalIntegrable.sum S fi

lemma smooth_period (hL : 0 ≤ L) (hh : 0 < h) (ab : b = a + (N:ℝ)*h) (v : ℝ) (S : Finset ℤ) :
    ∑ k ∈ S, smooth a b L (v+k*h) ≤ N * massK L := by
  let f := fun k : ℤ => fun u => parity u * box a b (v+k*h+u)
  have fi (k) (_ : k ∈ S) : IntervalIntegrable (f k) volume 0 L := parity_box_add_int ..
  have one (u : ℝ) : ∑ k ∈ S, f k u ≤ (N:ℝ) * parity u := by
    unfold f
    rw [← mul_sum,mul_comm (N:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (parity_nonneg _)
    simp_rw [show ∀ k : ℤ, v+k*h+u = v+u+k*h from fun _ => by ring,ab]
    exact box_total hh (v+u) a N S
  have le := intervalIntegral.integral_mono_on hL (int_sum fi)
    ((parity_int _ _).const_mul (N:ℝ)) (fun u _ => one u)
  rw [intervalIntegral.integral_finsetSum fi,intervalIntegral.integral_const_mul] at le
  exact le

lemma smooth_inner (hL : log 2 ≤ L) {v : ℝ} (h₁ : a ≤ v) (h₂ : v+log 2 < b) :
    1/4 ≤ smooth a b L v := by
  have hp := log_pos (show (1:ℝ)<2 by norm_num)
  have eq : massK (log 2) = smooth a b (log 2) v := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [Set.uIcc_of_le hp.le] at hu
    rw [box,ite_eq_left (show a ≤ v+u ∧ v+u < b by constructor <;> linarith only [h₁,h₂,hu.1,hu.2]),mul_one]
  refine (mass_lower (le_refl (log 2))).trans (eq.le.trans ?_)
  exact intervalIntegral.integral_mono_interval le_rfl hp.le hL
    (Eventually.of_forall (fun u => mul_nonneg (parity_nonneg u) (box_nonneg ..))) (parity_box_add_int ..)

lemma smooth_zero {v : ℝ} (hL : 0 ≤ L) (off : v+L < a ∨ b ≤ v) :
    smooth a b L v = 0 := by
  suffices smooth a b L v = ∫ _ in (0:ℝ)..L, (0:ℝ) by simpa using this
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le hL] at hu
  have h : ¬(a ≤ v+u ∧ v+u < b) := by
    rintro ⟨i,j⟩
    rcases off with l|l <;> linarith only [l,i,j,hu.1,hu.2]
  rw [box,ite_eq_right h,mul_zero]

#print axioms smooth_drift
#print axioms smooth_period
#print axioms smooth_inner
#print axioms smooth_zero
end OrbArithmetic.Sharp
