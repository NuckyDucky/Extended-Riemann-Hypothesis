import RayDyadic
import RayMoments
import RayFine

/-! ## Signed sharp interval and differences of adjacent cells -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open scoped ENNReal

variable {n : ℕ} {C : Finset Cell} {h R : ℝ}

abbrev Signs (C : Finset Cell) := Option (↥C) → Bool

def stairs (n : ℕ) (σ : Signs C) (v : ℝ) :=
  (∑ p : (↥C), sgn σ (some p) * box p.val.1 p.val.2 v) / (n+1:ℝ)

def pulse (n : ℕ) (h : ℝ) (σ : Signs C) (v : ℝ) :=
  sgn σ none * box 0 h v + (stairs n σ v - stairs n σ (v-h))

def ends (C : Finset Cell) := C.image Prod.fst ∪ C.image Prod.snd

def jumps (C : Finset Cell) (h : ℝ) :=
  ({0,h} : Finset ℝ) ∪ (ends C ∪ (ends C).image (· + h))

lemma jump_bound : (jumps C h).card ≤ 2+4*C.card := by
  have e : (ends C).card ≤ C.card+C.card :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  have t : (jumps C h).card ≤ 2+((ends C).card+(ends C).card) := by
    refine (card_union_le ..).trans (Nat.add_le_add ?_
      ((card_union_le ..).trans (Nat.add_le_add (le_refl _) card_image_le)))
    exact (card_insert_le _ _).trans (by simp)
  omega

lemma box_nonneg (x y v : ℝ) : 0 ≤ box x y v := by unfold box; split <;> norm_num
lemma box_abs (x y v : ℝ) : |box x y v| ≤ 1 := by unfold box; split <;> norm_num

lemma box_constant {x y v w δ : ℝ} (vw : |v-w| ≤ δ) (a : δ < |v-x|) (b : δ < |v-y|) :
    box x y v = box x y w := by
  rw [abs_le] at vw
  rw [lt_abs] at a b
  unfold box
  split_ifs <;> simp_all only [not_and_or,not_le,not_lt] <;> grind

lemma stair_eq (n : ℕ) (σ : Signs C) {v y δ : ℝ} (vw : |v-y| ≤ δ)
    (good : ∀ x ∈ ends C, δ < |v-x|) :
    stairs n σ v = stairs n σ y := by
  unfold stairs
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [box_constant vw (good p.val.1 (mem_union_left _ (mem_image_of_mem _ p.property)))
    (good p.val.2 (mem_union_right _ (mem_image_of_mem _ p.property)))]

lemma pulse_eq (n : ℕ) (σ : Signs C) {v y δ : ℝ} (vw : |v-y| ≤ δ)
    (good : ¬Near (jumps C h) δ v) :
    pulse n h σ v = pulse n h σ y := by
  have g (x) (a : x ∈ jumps C h) : δ < |v-x| := lt_of_not_ge (fun b => good ⟨x,a,b⟩)
  have l := stair_eq n σ vw (fun x hx => g _ (mem_union_right _ (mem_union_left _ hx)))
  have r : stairs n σ (v-h) = stairs n σ (y-h) := by
    refine stair_eq n σ (δ := δ) (by simpa using vw) ?_
    intro x hx
    rw [show v-h-x = v-(x+h) by ring]
    exact g _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hx)))
  rw [pulse,pulse,l,r,box_constant vw (g 0 (by simp [jumps])) (g h (by simp [jumps]))]

namespace Tree

variable (t : Tree n 0 R C) (σ : Signs C)
include t

lemma stair_size (v : ℝ) : |stairs n σ v| ≤ 1 := by
  have p : (0:ℝ) < n+1 := by positivity
  rw [stairs,abs_div,abs_of_pos p,div_le_iff₀ p,one_mul]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_mul,sgn_abs,one_mul,abs_of_nonneg (box_nonneg ..)]
  have eq : ∑ p : (↥C), box p.val.1 p.val.2 v = ∑ p ∈ C, box p.1 p.2 v :=
    C.sum_attach (fun p => box p.1 p.2 v)
  rw [eq]
  have qual : C.filter (fun p => p.1 ≤ v ∧ v < p.2) = C.filter (hit v) := by
    ext p; simp [hit]
  unfold box
  rw [← sum_filter,qual,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast t.cover v

lemma stair_out {v : ℝ} (hv : ¬(0 ≤ v ∧ v < R)) : stairs n σ v = 0 := by
  rw [stairs]
  suffices (∑ p : (↥C), sgn σ (some p)*box p.val.1 p.val.2 v) = 0 by rw [this,zero_div]
  apply sum_eq_zero
  intro p _
  obtain ⟨hl,_,hr⟩ := t.sub _ p.property
  rw [box,ite_eq_right (fun b => hv ⟨hl.trans b.1,b.2.trans_le hr⟩),mul_zero]

lemma pulse_size (h v : ℝ) : |pulse n h σ v| ≤ 3 := by
  unfold pulse
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,sgn_abs,one_mul]
  have b := abs_sub (stairs n σ v) (stairs n σ (v-h))
  linarith only [box_abs 0 h v,b,t.stair_size σ v,t.stair_size σ (v-h)]

lemma pulse_out (hr : h ≤ R) (hh : 0 < h) {v : ℝ} (hv : ¬(0 ≤ v ∧ v ≤ 2*R)) :
    pulse n h σ v = 0 := by
  rw [pulse,t.stair_out σ (v := v) (by rintro ⟨a,b⟩; exact hv ⟨a,by linarith⟩),
    t.stair_out σ (v := v-h) (by rintro ⟨a,b⟩; exact hv ⟨by linarith, by linarith⟩),
    box,ite_eq_right (by rintro ⟨a,b⟩; exact hv ⟨a,by linarith⟩)]
  ring

end Tree

#print axioms jump_bound
#print axioms pulse_eq
#print axioms Tree.stair_size
#print axioms Tree.pulse_size
#print axioms Tree.pulse_out
end OrbArithmetic.Sharp
