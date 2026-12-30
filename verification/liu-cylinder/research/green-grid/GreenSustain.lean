import GreenTraffic

/-! One dual-quaternion mark per nonempty block. Read the block at any
incoming value. The moving margin can be zero or the retained threshold.
The multiplication below is a custom composition of two summaries. -/
noncomputable section
namespace GreenSustain
open Finset PrimeHorn PrimeHorn.AllRanks GreenWaveCell GreenRankCarry
open GreenTraffic GreenQuaternionMark GreenDeepSigns

variable (P : PlaceChoices) (u v d : ℝ) (τ : ℕ → ℝ) {a b c : ℕ}

def motion (a b : ℕ) := -d * fall P a b

def state (hab : a < b) : H :=
  ⟨∑ k ∈ Ico a b, h u v k,
   motion P d a b,
   (Ico a b).inf' (Finset.nonempty_Ico.mpr hab) (fun k => motion P d a (k+1) - τ k),
   ∑ k ∈ Ico a b, h u v k * motion P d a (k+1)⟩

def join (L R : H) : H :=
  ⟨L.re + R.re, L.imI + R.imI, min L.imJ (L.imI + R.imJ),
   L.imK + R.imK + L.imI * R.re⟩

def link (L R : DualNumber H) := mark (join (unmark L) (unmark R))

theorem join_assoc (L R S : H) : join (join L R) S = join L (join R S) := by
  apply Quaternion.ext <;> simp only [join,add_min,min_assoc,add_assoc]
  ring

theorem link_assoc (L R S : DualNumber H) : link (link L R) S = link L (link R S) := by
  rw [link,link,link,link,recover,recover,join_assoc]

theorem change_at (hab : a ≤ b) : motion P d a b = d * (Y b - Y a) := by
  rw [motion, movement P hab]
  ring

theorem live {k : ℕ} (hk : a ≤ k) : d * Y a + motion P d a (k+1) = d * X k := by
  rw [change_at P d (hk.trans (Nat.le_succ k)),next_score]
  ring

theorem split_motion (hab : a ≤ b) (hbc : b ≤ c) :
    motion P d a c = motion P d a b + motion P d b c := by
  rw [motion,motion,motion,through P hab hbc,mul_add]

theorem minimum (hab : a < b) (r : ℝ) :
    r ≤ (state P u v d τ hab).imJ ↔ ∀ k ∈ Ico a b, r ≤ motion P d a (k+1) - τ k := by
  simp only [state,Finset.le_inf'_iff]

theorem merge_min (hab : a < b) (hbc : b < c) :
    (state P u v d τ (hab.trans hbc)).imJ =
      min (state P u v d τ hab).imJ (motion P d a b + (state P u v d τ hbc).imJ) := by
  have cut (r : ℝ) : r ≤ (state P u v d τ (hab.trans hbc)).imJ ↔
      r ≤ min (state P u v d τ hab).imJ (motion P d a b + (state P u v d τ hbc).imJ) := by
    rw [le_min_iff,← sub_le_iff_le_add',minimum,minimum,minimum]
    constructor
    · intro hr
      constructor
      · exact fun k hk => hr k (mem_Ico.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.trans hbc⟩)
      · intro k hk
        obtain ⟨hl,hh⟩ := mem_Ico.mp hk
        have he := hr k (mem_Ico.mpr ⟨hab.le.trans hl,hh⟩)
        rw [split_motion P d hab.le (hl.trans (Nat.le_succ k))] at he
        linarith only [he]
    · rintro ⟨h₁,h₂⟩ k hk
      obtain ⟨hl,hh⟩ := mem_Ico.mp hk
      rcases lt_or_ge k b with h|h
      · exact h₁ k (mem_Ico.mpr ⟨hl,h⟩)
      · rw [split_motion P d hab.le (h.trans (Nat.le_succ k))]
        linarith only [h₂ k (mem_Ico.mpr ⟨h,hh⟩)]
  exact le_antisymm ((cut _).mp le_rfl) ((cut _).mpr le_rfl)

theorem merge_area (hab : a < b) (hbc : b < c) :
    (state P u v d τ (hab.trans hbc)).imK =
      (state P u v d τ hab).imK + (state P u v d τ hbc).imK +
        motion P d a b * (state P u v d τ hbc).re := by
  simp only [state]
  rw [← sum_Ico_consecutive _ hab.le hbc.le,add_assoc,mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [split_motion P d hab.le ((mem_Ico.mp hk).1.trans (Nat.le_succ k))]
  ring

theorem compose (hab : a < b) (hbc : b < c) :
    state P u v d τ (hab.trans hbc) = join (state P u v d τ hab) (state P u v d τ hbc) := by
  apply Quaternion.ext
  · exact (sum_Ico_consecutive (h u v) hab.le hbc.le).symm
  · exact split_motion P d hab.le hbc.le
  · exact merge_min P u v d τ hab hbc
  · exact merge_area P u v d τ hab hbc

theorem recursive (hab : a < b) (hbc : b < c) :
    link (mark (state P u v d τ hab)) (mark (state P u v d τ hbc)) =
      mark (state P u v d τ (hab.trans hbc)) := by
  rw [link,recover,recover,compose P u v d τ hab hbc]

theorem survives (hab : a < b) :
    0 < d * Y a + (state P u v d τ hab).imJ ↔ ∀ k ∈ Ico a b, τ k < d * X k := by
  rw [add_comm (d * Y a),← neg_lt_iff_pos_add]
  simp only [state,Finset.lt_inf'_iff]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  rw [← live P d (mem_Ico.mp hk).1]
  constructor <;> intro he <;> linarith

def read (z : H) (y : ℝ) := z.re * y + z.imK

theorem area_read (hab : a < b) :
    read (state P u v d τ hab) (d * Y a) = ∑ k ∈ Ico a b, h u v k * (d * X k) := by
  simp only [read,state,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_add,live P d (mem_Ico.mp hk).1]

theorem following {p : ℕ} (hpa : p ≤ a) (hab : a < b) :
    0 < d * Y p + motion P d p a + (state P u v d τ hab).imJ ↔
      ∀ k ∈ Ico a b, τ k < d * X k := by
  rw [change_at P d hpa, show d * Y p + d * (Y a - Y p) = d * Y a by ring,survives]

theorem negative_after {i : ℕ} (hi : i < a) (hab : a < b) :
    X i < fall P (i+1) a + (state P u v (-1) τ hab).imJ ↔
      ∀ k ∈ Ico a b, τ k < -X k := by
  have e := following P u v (-1) τ (show i+1 ≤ a from hi) hab
  rw [next_score,motion] at e
  simp only [neg_mul,one_mul,neg_neg] at e
  rw [← e]
  constructor <;> intro he <;> linarith

theorem positive_after {i : ℕ} (hi : i < a) (hab : a < b) :
    -X i < -fall P (i+1) a + (state P u v 1 τ hab).imJ ↔
      ∀ k ∈ Ico a b, τ k < X k := by
  have e := following P u v 1 τ (show i+1 ≤ a from hi) hab
  rw [next_score,motion] at e
  simp only [neg_mul,one_mul] at e
  rw [← e]
  constructor <;> intro he <;> linarith

#print axioms join_assoc
#print axioms link_assoc
#print axioms change_at
#print axioms live
#print axioms split_motion
#print axioms minimum
#print axioms merge_min
#print axioms merge_area
#print axioms compose
#print axioms recursive
#print axioms survives
#print axioms area_read
#print axioms following
#print axioms negative_after
#print axioms positive_after
end GreenSustain
