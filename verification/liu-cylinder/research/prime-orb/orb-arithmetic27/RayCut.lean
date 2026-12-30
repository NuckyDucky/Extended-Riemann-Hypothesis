import RayWide

/-! ## Half open prime counts and an exact primitive for translating intervals -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes Primes.Round
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

abbrev Prime := Nat.Primes
abbrev Weight := Prime → ℝ

def upTo (x : ℝ) : Finset Prime := (range (⌊exp x⌋₊+1)).subtype Nat.Prime
def loc (p : Prime) : ℝ := log p.val
def segment (l r : ℝ) := (upTo r).filter fun p => l ≤ loc p
def lower (t : ℝ) := (upTo t).filter fun p => loc p < t
def cut (w : Weight) (t : ℝ) := ∑ p ∈ lower t, w p
def inc (w : Weight) (t a : ℝ) := cut w (t+a) - cut w t

def box (l r v : ℝ) : ℝ := if l ≤ v ∧ v < r then 1 else 0
def score (P : Finset Prime) (w : Weight) (t : ℝ) (f : ℝ → ℝ) :=
  ∑ p ∈ P, w p * f (loc p-t)

lemma ppos (p : Prime) : (0:ℝ) < p.val := by exact_mod_cast p.property.pos

lemma loc_pos (p : Prime) : 0 < loc p := log_pos (by exact_mod_cast p.property.one_lt)

lemma mem_upTo {p : Prime} {x : ℝ} : p ∈ upTo x ↔ loc p ≤ x := by
  unfold loc
  rw [log_le_iff_le_exp (ppos p)]
  exact Finset.mem_subtype.trans (Finset.mem_range.trans
    (Nat.lt_succ_iff.trans (Nat.le_floor_iff (exp_pos _).le)))

lemma mem_segment {p : Prime} {l r : ℝ} :
    p ∈ segment l r ↔ l ≤ loc p ∧ loc p ≤ r := by
  rw [segment,mem_filter,mem_upTo,and_comm]

lemma mem_lower {p : Prime} {x : ℝ} : p ∈ lower x ↔ loc p < x := by
  rw [lower,mem_filter,mem_upTo,and_iff_right_of_imp (fun h => h.le)]

lemma segment_count (l r : ℝ) : ((segment l r).card:ℝ) ≤ exp r+1 := by
  have h : (segment l r).card ≤ ⌊exp r⌋₊+1 := by
    refine (card_filter_le ..).trans ?_
    have h' : Set.InjOn (fun p : Prime => p.val) (upTo r : Set Prime) :=
      fun _ _ _ _ e => Subtype.ext e
    rw [← card_image_of_injOn h']
    refine le_trans (b := (range (⌊exp r⌋₊+1)).card) (card_le_card ?_) (by rw [card_range])
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact Finset.mem_subtype.mp hp
  exact (Nat.cast_le.mpr h).trans (by push_cast; exact add_le_add (Nat.floor_le (exp_pos _).le) le_rfl)

lemma cut_mono {w : Weight} (hw : ∀ p, 0 ≤ w p) : Monotone (cut w) := by
  intro x y le
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => mem_lower.mpr ((mem_lower.mp h).trans_le le))
    (fun _ _ _ => hw _)

lemma cut_nonneg {w : Weight} (hw : ∀ p, 0 ≤ w p) (t : ℝ) : 0 ≤ cut w t :=
  sum_nonneg fun _ _ => hw _

lemma cut_left (w : Weight) (t : ℝ) : ∀ᶠ y in 𝓝[≤] t, cut w y = cut w t := by
  have h : ∀ᶠ y : ℝ in 𝓝[≤] t, ∀ p ∈ lower t, loc p < y :=
    (eventually_all_finset (lower t)).mpr (fun p hp =>
      (eventually_gt_nhds (mem_lower.mp hp)).filter_mono nhdsWithin_le_nhds)
  filter_upwards [h,self_mem_nhdsWithin] with y hy hyt
  have eq : lower y = lower t := by
    ext p
    exact ⟨fun h => mem_lower.mpr ((mem_lower.mp h).trans_le hyt),fun h => mem_lower.mpr (hy _ h)⟩
  rw [cut,eq,cut]

lemma box_score {P : Finset Prime} (w : Weight) {t l r : ℝ} (lr : l ≤ r)
    (covers : ∀ p, t+l ≤ loc p → loc p < t+r → p ∈ P) :
    score P w t (box l r) = cut w (t+r) - cut w (t+l) := by
  have sub : lower (t+l) ⊆ lower (t+r) := fun _ h => mem_lower.mpr
    ((mem_lower.mp h).trans_le (add_le_add le_rfl lr))
  unfold score cut box
  simp only [mul_ite,mul_one,mul_zero]
  rw [← sum_filter,← sum_sdiff_eq_sub sub]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  rw [mem_filter,Finset.mem_sdiff,mem_lower,mem_lower,not_lt]
  constructor
  · rintro ⟨_,h,j⟩
    constructor <;> linarith
  · rintro ⟨a,b⟩
    exact ⟨covers p b a,by constructor <;> linarith⟩

lemma inc_sum (w : Weight) {t a : ℝ} (ha : 0 ≤ a) :
    inc w t a = ∑ p ∈ (upTo (t+a)).filter (fun p => t ≤ loc p ∧ loc p < t+a), w p := by
  unfold inc cut
  have sub : lower t ⊆ lower (t+a) := fun _ h => mem_lower.mpr
    ((mem_lower.mp h).trans_le (le_add_of_nonneg_right ha))
  rw [← sum_sdiff_eq_sub sub]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  rw [mem_filter,mem_upTo,Finset.mem_sdiff,mem_lower,mem_lower,not_lt]
  exact ⟨fun h => ⟨h.1.le,h.2,h.1⟩,fun h => ⟨h.2.2,h.2.1⟩⟩

#print axioms segment_count
#print axioms cut_left
#print axioms box_score
#print axioms inc_sum
end OrbArithmetic.Sharp
