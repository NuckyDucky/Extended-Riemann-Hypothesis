import GreenGridSites

/-! Any collection of enough disjoint half-width grid segments is
itself admissible as a dilation band with a smaller parameter. -/
noncomputable section
namespace GreenGrid.Direct
open Real Filter NumberField Finset FieldTarget FieldTarget.PrimePairs AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}


variable {s : Scale q P} {a : ℝ}
def start (s : Scale q P) (a : ℝ) := site s.b P.c (P.c/2) a
def tiles (s : Scale q P) (a : ℝ) := ticks s.b P.c (P.c/2) a
def ends (s : Scale q P) (a : ℝ) (j : ℕ) :=
  (exp (start s a j), exp (start s a j + P.c/2))

theorem room (s : Scale q P) : P.c ≤ 2*log s.b := by
  have hm : 1 < (s.m:ℝ) := by exact_mod_cast s.m_ge
  have h := (mul_pos P.c_pos (log_pos hm)).trans_le s.regH.le_card
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.H.intervals.card from Nat.cast_pos.mp h)
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have l := (s.regH.subset (s.H.interval_subset hi ⟨le_rfl,(s.H.lt i hi).le⟩)).1
  have r := (s.regH.subset (s.H.interval_subset hi ⟨(s.H.lt i hi).le,le_rfl⟩)).2
  have hl : -log s.b ≤ log i.1 := by simpa [one_div] using log_le_log (by positivity) l
  have hr := log_le_log ((s.H.pos i hi).trans (s.H.lt i hi)) r
  linarith only [hl,hr,s.regH.length i hi]

theorem fits (s : Scale q P) (ha : 0 ≤ a) (ha' : a < P.c/2) :
    ((tiles s a).card : ℝ) * (P.c/2) ≤ 2 * log s.b := by
  have hd : 0 < P.c-P.c/2 := by linarith only [P.c_pos]
  have hx : 0 ≤ 2 * log s.b-P.c/2-a := by linarith only [room s,ha']
  have he := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hx hd.le))
  rw [tiles,ticks,card_range,Nat.cast_add,Nat.cast_one]
  linarith only [he,ha]

theorem inside (ha : 0 ≤ a) (ha' : a < P.c/2) {j : ℕ} (hj : j ∈ tiles s a) :
    -log s.b ≤ start s a j ∧ start s a j + P.c/2 ≤ log s.b := by
  have hn : (j:ℝ)+1 ≤ (tiles s a).card := by
    have he : j+1 ≤ (tiles s a).card := by
      rw [tiles,ticks,card_range]
      exact mem_range.mp hj
    exact_mod_cast he
  have hp := P.c_pos
  have hw := (le_div_iff₀ (show 0 < P.c-P.c/2 by linarith)).mp
    (Nat.floor_le (show 0 ≤ (2*log s.b-P.c/2-a)/(P.c-P.c/2) from
      div_nonneg (by linarith only [ha',room s]) (by linarith only [hp])))
  rw [tiles,ticks,card_range,Nat.cast_add,Nat.cast_one] at hn
  have hc := mul_le_mul_of_nonneg_right hn hp.le
  unfold start site
  constructor
  · linarith only [ha,mul_nonneg (Nat.cast_nonneg j) hp.le]
  · linarith only [hc,hw]

theorem disjoint_steps (s : Scale q P) (a : ℝ) {j k : ℕ} (h : j < k) :
    start s a j + P.c/2 ≤ start s a k := by
  have he : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k from h)
  unfold start site
  linarith only [mul_le_mul_of_nonneg_right he P.c_pos.le]

theorem injection (s : Scale q P) (a : ℝ) : Function.Injective (ends s a) := by
  intro j k h
  have he := Real.exp_injective (show exp (start s a j) = exp (start s a k) from congrArg Prod.fst h)
  rcases lt_trichotomy j k with hl|hl|hl
  · linarith only [disjoint_steps s a hl,he,P.c_pos]
  · exact hl
  · linarith only [disjoint_steps s a hl,he,P.c_pos]

def bandOf (s : Scale q P) (a : ℝ) (I : Finset ℕ) : Band where
  intervals := I.image (ends s a)
  pos := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact exp_pos _
  lt := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact exp_lt_exp.mpr (lt_add_of_pos_right _ (half_pos P.c_pos))
  separated := by
    intro i hi j hj hne
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hj
    rcases lt_or_gt_of_ne (ne_of_apply_ne (ends s a) hne) with h|h
    · exact Or.inl (exp_le_exp.mpr (disjoint_steps s a h))
    · exact Or.inr (exp_le_exp.mpr (disjoint_steps s a h))

theorem packed {I : Finset ℕ} {z : ℝ} (hz : 0 < z) (hz' : z ≤ P.c/4)
    (ha : 0 ≤ a) (ha' : a < P.c/2) (hI : I ⊆ tiles s a)
    (hn : z * log s.m ≤ (I.card:ℝ)) :
    RegularH s.b s.m z (bandOf s a I) := by
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hc : (bandOf s a I).card = I.card := card_image_of_injective I (injection s a)
  refine ⟨?_,by rwa [hc],?_,?_⟩
  · intro t ht
    obtain ⟨i,hi,ht⟩ := (bandOf s a I).mem_carrier.mp ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hl,hu⟩ := inside ha ha' (hI hj)
    refine ⟨le_trans ?_ ht.1,le_trans ht.2 ?_⟩
    · simpa only [ends,exp_neg,exp_log hb,one_div] using exp_le_exp.mpr hl
    · simpa only [ends,exp_log hb] using exp_le_exp.mpr hu
  · rw [hc,← div_eq_inv_mul, le_div_iff₀ hz]
    have hw := fits s ha ha'
    have hbm := log_le_log hb (show (s.b:ℝ) ≤ s.m by exact_mod_cast s.b_le_m)
    have hcc : (I.card:ℝ) ≤ (tiles s a).card := by exact_mod_cast card_le_card hI
    linarith only [hw,hbm,mul_le_mul_of_nonneg_right hcc P.c_pos.le,
      mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg I.card)]
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    simp only [ends,log_exp]
    linarith only [hz,hz']

#print axioms room
#print axioms fits
#print axioms inside
#print axioms disjoint_steps
#print axioms injection
#print axioms packed
end GreenGrid.Direct
