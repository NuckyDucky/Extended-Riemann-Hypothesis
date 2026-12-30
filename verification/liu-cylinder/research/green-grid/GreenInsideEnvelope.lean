import GreenInsideMenu

/-! Independent requests at the lifted arguments. A single weight exists
exactly when all finite selections satisfy a joint distance inequality. -/
noncomputable section
namespace GreenInsideEnvelope
open GreenInsideMenu Finset Real
variable {ι : Type*} {q : ℕ} {z r : ι → ℝ}

def Compatible (q : ℕ) (z r : ι → ℝ) : Prop :=
  ∀ (x : ℝ) (S : Finset ℤ) (a : ℤ → ι),
    ∑ k ∈ S, (r (a k) - |x + k * log q - z (a k)|) ≤ 1

def cone (z r : ι → ℝ) (x : ℝ) (i : ι) := max 0 (r i - |x-z i|)
def envelope (z r : ι → ℝ) (x : ℝ) := ⨆ i, cone z r x i

theorem necessary {W : ℝ → ℝ} (hw : Legal q W) (hr : ∀ i, r i ≤ W (z i)) :
    Compatible q z r := by
  intro x S a
  refine le_trans (sum_le_sum ?_) (hw.2.2 x S)
  intro k _
  rw [sub_le_iff_le_add,abs_sub_comm]
  exact (hr _).trans (hw.2.1 _ _)

theorem each (h : Compatible q z r) (x : ℝ) (i : ι) :
    cone z r x i ≤ envelope z r x := by
  have hb : BddAbove (Set.range (cone z r x)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨j,rfl⟩
    exact max_le zero_le_one (by simpa using h x {0} (fun _ => j))
  exact le_ciSup hb i

theorem dominates (h : Compatible q z r) (i : ι) : r i ≤ envelope z r (z i) := by
  exact le_trans (by simp [cone]) (each h _ i)

variable [Nonempty ι]

theorem least {W : ℝ → ℝ} (hw : Legal q W) (hr : ∀ i, r i ≤ W (z i)) (x : ℝ) :
    envelope z r x ≤ W x := by
  apply ciSup_le
  intro i
  apply max_le (hw.1 x)
  rw [sub_le_iff_le_add,abs_sub_comm]
  exact (hr _).trans (hw.2.1 _ _)

private theorem budget (x : ℝ) (S : Finset ℤ) (B : ℝ)
    (h : ∀ a : ℤ → ι, ∑ k ∈ S, cone z r (x + k * log q) (a k) ≤ B) :
    ∑ k ∈ S, envelope z r (x + k * log q) ≤ B := by
  induction S using Finset.induction_on generalizing B with
  | empty => simpa using h (fun _ => Classical.arbitrary ι)
  | @insert k S hk ih =>
    rw [sum_insert hk,← le_sub_iff_add_le]
    apply ciSup_le
    intro i
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ih
    intro a
    have he := h (Function.update a k i)
    rw [sum_insert hk,Function.update_self] at he
    rw [le_sub_iff_add_le,add_comm]
    refine le_trans ?_ he
    apply le_of_eq
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (show j ≠ k by rintro rfl; contradiction)]

theorem legal (h : Compatible q z r) : Legal q (envelope z r) := by
  refine ⟨fun x => le_trans (le_max_left _ _) (each h x (Classical.arbitrary ι)),?_,?_⟩
  · intro x y
    apply ciSup_le
    intro i
    have hy := each h y i
    unfold cone at hy ⊢
    apply max_le
    · exact add_nonneg ((le_max_left _ _).trans hy) (abs_nonneg _)
    · have hd : |y-z i| ≤ |x-z i| + |x-y| := by
        rw [abs_sub_comm x y,add_comm]
        exact abs_sub_le _ _ _
      linarith only [(le_max_right _ _).trans hy,hd]
  · intro x S
    apply budget
    intro a
    let f (k : ℤ) := r (a k) - |x + k * log q - z (a k)|
    have ht := h x (S.filter (fun k => 0 ≤ f k)) a
    rw [sum_filter] at ht
    refine le_trans (le_of_eq (sum_congr rfl ?_)) ht
    intro k _
    exact (max_def 0 (f k))

theorem criterion : Compatible q z r ↔ ∃ W, Legal q W ∧ ∀ i, r i ≤ W (z i) :=
  ⟨fun h => ⟨_,legal h,dominates h⟩,fun ⟨_,hw,hr⟩ => necessary hw hr⟩

#print axioms necessary
#print axioms each
#print axioms dominates
#print axioms least
#print axioms legal
#print axioms criterion
end GreenInsideEnvelope
