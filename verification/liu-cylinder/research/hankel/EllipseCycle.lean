import EllipseLattice

/-!
A signed difference of representation counts. The overlap contributes at
multiples of the dilating prime and is empty away from those multiples.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open Set

def reps (Q : Grid → ℤ) (n : ℤ) : ℤ := (shell Q n).ncard
def diff (n : ℤ) := reps A n - reps B n
def common (q : ℤ) (Q : Grid → ℤ) (n : ℤ) :=
  {v | Q v = q*n ∧ q ∣ v.1 ∧ q ∣ v.2}
def scale (q : ℤ) (v : Grid) : Grid := (q*v.1,q*v.2)

theorem scale_inj (q : ℤ) (hq : q ≠ 0) : Function.Injective (scale q) := by
  intro x y h
  exact Prod.ext (mul_left_cancel₀ hq (congrArg Prod.fst h))
    (mul_left_cancel₀ hq (congrArg Prod.snd h))

theorem overlap_image (q : ℤ) (hq : q ≠ 0) (Q : Grid → ℤ)
    (hd : ∀ v, Q (scale q v) = q^2*Q v) (n : ℤ) :
    common q Q n = scale q '' {v | q*Q v = n} := by
  ext v
  constructor
  · rintro ⟨he,⟨x,hx⟩,⟨y,hy⟩⟩
    have hv : scale q (x,y) = v := Prod.ext hx.symm hy.symm
    refine ⟨(x,y),?_,hv⟩
    change q*Q (x,y) = n
    apply mul_left_cancel₀ hq
    rw [← mul_assoc,← pow_two,← hd,hv,he]
  · rintro ⟨v,(e : q*Q v = n),rfl⟩
    exact ⟨by rw [hd,pow_two,mul_assoc,e],⟨v.1,rfl⟩,⟨v.2,rfl⟩⟩

theorem overlap_count (q : ℤ) (hq : q ≠ 0) (Q : Grid → ℤ)
    (hd : ∀ v, Q (scale q v) = q^2*Q v) (n : ℤ) :
    ((common q Q (q*n)).ncard:ℤ) = reps Q n ∧
    (¬ q ∣ n → (common q Q n).ncard = 0) := by
  simp only [overlap_image q hq Q hd, ncard_image_of_injective _ (scale_inj q hq)]
  constructor
  · simp [reps,shell,mul_right_inj' hq]
  · intro hn
    have he : {v | q*Q v = n} = ∅ := by
      ext v
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact fun h => hn ⟨Q v,h.symm⟩
    rw [he,ncard_empty]

theorem count_images (F G : Grid → Grid) (s t w z : Set Grid)
    (hF : Function.Injective F) (hG : Function.Injective G) (hs : s.Finite) (ht : t.Finite)
    (hu : (F '' s) ∪ (G '' t) = w) (ho : (F '' s) ∩ (G '' t) = z) :
    (w.ncard:ℤ)+z.ncard = s.ncard+t.ncard := by
  have h := ncard_union_add_ncard_inter _ _ (hs.image F) (ht.image G)
  rw [hu,ho,ncard_image_of_injective _ hF,ncard_image_of_injective _ hG] at h
  exact_mod_cast h

def Balance (q : ℤ) : Prop := ∀ n : ℤ,
    reps A (q*n) + (common q A n).ncard = reps B n + reps B n ∧
    reps B (q*n) + (common q B n).ncard = reps A n + reps B n

theorem two_balance : Balance 2 := by
  intro n
  exact ⟨count_images L R _ _ _ _ injL injR (finB n) (finB n) (coverA n) (overlapA n),
    count_images V U _ _ _ _ injV injU (finA n) (finB n) (coverB n) (overlapB n)⟩

theorem A_scale (q : ℤ) (p : Grid) : A (scale q p) = q^2*A p := by simp [scale,A];ring
theorem B_scale (q : ℤ) (p : Grid) : B (scale q p) = q^2*B p := by simp [scale,B];ring

theorem negate_away {q : ℤ} (hq : q ≠ 0) (h : Balance q) {n : ℤ} (hn : ¬ q ∣ n) :
    diff (q*n) = -diff n := by
  have ha := (overlap_count q hq A (A_scale q) n).2 hn
  have hb := (overlap_count q hq B (B_scale q) n).2 hn
  obtain ⟨h1,h2⟩ := h n
  rw [ha] at h1
  rw [hb] at h2
  unfold diff
  omega

theorem three_sum {q : ℤ} (hq : q ≠ 0) (h : Balance q) (n : ℤ) :
    diff n + diff (q*n) + diff (q^2*n) = 0 := by
  have ha := (overlap_count q hq A (A_scale q) n).1
  have hb := (overlap_count q hq B (B_scale q) n).1
  obtain ⟨h1,h2⟩ := h (q*n)
  rw [ha] at h1
  rw [hb] at h2
  rw [pow_two,mul_assoc]
  unfold diff
  linarith only [h1,h2]

theorem returns {q : ℤ} (hq : q ≠ 0) (h : Balance q) (n : ℤ) :
    diff (q^3*n) = diff n := by
  have h1 := three_sum hq h n
  have h2 := three_sum hq h (q*n)
  rw [←mul_assoc,←pow_two,←mul_assoc,←pow_succ] at h2
  linarith only [h1,h2]

theorem neutral {q : ℤ} (hq : q ≠ 0) (h : Balance q) {n : ℤ} (hn : ¬ q ∣ n) :
    diff (q^2*n) = 0 := by
  have h1 := three_sum hq h n
  rw [negate_away hq h hn] at h1
  omega

theorem at_two (n : ℤ) :
    diff n + diff (2*n) + diff (4*n) = 0 ∧ diff (8*n) = diff n := by
  exact ⟨three_sum (by decide) two_balance n,returns (by decide) two_balance n⟩

#print axioms negate_away
#print axioms three_sum
#print axioms neutral
#print axioms returns
#print axioms at_two
end FieldTarget.CylinderThesis.Ellipse
