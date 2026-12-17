import LiuBetween

/-!
Classify the information retained by an arbitrary integral middle mark.
All weights are abstract slot values. The signed-coordinate comparison
uses one coordinate only. The full comparison uses the whole quaternion.
-/

noncomputable section
namespace PrimeHorn.InnerPaint.Between

/-- Original two slot reading. -/
def plain (x y : ℤ) : Quaternion ℤ :=
  (x : Quaternion ℤ) * interaction .turn + (y : Quaternion ℤ) * interaction .reverseTurn

/-- The original insertion with an arbitrary middle mark. -/
def middle (q : Quaternion ℤ) (x y : ℤ) : Quaternion ℤ :=
  (x : Quaternion ℤ) * fwd q + (y : Quaternion ℤ) * rev q

theorem plain_components (x y : ℤ) :
    plain x y = ⟨3*(x+y), 3*(x-y), 3*(x-y), 3*(y-x)⟩ := by
  unfold plain
  rw [interaction_table.2.1,interaction_table.2.2.1]
  apply Quaternion.ext <;> simp <;> ring

theorem full_fiber (x y a b : ℤ) :
    plain x y = plain a b ↔ weighted x y = weighted a b := by
  rw [injective,plain_components,plain_components]
  constructor
  · intro h
    have hr := congrArg (fun z : Quaternion ℤ => z.re) h
    have hi := congrArg (fun z : Quaternion ℤ => z.imI) h
    change 3*(x+y) = 3*(a+b) at hr
    change 3*(x-y) = 3*(a-b) at hi
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem signed_fibers (x y a b : ℤ) :
    ((plain x y).imI = (plain a b).imI ↔ x-y = a-b) ∧
    ((weighted x y).imK = (weighted a b).imK ↔ x-y = a-b) := by
  rw [plain_components,plain_components,decode,decode]
  change (3*(x-y) = 3*(a-b) ↔ _) ∧ (36*(y-x) = 36*(b-a) ↔ _)
  omega

theorem exact_columns (x y a b : ℤ) :
    (colA x y = colA a b ∧ colB x y = colB a b) ↔ weighted x y = weighted a b := by
  rw [injective]
  unfold colA colB
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

private def dot (u v : Quaternion ℤ) : ℤ :=
  u.re*v.re + u.imI*v.imI + u.imJ*v.imJ + u.imK*v.imK

private theorem dot_zero (u : Quaternion ℤ) : dot u u = 0 ↔ u = 0 := by
  unfold dot
  constructor
  · intro h
    have hr : u.re*u.re = 0 := by
      nlinarith [sq_nonneg u.re, sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]
    have hi : u.imI*u.imI = 0 := by
      nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]
    have hj : u.imJ*u.imJ = 0 := by
      nlinarith [sq_nonneg u.imJ, sq_nonneg u.imK]
    have hk : u.imK*u.imK = 0 := by omega
    simp only [mul_self_eq_zero] at hr hi hj hk
    exact Quaternion.ext u 0 hr hi hj hk
  · rintro rfl
    simp

theorem sum_mark (q : Quaternion ℤ) :
    fwd q + rev q = ⟨72*q.re,36*(q.imJ-q.imK),36*(q.imI-q.imK),-36*(q.imI+q.imJ)⟩ := by
  unfold fwd rev
  rw [interaction_table.2.1,interaction_table.2.2.1]
  apply Quaternion.ext <;> simp <;> ring

theorem sum_zero (q : Quaternion ℤ) :
    fwd q + rev q = 0 ↔ q = 0 := by
  constructor
  · rw [sum_mark]
    intro h
    have hr := congrArg (fun z : Quaternion ℤ => z.re) h
    have hi := congrArg (fun z : Quaternion ℤ => z.imI) h
    have hj := congrArg (fun z : Quaternion ℤ => z.imJ) h
    have hk := congrArg (fun z : Quaternion ℤ => z.imK) h
    change 72*q.re = 0 at hr
    change 36*(q.imJ-q.imK) = 0 at hi
    change 36*(q.imI-q.imK) = 0 at hj
    change -36*(q.imI+q.imJ) = 0 at hk
    apply Quaternion.ext <;> simp <;> omega
  · rintro rfl
    simp [fwd,rev]

private theorem projections (q : Quaternion ℤ) (x y : ℤ) :
    (x+y)*dot (fwd q+rev q) (fwd q+rev q) = 2*dot (fwd q+rev q) (middle q x y) ∧
    (x-y)*dot (fwd q-rev q) (fwd q-rev q) = 2*dot (fwd q-rev q) (middle q x y) := by
  rw [sum_mark,difference]
  unfold middle fwd rev
  rw [interaction_table.2.1,interaction_table.2.2.1]
  constructor <;> simp [dot] <;> ring

/-- A zero mark erases everything. A nonzero mark on the original axis
keeps exactly the sum. Any other mark keeps both input weights. -/
theorem middle_fiber (q : Quaternion ℤ) (x y a b : ℤ) :
    middle q x y = middle q a b ↔
      (q = 0 ∨ x+y = a+b) ∧
      ((q.imI = q.imJ ∧ q.imK = -q.imI) ∨ x-y = a-b) := by
  rw [← invisible_iff]
  constructor
  · intro h
    obtain ⟨hp,hm⟩ := projections q x y
    rw [h,← (projections q a b).1] at hp
    rw [h,← (projections q a b).2] at hm
    constructor
    · by_cases hs : fwd q + rev q = 0
      · exact Or.inl ((sum_zero q).mp hs)
      exact Or.inr (mul_right_cancel₀ (mt (dot_zero _).mp hs) hp)
    · by_cases hd : fwd q - rev q = 0
      · exact Or.inl (sub_eq_zero.mp hd)
      exact Or.inr (mul_right_cancel₀ (mt (dot_zero _).mp hd) hm)
  · rintro ⟨hq,hd⟩
    rcases hq with rfl | hs
    · simp [middle,fwd,rev]
    rcases hd with ht | hd
    · unfold middle
      rw [ht,← add_mul,← add_mul,← Int.cast_add,← Int.cast_add,hs]
    obtain ⟨rfl,rfl⟩ : x = a ∧ y = b := by omega
    rfl

end PrimeHorn.InnerPaint.Between
end

#print axioms PrimeHorn.InnerPaint.Between.full_fiber
#print axioms PrimeHorn.InnerPaint.Between.signed_fibers
#print axioms PrimeHorn.InnerPaint.Between.exact_columns
#print axioms PrimeHorn.InnerPaint.Between.middle_fiber
