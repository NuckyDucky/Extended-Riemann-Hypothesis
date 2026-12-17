import LiuNested
import LiuThetaSectionShear

/-! Liu, pp. 12–14. Apply the original theta shear and signed corner
reading to a single comparator and to a triple of simultaneous pairs. -/
noncomputable section
namespace PrimeHorn.InnerPaint.Opening
open SuperZetaResearch.LiuComparison Triplet

abbrev Pair := ℤ × ℤ
def ordered (p : Pair) : Pair := (min p.1 p.2, max p.1 p.2)
def gap (p : Pair) := (Between.weighted p.1 p.2).imK

theorem shear (p : Pair) :
    (thetaShear (-(AddMonoidHom.id ℤ)) p.swap).swap = (p.1,p.2-p.1) ∧
    gap p = 36*(thetaShear (-(AddMonoidHom.id ℤ)) p.swap).1 := by
  simp [thetaShear,gap,Between.decode,sub_eq_add_neg]

theorem level (p : Pair) (t : ℤ) :
    (t ≤ (ordered p).1 ↔ t ≤ p.1 ∧ t ≤ p.2) ∧
    (t ≤ (ordered p).2 ↔ t ≤ p.1 ∨ t ≤ p.2) := by
  simp [ordered,le_min_iff,le_max_iff]

theorem gap_eq (p : Pair) : gap p = 36*(p.2-p.1) := by rw [gap,Between.decode]
theorem sorted (p : Pair) :
    gap (ordered p) = |gap p| ∧
    (ordered p).1 + (ordered p).2 = p.1+p.2 ∧
    (ordered p).1^2+(ordered p).2^2 = p.1^2+p.2^2 := by
  rw [gap_eq,gap_eq]
  rcases le_total p.1 p.2 with h|h
  · simp [ordered,min_eq_left h,max_eq_right h,abs_of_nonneg (show 0 ≤ 36*(p.2-p.1) by omega)]
  · simp [ordered,min_eq_right h,max_eq_left h,abs_of_nonpos (show 36*(p.2-p.1) ≤ 0 by omega),
      add_comm]
    ring

def dot (p q : Pair) := p.1*q.1 + p.2*q.2
def gain (p q : Pair) := dot (ordered p) (ordered q) - dot p q

/-- Only a relative sign change can increase contact. -/
theorem signed_contact (p q : Pair) :
    2592*gain p q = |gap p * gap q| - gap p * gap q := by
  have eq (a b : Pair) : 2592 * dot a b =
      1296*(a.1+a.2)*(b.1+b.2)+gap a*gap b := by
    rw [gap_eq,gap_eq]
    unfold dot
    ring
  rw [gain,mul_sub,eq,eq,(sorted p).1,(sorted q).1,(sorted p).2.1,
    (sorted q).2.1,abs_mul]
  ring

theorem positive_iff (p q : Pair) : 0 < gain p q ↔ gap p * gap q < 0 := by
  have h := signed_contact p q
  rcases le_total 0 (gap p * gap q) with he|he
  · rw [abs_of_nonneg he] at h
    omega
  · rw [abs_of_nonpos he] at h
    omega

/-- Reuse the original single-tag frame on three *differences*.
The sums of the pairs stay in the unpainted sorted output. -/
def tag (p : Pair) := paint (gap p) 0 0
def record (p q r : Pair) := (ordered p, ordered q, ordered r, fresh (tag p) (tag q) (tag r))

theorem restore (p q : Pair) (ho : ordered p = ordered q) (ht : tag p = tag q) : p=q := by
  have h := (sorted p).2.1
  rw [ho,(sorted q).2.1] at h
  rw [tag,tag,same_iff,gap_eq,gap_eq] at ht
  exact Prod.ext (by omega) (by omega)

theorem recover_three (p q r x y z : Pair) :
    record p q r = record x y z ↔ p=x ∧ q=y ∧ r=z := by
  constructor
  · intro h
    simp only [record,Prod.mk.injEq] at h
    obtain ⟨a,b,c,d⟩ := h
    have plane (s : Pair) : flat (tag s) := in_plane ..
    obtain ⟨i,j,k⟩ := (fresh_injective _ _ _ _ _ _ (plane q) (plane r) (plane y) (plane z)).mp d
    exact ⟨restore p x a i, restore q y b j, restore r z c k⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

/-- The two sorted profiles here agree, but their original contact differs. -/
theorem lost_order : ordered (1,0) = ordered (0,1) ∧
    gain (1,0) (1,0) = 0 ∧ gain (1,0) (0,1) = 1 := by decide +kernel
end PrimeHorn.InnerPaint.Opening
end
open PrimeHorn.InnerPaint.Opening
#print axioms shear
#print axioms sorted
#print axioms signed_contact
#print axioms positive_iff
#print axioms recover_three
#print axioms lost_order
