import HelixFaceCount

/-! Two unequal entries forbid at most one turn count for a fixed choice of the other turns. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}



variable {α : Type*}

/-- One comparison whose entries differ rules out at most one turn count. -/
theorem at_most_one {x y a b r s : ℕ} (ha : 0 < a) (hxy : x ≠ y)
    (hr : (x+3*r)*a = (y+3*r)*b) (hs : (x+3*s)*a = (y+3*s)*b) :
    r = s := by
  have h : (x+3*r)*(y+3*s) = (x+3*s)*(y+3*r) := by
    apply Nat.eq_of_mul_eq_mul_right ha
    rw [mul_right_comm _ _ a,hr,mul_right_comm (x+3*s) _ a,hs]
    ring
  have hc : ((x:ℤ)+3*r)*(y+3*s) = ((x:ℤ)+3*s)*(y+3*r) := by exact_mod_cast h
  have he : ((x:ℤ)-y)*(r-s) = 0 := by linarith only [hc]
  have hn : (x:ℤ) ≠ y := by exact_mod_cast hxy
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn))

/-- With k comparisons of this kind, one of the k+1 possible turn counts survives. -/
theorem dodge (T : Finset α) (bad : α → ℕ → Prop)
    (h : ∀ i ∈ T, ∀ r s, bad i r → bad i s → r = s) :
    ∃ n ≤ T.card, ∀ i ∈ T, ¬bad i n := by
  classical
  let pick (i : α) := if hi : ∃ n, bad i n then hi.choose else 0
  have he : ¬range (T.card+1) ⊆ T.image pick := by
    intro hc
    have hm := (card_le_card hc).trans card_image_le
    rw [card_range] at hm
    omega
  obtain ⟨n,hn,hp⟩ := not_subset.mp he
  refine ⟨n,Nat.le_of_lt_succ (mem_range.mp hn),?_⟩
  intro i hi hb
  have hy : ∃ n, bad i n := ⟨n,hb⟩
  apply hp
  refine mem_image.mpr ⟨i,hi,?_⟩
  simp only [pick,dite_eq_left hy]
  exact h i hi _ _ hy.choose_spec hb

#print axioms at_most_one
#print axioms dodge
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
