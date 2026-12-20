import HelixFixed

/-! Each witness designates a different set of zero offsets.
The product cap forces these sets to be disjoint tests. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset Crossing
variable {d : ℕ}

def mask (j : Option (Fin d)) (i : Fin d) : ℕ := 1 + visit j i
def cost {d : ℕ} : Option (Fin d) → ℕ
  | none => 2
  | some _ => 3

theorem mask_size (j : Option (Fin d)) : height (mask j) * cost j = 2*3^d := by
  cases j with
  | none =>
    simp [height,mask,visit,cost,mul_comm]
  | some i =>
    have he (l : Fin d) (hl : l ∈ univ.erase i) :
        ((mask (some i) l:ℤ)+1) = 3 := by simp [mask,visit,(mem_erase.mp hl).1]
    have h₁ : (3:ℤ)^d = ∏ _ : Fin d, (3:ℤ) := by simp
    rw [height,← mul_prod_erase _ _ (mem_univ i),prod_congr rfl he,h₁,
      ← mul_prod_erase _ (fun _ : Fin d => (3:ℤ)) (mem_univ i)]
    simp [mask,visit,cost]
    ring

theorem all_positive_eq_top {ps : List ℕ} (hi : independent ps) (k : Fin ps.length → ℕ)
    (hc : scale ps k ≤ (ps.prod:ℤ)) (h : ∀ i, 0 < k i) (i : Fin ps.length) : k i = 1 := by
  by_contra hn
  have hl : ∀ l, 1 + oneAt i l ≤ k l := by
    intro l
    have := h l
    unfold oneAt
    split
    · subst l;omega
    omega
  have hx := (scale_mono hi (fun l => 1 + oneAt i l) k hl).trans hc
  rw [scale_add ps (fun _ => 1), product_scale, one_step] at hx
  have hp : 0 < (ps.prod:ℤ) := by exact_mod_cast product_pos hi
  have hq : (1:ℤ) < ps.get i := by exact_mod_cast (member hi (List.get_mem ps i)).1.one_lt
  exact (not_lt_of_ge hx) (by simpa using mul_lt_mul_of_pos_left hq hp)

theorem support {ps : List ℕ} (hi : independent ps) (j : Option (Fin ps.length))
    (k : Fin ps.length → ℕ) (hc : scale ps k ≤ (ps.prod:ℤ))
    (hs : ∀ i, (mask j i + k i)%3 ≠ 2) (i : Fin ps.length) :
    k i = 0 ↔ some i = j := by
  have hw (l : Fin ps.length) (hz : k l = 0) : some l = j := by
    by_contra hn
    exact hs l (by simp [mask,visit,hn,hz])
  refine ⟨hw i,?_⟩
  rintro rfl
  by_contra hn
  have hp (l : Fin ps.length) : 0 < k l := by
    refine Nat.pos_of_ne_zero ?_
    intro he
    have hh := Option.some.inj (hw l he)
    exact hn (hh ▸ he)
  exact hs i (by simp [mask,visit,all_positive_eq_top hi k hc hp])

theorem mask_is_seen (j : Option (Fin d)) (i : Fin d) :
    (mask j i + visit j i)%3 ≠ 2 := by
  unfold mask visit
  split <;> decide

#print axioms mask_size
#print axioms support
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
