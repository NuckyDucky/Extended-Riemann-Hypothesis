import HelixMasks

/-! The top corner and the single omissions attain the minimum number
of fixed pair readings through the product at every height 4·3^(d+t). -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Crossing
variable {ps : List ℕ} {ι : Type}

theorem twins (hi : independent ps) {u : ℕ} (hu : 1 < u) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ free ps a ∧ free ps b ∧ mass a = 2*(u:ℤ) ∧
      mass b = 2*(u:ℤ) ∧ diff a ≠ diff b := by
  have hp := Nat.zero_lt_of_lt hu
  obtain ⟨a,h₁,ha,ma,da⟩ := realize_shape hi (by decide : 0 < 1) hp
  obtain ⟨b,h₂,hb,mb,db⟩ := realize_shape hi hp (by decide : 0 < 1)
  refine ⟨a,b,h₁,h₂,ha,hb,by simpa using ma,by simpa using mb,?_⟩
  rw [da,db,show chi 1 = 1 by decide]
  have hc : chi u ≤ 1 := by unfold chi;split_ifs <;> norm_num
  have hp' : 1 < (u:ℤ) := by exact_mod_cast hu
  push_cast
  linarith

theorem required_support (hi : independent ps) (t : ℕ) {q : ι → Fin ps.length → ℕ}
    (hc : ∀ l, scale ps (q l) ≤ (ps.prod:ℤ))
    (hd : determines ps (2*3^(ps.length+t)) q) (j : Option (Fin ps.length)) :
    ∃ l, ∀ i, q l i = 0 ↔ some i = j := by
  let u := cost j * 3^t
  have hu : 1 < u := by
    have hc' : 1 < cost j := by cases j <;> simp [cost]
    exact hc'.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨a,b,h₁,h₂,ha,hb,ma,mb,hx⟩ := twins hi hu
  let e := mask j
  have hm (x : ℤ) (hp : 0 < x) (hf : free ps x) (h : mass x = 2*(u:ℤ)) :
      observe ps (scale ps e*x) ∈ grids ps (2*3^(ps.length+t)) := by
    refine ⟨_,mul_pos (scale_positive hi e) hp,?_,rfl⟩
    have hh : mass (scale ps e*x) = height e * mass x := (grid hi hf e).2
    rw [hh,h]
    unfold e u
    push_cast
    rw [pow_add]
    linear_combination 2*(3:ℤ)^t * mask_size j
  have hv := visible_iff hi ha hb (ma.trans mb.symm) hx e
  have hdiff := (hv (visit j)).mpr (mask_is_seen j)
  have hsep : ∃ l, observe ps (scale ps e*a) (q l) ≠ observe ps (scale ps e*b) (q l) := by
    by_contra! hf
    exact hdiff (congrFun (hd _ (hm a h₁ ha ma) _ (hm b h₂ hb mb) hf) (visit j))
  obtain ⟨l,hl⟩ := hsep
  exact ⟨l,support hi j _ (hc l) ((hv _).mp hl)⟩

theorem minimum_fixed [Fintype ι] (hi : independent ps) (t : ℕ)
    {q : ι → Fin ps.length → ℕ} (hc : ∀ l, scale ps (q l) ≤ (ps.prod:ℤ))
    (hd : determines ps (2*3^(ps.length+t)) q) :
    ps.length + 1 ≤ Fintype.card ι := by
  choose f hf using required_support hi t hc hd
  have hinj : Function.Injective f := by
    intro j k he
    have hs (i : Fin ps.length) : some i = j ↔ some i = k := by
      rw [← hf j i,← hf k i,he]
    cases j with
    | some i => exact (hs i).mp rfl
    | none =>
      cases k with
      | none => rfl
      | some i => exact ((hs i).mpr rfl).symm
  simpa using Fintype.card_le_of_injective f hinj

/-- Existence of a fixed schedule of exactly that size. -/
theorem optimal_fixed (hi : independent ps) (t : ℕ) :
    ∃ q : Fin (ps.length+1) → Fin ps.length → ℕ,
      (∀ l, scale ps (q l) ≤ (ps.prod:ℤ)) ∧ determines ps (2*3^(ps.length+t)) q := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Option (Fin ps.length)) =
    ps.length + 1 by simp)
  refine ⟨fun i => visit (e.symm i),fun i => visit_le hi _,?_⟩
  intro g hg h hh hs
  exact fixed_visits hi _ _ hg _ hh (fun i => by simpa using hs (e i))

#print axioms required_support
#print axioms minimum_fixed
#print axioms optimal_fixed
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
