import HelixBase

/-! The two form counts may agree on a few samples while differing later.
Here equality is required at every point of an infinite grid. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Crossing Finset
variable {d N : ℕ}

def quiet (d N : ℕ) := {r ∈ marks d N | r.2 = 0}
def silent (ps : List ℕ) (N : ℕ) :=
  {g ∈ grids ps N | ∀ k, (g k).1 = (g k).2}

theorem draw_silent {ps : List ℕ} (hi : independent ps) (hN : 0 < N)
    {r : Mark ps.length} (hr : r ∈ marks ps.length N) :
    (∀ k, (draw N r k).1 = (draw N r k).2) ↔ r.2 = 0 := by
  obtain ⟨m,e,_,hf,hm,rfl⟩ := from_mark hi hN hr
  rw [draw_eq hi hf e hm]
  change (∀ k, reps A (scale ps k*(scale ps e*m)) = reps B (scale ps k*(scale ps e*m))) ↔
    diff m = 0
  constructor
  · intro h
    have hd := sub_eq_zero.mpr (h (step (chooseStep e)))
    rw [← diff,(after hi hf e _).1] at hd
    rcases mul_eq_zero.mp hd with hp | hp
    · have hx := recover_sign e
      rw [hp] at hx
      norm_num at hx
    exact hp
  · intro h k
    apply sub_eq_zero.mp
    rw [← diff,(after hi hf e _).1,h,mul_zero]

theorem silent_image {ps : List ℕ} (hi : independent ps) (hN : 0 < N) :
    silent ps N = draw N '' quiet ps.length N := by
  rw [silent,grids_image hi hN]
  ext g
  constructor
  · rintro ⟨⟨r,hr,rfl⟩,hs⟩
    exact ⟨r,⟨hr,(draw_silent hi hN hr).mp hs⟩,rfl⟩
  · rintro ⟨r,⟨hr,h⟩,rfl⟩
    exact ⟨⟨r,hr,rfl⟩,(draw_silent hi hN hr).mpr h⟩

def equalCount (d N : ℕ) := (quiet d N).ncard

theorem silent_count {ps : List ℕ} (hi : independent ps) (hN : 0 < N) :
    (silent ps N).ncard = equalCount ps.length N := by
  rw [silent_image hi hN]
  exact ((marks_injective hi hN).mono (show quiet ps.length N ⊆ marks ps.length N from
    fun _ h => h.1)).ncard_image

theorem quiet_iff (hN : 0 < N) (r : Mark d) :
    r ∈ quiet d N ↔ r.2 = 0 ∧ 3 * weight r.1 ∣ N := by
  constructor
  · rintro ⟨⟨b,c,he,hd⟩,hz⟩
    have hb : 0 < b := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right
      (show 0 < weight r.1 * b * c from he.symm ▸ hN))
    rw [hz] at hd
    have hh := (chi_zero c).mp ((mul_eq_zero.mp hd.symm).resolve_left (by positivity))
    obtain ⟨t,rfl⟩ := hh
    exact ⟨hz,b*t,by rw [← he]; ring⟩
  · rintro ⟨hz,b,he⟩
    exact ⟨⟨b,3,by rw [he]; ring,by rw [hz,(chi_zero 3).mpr (dvd_refl _),mul_zero]⟩,hz⟩

theorem quiet_start (hN : 0 < N) :
    equalCount 0 N = if 3 ∣ N then 1 else 0 := by
  have h : quiet 0 N = if 3 ∣ N then {((fun _ => 0),0)} else ∅ := by
    ext r
    rw [quiet_iff hN]
    split <;> simp_all [weight,Prod.ext_iff,Subsingleton.elim r.1 (fun _ => 0)]
  rw [equalCount,h]
  split <;> simp

#print axioms draw_silent
#print axioms silent_count
#print axioms quiet_iff
#print axioms quiet_start
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
