import HelixHeights

/-!
Two adaptive observations of both counts can be fooled as soon as there
are two independent axes. The initial answer must be fixed before the
second offset is chosen.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners
open Crossing Finset
variable {d : ℕ}

/-- Choose two exponents whose shifted product is fixed in advance.
The first wave vanishes at the first query, the second at a later choice. -/
theorem two_masks (a b : ℕ) :
    ∃ H : ℤ, ∀ c : ℕ, ∃ x y : ℕ,
      ((x:ℤ)+a+1) * ((y:ℤ)+b+1) = H ∧ wave (x+a) = 0 ∧ wave (y+c) = 0 := by
  refine ⟨3*((a:ℤ)+1)*(b+1)*(b+2)*(b+3),?_⟩
  intro c
  have pick (u y : ℕ) (hy : (y+c)%3 = 2)
      (hu : ((u:ℤ)+1)*(y+b+1) = ((b:ℤ)+1)*(b+2)*(b+3)) :
      ∃ x y : ℕ, ((x:ℤ)+a+1) * ((y:ℤ)+b+1) = 3*((a:ℤ)+1)*(b+1)*(b+2)*(b+3) ∧
        wave (x+a) = 0 ∧ wave (y+c) = 0 := by
    refine ⟨2+2*a+3*((a+1)*u),y,?_,?_,by simp [wave,hy]⟩
    · push_cast
      linear_combination 3*((a:ℤ)+1) * hu
    · have he : (2+2*a+3*((a+1)*u)+a)%3 = 2 := by omega
      simp [wave,he]
  rcases show c%3 = 2 ∨ c%3 = 1 ∨ c%3 = 0 by omega with h|h|h
  · apply pick (b*b+5*b+5) 0 (by omega)
    push_cast
    ring
  · apply pick (b*b+4*b+2) 1 (by omega)
    push_cast
    ring
  · apply pick (b*b+3*b+1) 2 (by omega)
    push_cast
    ring

theorem hide_two (hd : 2 ≤ d) (k : Fin d → ℕ) :
    ∃ H : ℤ, ∀ l : Fin d → ℕ, ∃ e : Fin d → ℕ,
      height (fun i => e i+k i) = H ∧ factor (fun i => e i+k i) = 0 ∧
        factor (fun i => e i+l i) = 0 := by
  obtain ⟨d,rfl⟩ : ∃ u, d = u+2 := ⟨d-2,by omega⟩
  obtain ⟨H,h⟩ := two_masks (k 0) (k (Fin.succ 0))
  refine ⟨H * height (fun i : Fin d => k i.succ.succ),?_⟩
  intro l
  obtain ⟨x,y,hxy,hx,hy⟩ := h (l (Fin.succ 0))
  let e : Fin (d+2) → ℕ := Fin.cons x (Fin.cons y (fun _ => 0))
  refine ⟨e,?_,?_,?_⟩
  · unfold height
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [e,Fin.cons_zero,Fin.cons_succ,zero_add,Nat.cast_add]
    rw [← mul_assoc,hxy]
  · apply prod_eq_zero (mem_univ 0)
    exact hx
  · apply prod_eq_zero (mem_univ (Fin.succ 0))
    exact hy

theorem scale_positive {ps : List ℕ} (hi : independent ps) (e : Fin ps.length → ℕ) :
    0 < scale ps e := by
  refine prod_pos ?_
  intro i _
  apply pow_pos
  exact_mod_cast (member hi (List.get_mem ps i)).1.pos

def observe (ps : List ℕ) (n : ℤ) (k : Fin ps.length → ℕ) := pair (scale ps k*n)

/-- No deterministic two-query strategy identifies all positive-start grids.
Each answer is the entire pair. Offsets have no bound. -/
theorem two_fail {ps : List ℕ} (hi : independent ps) (hd : 2 ≤ ps.length)
    (k : Fin ps.length → ℕ) (next : ℤ × ℤ → (Fin ps.length → ℕ)) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ observe ps x k = observe ps y k ∧
      observe ps x (next (observe ps x k)) = observe ps y (next (observe ps y k)) ∧
      ∃ j, observe ps x j ≠ observe ps y j := by
  obtain ⟨hv,m,hm,hu,hdm,hmm⟩ := fresh hi
  obtain ⟨H,h⟩ := hide_two hd k
  let a := (H*4/3,H*4/3)
  obtain ⟨e,hh,hk,hl⟩ := h (next a)
  let x := scale ps e*m
  let y := scale ps e*59
  have mx : ∀ j, mass (scale ps j*x) = height (fun i => e i+j i)*4 := by
    intro j
    exact (after hi hu e j).2.trans (by rw [hmm])
  have my : ∀ j, mass (scale ps j*y) = height (fun i => e i+j i)*4 := by
    intro j
    exact (after hi hv e j).2.trans (by rw [seed59.2])
  have dx : ∀ j, diff (scale ps j*x) = factor (fun i => e i+j i)*(-2) := by
    intro j
    exact (after hi hu e j).1.trans (by rw [hdm])
  have dy : ∀ j, diff (scale ps j*y) = factor (fun i => e i+j i)*4 := by
    intro j
    exact (after hi hv e j).1.trans (by rw [seed59.1])
  have same (j) : observe ps x j = observe ps y j ↔ factor (fun i => e i+j i) = 0 := by
    rw [observe,observe,same_pair _ _ ((mx j).trans (my j).symm),dx,dy]
    omega
  have ha : observe ps x k = a := by
    rw [observe,← invert,mx,dx,hh,hk]
    simp [a]
  have hxy := (same k).mpr hk
  refine ⟨x,y,mul_pos (scale_positive hi e) hm,mul_pos (scale_positive hi e) (by decide),
    hxy,?_,step (chooseStep e),?_⟩
  · rw [← hxy,ha]
    exact (same _).mpr hl
  · intro he
    have hr := recover_sign e
    rw [(same _).mp he] at hr
    norm_num at hr

#print axioms two_masks
#print axioms hide_two
#print axioms two_fail
end FieldTarget.CylinderThesis.Ellipse.Corners
