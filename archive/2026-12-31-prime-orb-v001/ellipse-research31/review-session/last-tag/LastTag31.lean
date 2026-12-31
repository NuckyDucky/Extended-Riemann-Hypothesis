import UnitGrid31

noncomputable section
namespace SuperZeta.UnitGrid31
open Filter

def lastTag (f : ℕ → ℂ) (n N : ℕ) (η : ℂ) (k : ℕ) : ℂ :=
  if k = N+2*n+1 then f k + η else f k

theorem tag_before (f : ℕ → ℂ) (n N : ℕ) (η : ℂ) {k : ℕ} (hk : k < N+2*n+1) :
    lastTag f n N η k = f k := ite_eq_right hk.ne

theorem tag_at (f : ℕ → ℂ) (n N : ℕ) (η : ℂ) :
    lastTag f n N η (N+2*n+1) = f (N+2*n+1) + η := ite_eq_left rfl

theorem block_before (f : ℕ → ℂ) (n N : ℕ) (η : ℂ) (r m : ℕ)
    (h : m+2*r ≤ N+2*n+2) :
    block (lastTag f n N η) r m = block f r m := by
  unfold block
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  simp only [Matrix.of_apply]
  exact tag_before f n N η (by omega)

/-- Expansion along the last row. Every cofactor in that row is unchanged. -/
theorem block_last (f : ℕ → ℂ) (n N : ℕ) (η : ℂ) :
    block (lastTag f n N η) (n+1) (N+1) =
      block f (n+1) (N+1) + η * block f n (N+1) := by
  let A (g : ℕ → ℂ) := Matrix.of fun i j : Fin (n+1) => g (N+1+j.val+i.val)
  let l := Fin.last n
  let g := lastTag f n N η
  have hl : l.val = n := rfl
  have hminor (j : Fin (n+1)) :
      (A g).submatrix l.succAbove j.succAbove =
      (A f).submatrix l.succAbove j.succAbove := by
    apply Matrix.ext
    intro a b
    simp only [l,Fin.succAbove_last, Matrix.submatrix_apply, A, Matrix.of_apply,
      Fin.val_castSucc]
    have hb := (j.succAbove b).isLt
    exact tag_before f n N η (by omega)
  have hc : ((A f).submatrix l.succAbove l.succAbove).det = block f n (N+1) := by
    rw [show l.succAbove = Fin.castSucc from Fin.succAbove_last]
    rfl
  change (A g).det = (A f).det + _
  rw [← sub_eq_iff_eq_add', Matrix.det_succ_row (A g) l,
    Matrix.det_succ_row (A f) l, ← Finset.sum_sub_distrib, Finset.sum_eq_single l]
  · rw [hminor, hc, hl, show A g l l = A f l l + η by
        change lastTag f n N η (N+1+l.val+l.val) = f (N+1+l.val+l.val) + η
        exact ite_eq_left (by omega)]
    rw [show (-1:ℂ)^(n+n) = 1 by rw [← two_mul,pow_mul]; norm_num]
    ring
  · intro j _ hj
    have hne : j.val ≠ n := fun h => hj (Fin.ext (h.trans hl.symm))
    have hv : A g l j = A f l j := tag_before f n N η (k := N+1+j.val+l.val) (by omega)
    rw [hminor, hv, sub_self]
  · simp

theorem ratio_last (f : ℕ → ℂ) (n N : ℕ) (η : ℂ) (h : block f n (N+1) ≠ 0) :
    ratio (lastTag f n N η) n N =
      ratio f n N + η * block f n N / block f (n+1) N := by
  rw [ratio,ratio,block_last,block_before f n N η (n+1) N (by omega),
    block_before f n N η n (N+1) (by omega),block_before f n N η n N (by omega)]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  linear_combination η * block f n N * (block f (n+1) N)⁻¹ * (mul_inv_cancel₀ h)

theorem data_last (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℂ, ratio (lastTag data n N η) n N =
      ratio data n N + η * block data n N / block data (n+1) N := by
  filter_upwards [eventually_valid n] with N h η
  exact ratio_last data n N η h.2.2.1

theorem data_force (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℂ, ∃! η : ℂ, ratio (lastTag data n N η) n N = z := by
  filter_upwards [eventually_valid n,data_last n] with N h hr z
  obtain ⟨ha,hb,_,_⟩ := h
  refine ⟨(z-ratio data n N) * block data (n+1) N / block data n N, ?_, ?_⟩
  · dsimp only
    rw [hr,div_mul_cancel₀ _ hb,mul_div_cancel_right₀ _ ha]
    ring
  · intro η hη
    rw [hr] at hη
    rw [eq_div_iff hb, ← hη, add_sub_cancel_left,div_mul_cancel₀ _ ha]

end SuperZeta.UnitGrid31

#print axioms SuperZeta.UnitGrid31.tag_before
#print axioms SuperZeta.UnitGrid31.tag_at
#print axioms SuperZeta.UnitGrid31.block_before
#print axioms SuperZeta.UnitGrid31.block_last
#print axioms SuperZeta.UnitGrid31.ratio_last
#print axioms SuperZeta.UnitGrid31.data_last
#print axioms SuperZeta.UnitGrid31.data_force
