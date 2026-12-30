import GreenFixedRun

noncomputable section
namespace GreenFixedMany
open GreenFixedMotion GreenFixedRun GreenWaveCell GreenWordWeight GreenFieldEnergy
open FieldTarget DyadicPrimeWindow Finset Real
open scoped Classical
variable (L : Type) [Field L] [NumberField L] {κ δ u : ℝ}

def ends (κ δ u : ℝ) := (s (u+1) ((1+δ/2)*(u+1))).filter fun k =>
  exp ((1/2+κ)*u)/8 < centeredSplitPrimeCellScore L k - variation L (steps L κ u) k

theorem whole (hk' : κ < 1/2) (hd : 0 < δ) (hu : 0 ≤ u) (ht : (2+δ)/δ ≤ u)
    {k : ℕ} (he : k ∈ ends L κ δ u) :
    steps L κ u ≤ k ∧ ∀ l ≤ steps L κ u, k-l ∈ s u ((1+δ)*u) ∧
      exp ((1/2+κ)*u)/8 < centeredSplitPrimeCellScore L (k-l) := by
  obtain ⟨hm,hv⟩ := mem_filter.mp he
  obtain ⟨hl,hr⟩ := GreenWordInterior.inside hk' hd hu ht hm
  have hq := small L κ u
  refine ⟨by omega,fun l hle => ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩⟩
  have hh := (abs_le.mp (history L (Q := steps L κ u) (k := k)
    (j := k-l) (by omega) (by omega))).2
  linarith only [hv,hh]

theorem mass (hk : 0 < κ) (hd : 0 < δ) (hu : 0 ≤ u)
    (hp : exp (κ*(u+1)) < pos (centeredSplitPrimeCellScore L) (u+1) ((1+δ/2)*(u+1))) :
    exp (κ*u)/4 < ∑ k ∈ ends L κ δ u,
      h (u+1) ((1+δ/2)*(u+1)) k * centeredSplitPrimeCellScore L k := by
  let a := u+1
  let b := (1+δ/2)*(u+1)
  let A := exp ((1/2+κ)*u)/8
  let f := centeredSplitPrimeCellScore L
  let Q := steps L κ u
  let r := fun k => f k - variation L Q k
  have ha : 0 ≤ A := by unfold A; positivity
  have hv : a ≤ b := by unfold a b; nlinarith
  have hc := hp.trans_le (residual L Q (by linarith) hv)
  have hx := GreenFixedCylinder.excess r a b ha
  rw [mul_add,mul_sum] at hx
  have hm : (∑ k ∈ s a b, 2*exp (-a/2) *
      (GreenFixedCylinder.dz a b k * max (r k-A) 0)) ≤
      ∑ k ∈ ends L κ δ u, h a b k * f k := by
    change _ ≤ ∑ k ∈ (s a b).filter (fun k => A < r k), h a b k * f k
    rw [sum_filter]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_assoc,← GreenFixedCylinder.width]
    split
    · rename_i hlt
      apply mul_le_mul_of_nonneg_left _ (h_nonneg _ _ _)
      rw [max_eq_left (sub_nonneg.mpr hlt.le)]
      unfold r
      linarith only [ha,vpos L Q k]
    · rename_i hn
      rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hn)),mul_zero]
  have hs := GreenWordFailure.scale κ u
  unfold GreenWordFailure.H at hs
  have ht : 2*exp (-a/2)*A ≤ exp (κ*u)/4 := by
    unfold a A
    linarith only [hs]
  have he : exp (κ*u) ≤ exp (κ*(u+1)) := exp_le_exp.mpr (by linarith)
  have hf : charge L Q a ≤ exp (κ*u)/2 := fee L hu
  change exp (κ*(u+1)) < pos r a b + charge L Q a at hc
  change exp (κ*u)/4 < ∑ k ∈ ends L κ δ u, h a b k * f k
  linarith only [he,hc,hx,ht,hm,hf]

theorem point {b : ℝ} (hu : 0 ≤ u) {k : ℕ} (hm : k ∈ s (u+1) b) :
    h (u+1) b k * centeredSplitPrimeCellScore L k ≤ 1 / exp (u/2) := by
  have ha : 0 ≤ u+1 := by linarith
  have hl := (mem_Ico.mp hm).1
  have hk : 0 < k := lt_of_lt_of_le (Nat.le_floor (by simpa using Real.one_le_exp ha)) hl
  have hw := clipped ha hm
  rw [cap,max_eq_right hl] at hw
  have hs : centeredSplitPrimeCellScore L k ≤ k := by
    rw [centeredSplitPrimeCellScore]
    exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ =>
      Real.log_natCast_nonneg i))).trans (Nat.cast_le.mpr (Nat.sub_le _ _))
  have hr := (GreenWordInterior.root_lower hu).trans (root_mono hl)
  calc
    _ ≤ h (u+1) b k * k := mul_le_mul_of_nonneg_left hs (h_nonneg _ _ _)
    _ ≤ width k * k := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)
    _ ≤ 1 / root k := by rw [mul_comm]; exact first hk
    _ ≤ _ := one_div_le_one_div_of_le (exp_pos _) hr

theorem count (hk : 0 < κ) (hd : 0 < δ) (hu : 0 ≤ u)
    (hp : exp (κ*(u+1)) < pos (centeredSplitPrimeCellScore L) (u+1) ((1+δ/2)*(u+1))) :
    exp ((1/2+κ)*u)/4 < ((ends L κ δ u).card : ℝ) := by
  have he := (mass L hk hd hu hp).trans_le
    (sum_le_sum fun k he => point L hu (mem_filter.mp he).1)
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_one_div,lt_div_iff₀ (exp_pos _),
    div_mul_eq_mul_div,← exp_add,show κ*u+u/2 = (1/2+κ)*u by ring] at he
  exact he

#print axioms whole
#print axioms mass
#print axioms point
#print axioms count
end GreenFixedMany
