import RowApplications

section
open Finset Real OrbWeights30 OrbRows30 OrbBend30
noncomputable section
namespace OrbNext30

variable {ι : Type*} [DecidableEq ι] (w z : ι → ℝ)
def Ucoef (s L : ℝ) := 1920*(s^2+s)+15360*s^2*L
def Wcoef (s L A : ℝ) := 3840*s*L*Real.exp 1/A

/-- The quantitative sieve may be used with a variable exponent, since
the constant in rows_bend is explicit. -/
theorem log_error {s R A g : ℝ} (hA : 0 < A) (hR : 0 < R)
    (hl : 1 ≤ Real.log (A*R^s)) :
    error s (1/Real.log (A*R^s)) (A*R^s) (g/R) =
      Ucoef s (Real.log (A*R^s))*g^2/R^2 +
      Wcoef s (Real.log (A*R^s)) A*g/(R*R^s) := by
  have hp : 0 < Real.log (A*R^s) := by linarith
  have he : (A*R^s)^(1/Real.log (A*R^s)) = Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by positivity),mul_div_cancel₀ _ hp.ne']
  unfold error Ucoef Wcoef
  rw [he,one_div,div_inv_eq_mul]
  ring

theorem square_scale {R s g U W : ℝ} (hR : 0 < R) (hg : 0 ≤ g) :
    g*R^(s-1)*(U*g^2/R^2+W*g/(R*R^s))^2 ≤
      2*(U^2*g^5*R^(s-5)+W^2*g^3*R^(-s-3)) := by
  have hd (u v : ℝ) : (u+v)^2 ≤ 2*(u^2+v^2) := by nlinarith [sq_nonneg (u-v)]
  refine (mul_le_mul_of_nonneg_left (hd _ _) (by positivity : 0 ≤ g*R^(s-1))).trans_eq ?_
  rw [Real.rpow_sub_one hR.ne',show s-5 = s-(5:ℕ) by norm_num,
      Real.rpow_sub_natCast hR.ne',show -s-3 = -s-(3:ℕ) by norm_num,
      Real.rpow_sub_natCast hR.ne',Real.rpow_neg hR.le]
  have hp : 0 < R^s := by positivity
  field_simp

/-- Both terms of the general edge estimate at the actual prime ordinate.
Ucoef and Wcoef are affine functions of the logarithm of A R^s. -/
theorem rows_general (split : ℕ → Prop) (hw : ∀ i, 0 ≤ w i)
    (a b d q f : Finset ι) (ha : a.Nonempty) (hb : b.Nonempty)
    (had : a ⊆ d) (hbd : b ⊆ d) (hsub : q ⊆ d ∪ f)
    {r K A R s g D : ℝ} (hr : 0 ≤ r) (hk : 0 < K)
    (hm : mass f w ≤ r*mass a w) (hn : mass f w ≤ r*mass b w)
    (hA : 0 < A) (hR : 0 < R) (hs : 0 < s) (hg : 1 ≤ g) (hx : 4 ≤ A*R^s)
    (hl : 1 ≤ Real.log (A*R^s)) (hvol : mass f w ≤ D*g*R^(s-1))
    (u : ι → ℝ) (hu : ∀ i ∈ a ∪ b ∪ f, u i ∈ Set.Icc 0 g)
    (hsep : ∀ i ∈ a, ∀ j ∈ b, g ≤ K*|u j-u i|)
    (hz : ∀ i ∈ a ∪ b ∪ f, z i = ordinate split A s (R+u i)) :
    OrbWeights30.loss q w z (OrbWeights30.fit d w z) ≤
      (1+6*K^2*r)*OrbWeights30.V w z d + 6*D*(1+2*K)^2*
        ((Ucoef s (Real.log (A*R^s)))^2*g^5*R^(s-5) +
         (Wcoef s (Real.log (A*R^s)) A)^2*g^3*R^(-s-3)) := by
  have hv : 0 < 1/Real.log (A*R^s) := one_div_pos.mpr (by linarith)
  have hv' : 1/Real.log (A*R^s) ≤ 1 := by rw [div_le_iff₀ (by linarith : 0 < Real.log (A*R^s))]; simpa using hl
  let U := Ucoef s (Real.log (A*R^s))
  let W := Wcoef s (Real.log (A*R^s)) A
  let E := (1+2*K)*(U*g^2/R^2+W*g/(R*R^s))
  have he : ∀ i ∈ a, ∀ j ∈ b, ∀ k ∈ f, ∃ t : ℝ,
      |t| ≤ K ∧ |1-t| ≤ K ∧ |z k-((1-t)*z i+t*z j)| ≤ E := by
    intro i hi j hj k hk'
    have hi' : i ∈ a ∪ b ∪ f := mem_union_left _ (mem_union_left _ hi)
    have hj' : j ∈ a ∪ b ∪ f := mem_union_left _ (mem_union_right _ hj)
    have hk'' : k ∈ a ∪ b ∪ f := mem_union_right _ hk'
    obtain ⟨heq,h1,h2⟩ := separated (by linarith : 0 < g) hk (hu i hi') (hu j hj') (hu k hk'')
      (hsep i hi j hj)
    refine ⟨_,h2,h1,?_⟩
    rw [hz k hk'',hz i hi',hz j hj']
    exact (rows_bend split hA hR hx hs hv hv' (hu i hi') (hu j hj') (hu k hk'') heq h1 h2).trans
      (mul_le_mul_of_nonneg_left (log_error (g := g) hA hR hl).le (by positivity))
  refine (extend w z hw d q f hsub).trans
    ((add_le_add le_rfl (edge w z hw a b d f ha hb had hbd hr hm hn he)).trans ?_)
  have hmass := mul_le_mul_of_nonneg_right hvol (sq_nonneg E)
  have hv0 : 0 ≤ D := by
    by_contra! h
    have hm0 : 0 ≤ mass f w := sum_nonneg fun i _ => hw i
    exact (not_lt_of_ge (hm0.trans hvol)) (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos h (by linarith)) (by positivity))
  have hs2 := mul_le_mul_of_nonneg_left
    (square_scale (s := s) (U := U) (W := W) hR (by linarith : 0 ≤ g))
    (show 0 ≤ D*(1+2*K)^2 by positivity)
  unfold E at hmass
  change _ ≤ (1+6*K^2*r)*OrbWeights30.V w z d + 6*D*(1+2*K)^2*
      (U^2*g^5*R^(s-5)+W^2*g^3*R^(-s-3))
  linarith only [hmass,hs2]
#print axioms log_error
#print axioms square_scale
#print axioms rows_general
end OrbNext30
end
end

