import SquareFreshSeries

/-! Unfold the squared coordinate back to the s-plane. The two preimages
are s and 1-s. At the branch point the analytic order itself doubles. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.SpectralReview
open Finset
variable (K : Type) [Field K] [NumberField K]

def squarePoint (s : ℂ) : ℂ := (s-1/2)^2

theorem away_order {s : ℂ} (hs : s ≠ 1/2) :
    analyticOrderNatAt (mixedThetaEntireReading K) s =
      analyticOrderNatAt (D K) (squarePoint s) := by
  exact congrArg ENat.toNat (awayD K s hs)

theorem center_order :
    analyticOrderNatAt (mixedThetaEntireReading K) (1/2) =
      analyticOrderNatAt (D K) 0 * 2 := by
  simpa only [analyticOrderNatAt,ENat.toNat_mul,ENat.toNat_ofNat] using
    congrArg ENat.toNat (centerD K)

theorem extensions {f : ℂ → ℝ} {b : ℝ}
    (h : HasSum (fun x => analyticOrderNatAt (D K) x • f x) b) :
    HasSum (fun s => analyticOrderNatAt (mixedThetaEntireReading K) s • f (squarePoint s))
      (b + b) := by
  let g := fun x => analyticOrderNatAt (D K) x • f x
  let r := fun x => 1 - rightPoint x
  have hu : Function.LeftInverse squarePoint rightPoint := rightPoint_sq
  have hv : Function.LeftInverse squarePoint r := by
    intro x
    change (1-rightPoint x-1/2)^2 = x
    rw [show 1-rightPoint x-1/2 = -(rightPoint x-1/2) by ring,neg_sq,rightPoint_sq]
  have eval (u : ℂ → ℂ) (hi : Function.LeftInverse squarePoint u) (s : ℂ) :
      Function.extend u g 0 s = if u (squarePoint s) = s then g (squarePoint s) else 0 := by
    split
    · next he =>
        conv => lhs; rw [← he]
        exact hi.injective.extend_apply _ _ _
    · next he =>
        apply Function.extend_apply'
        rintro ⟨x,rfl⟩
        exact he (congrArg u (hi x))
  have one : HasSum (Function.extend rightPoint g 0) b := (hasSum_extend_zero hu.injective).mpr h
  have two : HasSum (Function.extend r g 0) b := (hasSum_extend_zero hv.injective).mpr h
  refine (one.add two).congr_fun fun s => ?_
  rw [eval _ hu,eval _ hv]
  have cases' : rightPoint (squarePoint s) = s ∨ r (squarePoint s) = s := by
    have he := rightPoint_sq (squarePoint s)
    change _ = (s-1/2)^2 at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
    · left; linear_combination he
    · right; dsimp only [r]; linear_combination -he
  by_cases hs : s = 1/2
  · subst s
    have hr : rightPoint (squarePoint (1/2)) = 1/2 := by
      rcases cases' with h1 | h1
      · exact h1
      · dsimp only [r] at h1; linear_combination -h1
    rw [ite_eq_left hr, ite_eq_left (show r (squarePoint (1/2)) = 1/2 by dsimp only [r]; rw [hr]; ring),
      center_order]
    simp [g,squarePoint,mul_smul,two_smul,smul_add]
  · have hn : ¬ (rightPoint (squarePoint s) = s ∧ r (squarePoint s) = s) := by
      rintro ⟨h1,h2⟩
      apply hs
      dsimp only [r] at h2
      linear_combination -(h1+h2)/2
    rw [away_order K hs]
    rcases cases' with h1 | h1
    · rw [ite_eq_left h1,ite_eq_right (fun h2 => hn ⟨h1,h2⟩),add_zero]
    · rw [ite_eq_right (fun h2 => hn ⟨h2,h1⟩),ite_eq_left h1,zero_add]

abbrev Zeros := Σ s : ℂ, Fin (analyticOrderNatAt (mixedThetaEntireReading K) s)

theorem twice {f : ℂ → ℝ} {b : ℝ}
    (h : HasSum (fun i : Copies K => f i.1) b) :
    HasSum (fun ρ : Zeros K => f (squarePoint ρ.1)) (b+b) := by
  have h' : HasSum (fun x => analyticOrderNatAt (D K) x • f x) b := by
    apply h.sigma
    intro x
    simpa only [sum_const,card_univ,Fintype.card_fin] using
      hasSum_fintype (fun _ : Fin (analyticOrderNatAt (D K) x) => f x)
  have ht := extensions K h'
  apply HasSum.sigma_of_hasSum ht
  · intro s
    simpa only [sum_const,card_univ,Fintype.card_fin] using
      hasSum_fintype (fun _ : Fin (analyticOrderNatAt (mixedThetaEntireReading K) s) =>
        f (squarePoint s))
  · apply Summable.of_norm
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun s => (hasSum_fintype _).summable,?_⟩
    simpa only [tsum_fintype,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      norm_mul,Real.norm_natCast] using ht.summable.norm

theorem half_sum {f : ℂ → ℝ} {b : ℝ}
    (h : HasSum (fun i : Copies K => f i.1) b) :
    b = 1/2 * ∑' ρ : Zeros K, f (squarePoint ρ.1) := by
  rw [(twice K h).tsum_eq]
  ring

theorem arithmetic_formula (m : ℕ) :
    (arithmetic K m).re = -(1/2:ℝ)^(m+1) +
      1/2 * ∑' ρ : Zeros K, (1/(9/4-squarePoint ρ.1)^(m+1)).re := by
  have hp : HasSum (fun i : Copies K => (1/(9/4-i.1)^(m+1)).re) (atTwo K m).re := by
    simpa only [q,node,Complex.ofReal_div,Complex.ofReal_ofNat,inv_pow,one_div] using
      Complex.hasSum_re (powers K m)
  rw [arithmetic_eq,Complex.sub_re,half_sum K (f:=fun x => (1/(9/4-x)^(m+1)).re) hp]
  have he : (1/2:ℂ)^(m+1) = (((1/2:ℝ)^(m+1) : ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.ofReal_re]
  ring

theorem coefficient_zeros (m : ℕ) :
    (arithmetic K m).re - (9/4:ℝ)*(arithmetic K (m+1)).re =
      (1/2:ℝ)^m/16 + 1/2 * ∑' ρ : Zeros K, (term m (squarePoint ρ.1)).re := by
  have H := Complex.hasSum_re (difference_series K m)
  have e := half_sum K (f:=fun x => (term m x).re) H
  rw [coefficient_formula]
  change _ + (∑' i : Copies K, (term m i.1).re) = _
  rw [H.tsum_eq,e]

theorem leading_zeros (n : ℕ) (i j : Fin n) :
    leading (9/4) (arithmetic K) n i j =
      let m := i.val+j.val+2
      (9/8:ℝ)^m/16 + (9/4:ℝ)^m * (1/2 * ∑' ρ : Zeros K, (term m (squarePoint ρ.1)).re) := by
  have H := Complex.hasSum_re (difference_series K (i.val+j.val+2))
  have e := half_sum K (f:=fun x => (term (i.val+j.val+2) x).re) H
  rw [leading_formula, Matrix.of_apply,entryValue,H.tsum_eq,e]

theorem companion_zeros (m : ℕ) :
    difference K m = 1/2 * ∑' ρ : Zeros K,
      (-(ρ.1-1/2)^2 * ρ.1^2 * (1-ρ.1)^2 / (9/4-(ρ.1-1/2)^2)^(m+4)).re := by
  simpa only [squarePoint,in_original_coordinate] using
    (half_sum K (f:=fun x => (freshTerm m x).re) (fresh_coefficient K m))

theorem polynomial_zeros (N : ℕ) (p : ℕ → ℝ) :
    PrimeHorn.InnerPaint.Opening.form (Carry.coeffForm (9/4) (arithmetic K) N 0)
      (Carry.freshStep p) =
    1/2 * ∑' ρ : Zeros K, (freshTerm 0 (squarePoint ρ.1) *
      read N p (node (9/4) (squarePoint ρ.1))^2).re :=
  half_sum K (f:=fun x => (freshTerm 0 x * read N p (node (9/4) x)^2).re)
    (fresh_polynomial K N p)

#print axioms arithmetic_formula
#print axioms leading_zeros
#print axioms companion_zeros
#print axioms polynomial_zeros
end FieldTarget.NewtonReview.SquareTest.SpectralReview
end
