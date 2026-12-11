import SignedPrimePairDistance
import SignedPrimePairERH
import SignedPrimePairReadings

/-! Same field, same window and one sign. Only pairs at separation
strictly greater than floor(exp(ε U)) enter the arithmetic hypothesis. -/
namespace FieldTarget.PrimePairs
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset Filter
open scoped Classical
open private clippedLogEndpoint from DyadicCellArea
noncomputable section

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

def FarBudget (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t,
    farIntegral a ⌊Real.exp (ε*U)⌋₊ U ((1+δ)*U) ≤ Real.exp (ε*U)

theorem total_square (a : ℕ → ℝ) {U V : ℝ} (hu : 0 ≤ U) :
    pairIntegral a U V ≤ ∑ m ∈ cells U V, mass U V m * (score a m)^2 := by
  refine sum_le_sum fun m hm => ?_
  have he : 0 ≤ mass U V m := sub_nonneg.mpr (Real.exp_le_exp.mpr
    (neg_le_neg (sub_nonneg.mp (clip_bounds hu hm).2.2.2)))
  rw [split_square]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)) he

theorem far_to_pairs (h : FarBudget (weight K L)) : PairBudget (weight K L) := by
  intro κ hk hk'
  obtain ⟨δ,hd,g⟩ := h (κ/2) (by linarith) (by linarith)
  let D := degreeSum K L
  obtain ⟨b,hb⟩ := eventually_atTop.mp (absorb_diagonal (2*D) δ (κ/2) hd (by linarith))
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hU,hf⟩ := g (max (max t b) 0)
  have ht := (le_max_left (max t b) _).trans hU
  have hu := (le_max_right (max t b) _).trans hU
  refine ⟨U,(le_max_left t _).trans ht,?_⟩
  let V := (1+δ)*U
  let E := Real.exp (κ/2*U)
  have hv : U ≤ V := by dsimp [V]; nlinarith [mul_nonneg hd.le hu]
  have he : 1 ≤ E := Real.one_le_exp (by positivity)
  have hflo : (⌊E⌋₊:ℝ) ≤ E := Nat.floor_le (by linarith)
  have hb' : 1+3*(D*V)^2*(V-U) ≤ E := by
    have aux := hb U ((le_max_right t _).trans ht)
    have e1 : 1 ≤ Real.exp (κ/2/2*U) := Real.one_le_exp (by positivity)
    have p : 0 ≤ (D*V)^2*(V-U) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hv)
    change (1/2 + (2*D*V)^2)*(V-U) + Real.exp (κ/2/2*U) ≤ E at aux
    linarith only [aux,e1,p,hv]
  have hw := (le_abs_self _).trans (band_window K L ⌊E⌋₊ hu hv)
  have hterm : (2*(⌊E⌋₊:ℝ)+1)*(D*V)^2*(V-U) ≤ 3*E*(D*V)^2*(V-U) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      (sub_nonneg.mpr hv)
  have hi : farIntegral (weight K L) ⌊E⌋₊ U V ≤ E := hf
  refine (total_square (weight K L) hu).trans ?_
  change (∑ m ∈ cells U V, mass U V m * (score (weight K L) m)^2) ≤ _
  calc
    _ ≤ E * (1+3*(D*V)^2*(V-U)) := by
      dsimp only [D] at hterm ⊢
      linarith only [hw, hi, hterm]
    _ ≤ E*E := mul_le_mul_of_nonneg_left hb' (by linarith)
    _ = Real.exp (κ*U) := by dsimp [E]; rw [← Real.exp_add]; congr 1; ring

theorem supplied_erh_of_distant_pairs
    (h : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
      (∃ ζ : F, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] F) →
      FarBudget (weight (base F) F)) :
    ExtendedRiemannHypothesis.Statement :=
  supplied_erh_of_pairs fun F _ _ _ r i => far_to_pairs (base F) F (h F r i)

/-- A specific failure would force all three conditions on the same field.
The exponent is fixed before the width, starting point and cutoff. -/
theorem failure_forces_distant_pairs (h : ¬ ExtendedRiemannHypothesis.Statement) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F),
      (∃ ζ : F, IsPrimitiveRoot ζ 12) ∧ Nonempty (Discriminant23GaloisField →ₐ[ℚ] F) ∧
      (∃ w : ℂ, 1/2 < w.re ∧ w.re ≤ 7/8 ∧ 0 ≤ w.im ∧ mixedThetaContinuation F w = 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧ ∀ δ > (0:ℝ), ∃ t : ℝ, ∀ U ≥ t,
        Real.exp (ε*U) <
          farIntegral (weight (base F) F) ⌊Real.exp (ε*U)⌋₊ U ((1+δ)*U) := by
  obtain ⟨F,fl,nf,gal,root,inc,hz,hp⟩ := failure_forces_pairs h
  have hn : ¬ PairBudget (weight (base F) F) := by
    unfold PairBudget
    push Not
    exact hp
  have he := mt (far_to_pairs (base F) F) hn
  unfold FarBudget at he
  push Not at he
  exact ⟨F,fl,nf,gal,root,inc,hz,he⟩

/-- A direct finite computation of the same residual from Tau Ceti
readings, subtracting every near interaction with its sign intact. -/
def nearSum (a : ℕ → ℝ) (H m : ℕ) : ℝ :=
  ∑ p ∈ shell m, ∑ q ∈ (shell m).filter (near H p), a p*a q

theorem far_eq_tau_minus_near (H m : ℕ) :
    distant (weight K L) H m =
      (tauCell (primeMarks K L) m)^2 - nearSum (weight K L) H m := by
  rw [tauCell_eq, score, sq, sum_mul, nearSum, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  exact eq_sub_of_add_eq (by rw [add_comm, sum_filter_add_sum_filter_not])

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.total_square
#print axioms FieldTarget.PrimePairs.far_to_pairs
#print axioms FieldTarget.PrimePairs.supplied_erh_of_distant_pairs
#print axioms FieldTarget.PrimePairs.failure_forces_distant_pairs
#print axioms FieldTarget.PrimePairs.far_eq_tau_minus_near
