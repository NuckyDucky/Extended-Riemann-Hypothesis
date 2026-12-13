import SignedPrimePairLifts

/-! Freeze the sextic window. The positive variations have a shared
part and two disjoint surpluses. Failure forces a single field to
exceed every sufficiently late preassigned sextic window. -/
namespace FieldTarget.PrimePairs
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset
open scoped Classical
noncomputable section

def posBlock (f : ℕ → ℝ) (k : ℕ) := max (signedIncrement f k) 0

def sharedBudget (f g : ℕ → ℝ) (U δ : ℝ) :=
  ∑ k ∈ blockSet U δ, min (posBlock f k) (posBlock g k)

def excessOver (f g : ℕ → ℝ) (U δ : ℝ) :=
  ∑ k ∈ blockSet U δ, max (posBlock f k - posBlock g k) 0

theorem split_variation (f g : ℕ → ℝ) (U δ : ℝ) :
    upwardVariation f U ((1+δ)*U) = sharedBudget f g U δ + excessOver f g U δ := by
  rw [variation_as_positive_sum,sharedBudget,excessOver,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  change posBlock f k = _
  rcases le_total (posBlock f k) (posBlock g k) with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    ring

theorem net_variation (f g : ℕ → ℝ) (U δ : ℝ) :
    upwardVariation f U ((1+δ)*U) - upwardVariation g U ((1+δ)*U) =
      excessOver f g U δ - excessOver g f U δ := by
  rw [split_variation f g,split_variation g f]
  have hs : sharedBudget f g U δ = sharedBudget g f U δ :=
    sum_congr rfl (fun _ _ => min_comm _ _)
  rw [hs]
  ring

theorem unique_net (f g : ℕ → ℝ) (U δ c : ℝ) :
    upwardVariation f U ((1+δ)*U) = upwardVariation g U ((1+δ)*U) + c ↔
      c = excessOver f g U δ - excessOver g f U δ := by
  rw [← net_variation f g]
  constructor <;> intro h <;> linarith only [h]

theorem local_charge (f g : ℕ → ℝ) (k : ℕ) :
    max (posBlock f k - posBlock g k) 0 ≤
      max (signedIncrement f k - signedIncrement g k) 0 := by
  unfold posBlock
  generalize signedIncrement f k = x
  generalize signedIncrement g k = y
  exact max_le (sub_le_iff_le_add.mpr
    (max_le (by linarith [le_max_left (x-y) 0,le_max_left y 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _)))) (le_max_right _ _)

theorem split_correction_le (f g : ℕ → ℝ) (U δ : ℝ) :
    excessOver f g U δ ≤ ∑ k ∈ blockSet U δ, max (signedIncrement f k - signedIncrement g k) 0 :=
  sum_le_sum (fun k _ => local_charge f g k)

theorem correction_on_fixed_window (f g : ℕ → ℝ) {κ U δ : ℝ}
    (hk : 0 < κ) (hu : 2/κ ≤ U)
    (hg : upwardVariation g U ((1+δ)*U) ≤ Real.exp (κ/2*U))
    (hc : excessOver f g U δ ≤ excessOver g f U δ + Real.exp (κ/2*U)) :
    upwardVariation f U ((1+δ)*U) ≤ Real.exp (κ*U) := by
  have he : 2 ≤ Real.exp (κ/2*U) := by
    linarith only [Real.add_one_le_exp (κ/2*U), (div_le_iff₀ hk).mp hu]
  calc
    _ ≤ 2 * Real.exp (κ/2*U) := by linarith only [hg,hc,net_variation f g U δ]
    _ ≤ Real.exp (κ/2*U) * Real.exp (κ/2*U) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = Real.exp (κ*U) := by rw [← Real.exp_add]; congr 1; ring

theorem failure_on_every_good_window (h : ¬ ExtendedRiemannHypothesis.Statement) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F),
      (∃ ζ : F, IsPrimitiveRoot ζ 12) ∧ Nonempty (Discriminant23GaloisField →ₐ[ℚ] F) ∧
      ¬ IsAbelianGalois ℚ F ∧ PersistentBlockExcess (base F) F ∧
      ManyPeakCells (weight (base F) F) ∧ ¬ FarBudget (weight (base F) F) ∧
      ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > (0:ℝ), ∃ t : ℝ, ∀ U ≥ t,
        upwardVariation sexticMarks U ((1+δ)*U) ≤ Real.exp (κ/2*U) →
        excessOver sexticMarks (primeMarks (base F) F) U δ + Real.exp (κ/2*U) <
          excessOver (primeMarks (base F) F) sexticMarks U δ := by
  obtain ⟨F,fl,nf,gal,root,inc,hn,_,hb,hp,hf,hv,_⟩ := failure_forces_common_obstruction h
  unfold VariationBudget at hv
  push Not at hv
  obtain ⟨κ,hk,hk',bad⟩ := hv
  refine ⟨F,fl,nf,gal,root,inc,hn,hb,hp,hf,κ,hk,hk',fun δ hd => ?_⟩
  obtain ⟨b,late⟩ := bad δ hd
  refine ⟨max b (2/κ),fun U hu hg => ?_⟩
  refine lt_of_not_ge fun hc => ?_
  exact (not_le_of_gt (late U ((le_max_left _ _).trans hu)))
    (correction_on_fixed_window _ _ hk ((le_max_right _ _).trans hu) hg hc)

structure SexticSchedule (κ : ℝ) where
  width : ℝ
  pos : 0 < width
  start : ℕ → ℝ
  late : ∀ j : ℕ, (j:ℝ) ≤ start j
  bound : ∀ j, upwardVariation sexticMarks (start j) ((1+width)*start j) ≤
    Real.exp (κ/2*start j)

theorem schedule_exists (hs : VariationBudget sexticMarks) {κ : ℝ}
    (hk : 0 < κ) (hk' : κ < 1/2) : Nonempty (SexticSchedule κ) := by
  obtain ⟨δ,hd,good⟩ := hs (κ/2) (by linarith) (by linarith)
  choose u hu hg using good
  exact ⟨⟨δ,hd,fun j => u j,fun j => hu j,fun j => hg j⟩⟩

theorem supplied_erh_on_fixed_schedule
    (plan : ∀ κ : ℝ, 0 < κ → κ < 1/2 → SexticSchedule κ)
    (hc : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
      (∃ ζ : F, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] F) →
      ¬ IsAbelianGalois ℚ F → PersistentBlockExcess (base F) F →
      ManyPeakCells (weight (base F) F) → ¬ FarBudget (weight (base F) F) →
      ∀ (κ : ℝ) (hk : 0 < κ) (hk' : κ < 1/2), ∀ N : ℕ, ∃ j ≥ N,
        let U := (plan κ hk hk').start j
        let δ := (plan κ hk hk').width
        excessOver (primeMarks (base F) F) sexticMarks U δ ≤
          excessOver sexticMarks (primeMarks (base F) F) U δ + Real.exp (κ/2*U)) :
    ExtendedRiemannHypothesis.Statement := by
  by_contra h
  obtain ⟨F,fl,nf,gal,root,⟨inc⟩,hn,hb,hp,hf,κ,hk,hk',bad⟩ := failure_on_every_good_window h
  let s := plan κ hk hk'
  obtain ⟨t,late⟩ := bad s.width s.pos
  obtain ⟨N,hN⟩ := exists_nat_gt t
  obtain ⟨j,hj,hc'⟩ := hc F root inc hn hb hp hf κ hk hk' N
  have ht : t ≤ s.start j :=
    hN.le.trans ((show (N:ℝ) ≤ j by exact_mod_cast hj).trans (s.late j))
  exact (not_le_of_gt (late _ ht (s.bound j))) hc'

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.split_variation
#print axioms FieldTarget.PrimePairs.net_variation
#print axioms FieldTarget.PrimePairs.unique_net
#print axioms FieldTarget.PrimePairs.local_charge
#print axioms FieldTarget.PrimePairs.split_correction_le
#print axioms FieldTarget.PrimePairs.correction_on_fixed_window
#print axioms FieldTarget.PrimePairs.failure_on_every_good_window
#print axioms FieldTarget.PrimePairs.schedule_exists
#print axioms FieldTarget.PrimePairs.supplied_erh_on_fixed_schedule
