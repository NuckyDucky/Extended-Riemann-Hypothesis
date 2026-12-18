import CommonCutoff

/-!
The square-zero direction in the finite prime test.
Every partition of the coefficient positions works. The two ordinary
readings and one nilpotent coefficient recover both reflected gaps.
-/
noncomputable section
namespace FieldTarget.CylinderThesis

open Filter NumberField ArtinPrimitiveRootsConjecture Finset
open PrimeHorn.InnerPaint.Opening
open NewtonReview.SquareTest.PrimeExpansion

def across (m : ℕ → Bool) (p : ℕ → ℝ) (i : ℕ) := if m i then p i else 0

def along (m : ℕ → Bool) (p : ℕ → ℝ) (i : ℕ) := if m i then 0 else p i

def reflect {n : ℕ} (m : ℕ → Bool) (q : Row n) : Row n := fun i =>
  if m i.val then ⟨-(q i).val, by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (q i).property
    exact mem_Icc.mpr ⟨neg_le_neg hu,by omega⟩⟩
  else q i

def vector {n : ℕ} (q : Row n) := liftInt (coefficients q)

theorem split_sum (m : ℕ → Bool) (p : ℕ → ℝ) : along m p + across m p = p := by
  funext i
  cases h : m i <;> simp [along,across,h]

theorem reflected {n : ℕ} (m : ℕ → Bool) (q : Row n) :
    vector (reflect m q) = along m (vector q) - across m (vector q) := by
  funext i
  by_cases hi : i < n+1
  · cases h : m i <;> simp [vector,liftInt,coefficients,hi,reflect,along,across,h]
  · simp [vector,liftInt,coefficients,hi,along,across]

variable (K : Type) [Field K] [NumberField K]

def primeForm (n : ℕ) : Form ℕ (ℕ × ℕ) where
  edges := range (n+1) ×ˢ range (n+1)
  left := Prod.fst
  right := Prod.snd
  coeff := fun e => entry K n (e.1+e.2)

theorem finite_gap (z : ℕ → ℤ) (n : ℕ) :
    form (primeForm K n) (liftInt z) = Gap K z n := by
  unfold Gap
  rw [← finite_form]
  simp only [form,primeForm,sum_product,reading]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def painted {n : ℕ} (m : ℕ → Bool) (q : Row n) : DualNumber ℝ :=
  jet (primeForm K n) (along m (vector q)) (across m (vector q))

def reversePaint {n : ℕ} (m : ℕ → Bool) (q : Row n) : DualNumber ℝ :=
  jet (primeForm K n) (across m (vector q)) (along m (vector q))

def diagonal {n : ℕ} (m : ℕ → Bool) (q : Row n) : ℝ :=
  (painted K m q).fst + (reversePaint K m q).fst

theorem same_mixed {n : ℕ} (m : ℕ → Bool) (q : Row n) :
    (painted K m q).snd = (reversePaint K m q).snd := by
  rw [painted,reversePaint,(components _ _ _).2,(components _ _ _).2,add_comm]
  ring

theorem gaps {n : ℕ} (m : ℕ → Bool) (q : Row n) :
    Gap K (coefficients q) n = diagonal K m q + (painted K m q).snd ∧
    Gap K (coefficients (reflect m q)) n = diagonal K m q - (painted K m q).snd := by
  rw [← finite_gap,← finite_gap]
  change form (primeForm K n) (vector q) = _ ∧ form (primeForm K n) (vector (reflect m q)) = _
  rw [reflected]
  unfold diagonal reversePaint painted
  rw [(components _ (across _ _) (along _ _)).1]
  have hp := expand (primeForm K n) (along m (vector q)) (across m (vector q)) 1 1
  have hm := expand (primeForm K n) (along m (vector q)) (across m (vector q)) 1 (-1)
  simp only [one_smul,split_sum] at hp
  simp only [one_smul,neg_smul,← sub_eq_add_neg] at hm
  constructor <;> linarith only [hp,hm]

/-- The lower of the two arithmetic gaps is a diagonal sum minus the
absolute value of the square-zero coefficient. -/
theorem lower_gap {n : ℕ} (m : ℕ → Bool) (q : Row n) :
    min (Gap K (coefficients q) n) (Gap K (coefficients (reflect m q)) n) =
      diagonal K m q - |(painted K m q).snd| := by
  rw [(gaps K m q).1,(gaps K m q).2]
  rcases le_total 0 (painted K m q).snd with h | h
  · rw [abs_of_nonneg h,min_eq_right (by linarith)]
  · rw [abs_of_nonpos h,min_eq_left (by linarith)]
    ring

def PaintPass (m : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ q : Row n, |(painted K m q).snd| ≤ 1 + diagonal K m q

theorem pass_iff_paint (m : ℕ → Bool) (n : ℕ) : Pass K n ↔ PaintPass K m n := by
  constructor
  · intro h q
    have hh := le_min (h q) (h (reflect m q))
    rw [lower_gap] at hh
    linarith only [hh]
  · intro h q
    have hh : -1 ≤ min (Gap K (coefficients q) n) (Gap K (coefficients (reflect m q)) n) := by
      rw [lower_gap]
      linarith only [h q]
    exact hh.trans (min_le_left _ _)

theorem field_iff_paint (m : ℕ → Bool) :
    DedekindZetaRH K ↔ ∃ᶠ n : ℕ in atTop, PaintPass K m n := by
  simp_rw [← pass_iff_paint]
  exact field_iff_pass K

/-- Even a mask chosen anew for each row and each cutoff can be controlled
by the same failed polynomial, padded with zeros. -/
theorem fixed_paint_failure (h : ¬ DedekindZetaRH K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ N : ℕ, ∃ z : ℕ → ℤ, (∀ i ≥ N, z i = 0) ∧ ∀ᶠ n : ℕ in atTop,
      ∃ q : Row n, coefficients q = z ∧ ∀ m : ℕ → Bool,
        M + diagonal K m q < |(painted K m q).snd| := by
  obtain ⟨N,z,hz,hg⟩ := fixed_failure K h hM
  refine ⟨N,z,hz,?_⟩
  filter_upwards [eventually_contains hz,hg] with n hq hn
  obtain ⟨q,hq⟩ := hq
  refine ⟨q,hq,fun m => ?_⟩
  have hh := (lower_gap K m q).symm.le.trans (min_le_left _ _)
  rw [hq] at hh
  linarith only [hh,hn.2]

end FieldTarget.CylinderThesis
end
#print axioms FieldTarget.CylinderThesis.gaps
#print axioms FieldTarget.CylinderThesis.lower_gap
#print axioms FieldTarget.CylinderThesis.pass_iff_paint
#print axioms FieldTarget.CylinderThesis.field_iff_paint
#print axioms FieldTarget.CylinderThesis.fixed_paint_failure
