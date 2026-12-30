import XiQuadrature
import XiCell
import XiOscillation
import XiTransfer
import CylinderThesis

/-! Compare degree-one tents to signed sums of Green cells before
taking a positive part. All conclusions use the same integer stride. -/
noncomputable section
namespace XiTent
open FieldTarget NumberField Finset Real Filter ArtinPrimitiveRootsConjecture
open FieldTarget.NewtonReview SquareTest SquareTest.SpectralReview SquareTest.PrimeExpansion

variable (K : Type) [Field K] [NumberField K]

def greenCell (i : ℕ) : ℝ :=
  centeredSplitPrimeCellScore K i - ((i%2:ℕ):ℝ)/2

def green (n k : ℕ) : ℝ :=
  stencil n k (fun j => greenCell K (n*j))

def greenNorm (n k : ℕ) : ℝ := max (green K n k) 0 / √((n:ℝ)*k)

variable [IsGalois ℚ K]

theorem green_error {n k : ℕ} (hn : 2 ≤ n) (hd : 2*(discr K).natAbs ≤ n^2)
    (hk : k ∈ Ico n (n^2)) :
    |deficit K 0 ((n:ℝ)*k) - green K n k| ≤ n*tolerance K n/2 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  apply quadrature (XiReduced.a K 0) (by omega : 0 < n) (by omega : 0 < k)
  intro j hj y hy
  obtain ⟨hj1,hj2⟩ := mem_Ico.mp hj
  have hm : 2*(discr K).natAbs ≤ n*j := hd.trans (by
    rw [sq]; exact Nat.mul_le_mul_left _ (by omega))
  have e := cell_score K (n*j) hm
  rw [Nat.cast_mul] at e
  change |XiDyadic.Δ (XiReduced.a K 0) y - greenCell K (n*j)| ≤ _
  rw [greenCell, ← e]
  exact oscillation K hn (by omega : n ≤ j) (by omega) hy

theorem green_norm_error {n k : ℕ} (hn : 2 ≤ n) (hd : 2*(discr K).natAbs ≤ n^2)
    (hk : k ∈ Ico n (n^2)) :
    |normDef (deficit K 0) n k - greenNorm K n k| ≤ tolerance K n / 2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkn : (n:ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
  have hr : (n:ℝ) ≤ √((n:ℝ)*k) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hl := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)
  have ht : 0 ≤ tolerance K n := by unfold tolerance; positivity
  rw [normDef,greenNorm,← sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _),
    div_le_iff₀ (hp.trans_le hr)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((green_error K hn hd hk).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right hr ht]

theorem green_iff : FrequentSmall (greenNorm K) ↔ LargeValues (deficit K 0) := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Ico n (n^2),
      |normDef (deficit K 0) n k - greenNorm K n k| ≤ tolerance K n := by
    filter_upwards [eventually_ge_atTop (2:ℕ),eventually_ge_atTop (2*(discr K).natAbs)]
      with n hn hd k hk
    have he := green_norm_error K hn (hd.trans (by nlinarith)) hk
    linarith [abs_nonneg (normDef (deficit K 0) n k - greenNorm K n k)]
  change FrequentSmall (greenNorm K) ↔ FrequentSmall (normDef (deficit K 0))
  constructor
  · apply transfer K
    filter_upwards [h] with n hn k hk
    linarith [(abs_le.mp (hn k hk)).2]
  apply transfer K
  filter_upwards [h] with n hn k hk
  linarith [(abs_le.mp (hn k hk)).1]

theorem green_to_cylinder (h : FrequentSmall (greenNorm K)) :
    CylinderThesis.Region K ∧ (∀ n, (freshMatrix K n).PosSemidef) ∧ uniformFloor K 1 := by
  obtain ⟨hf,hp⟩ := combined K ((green_iff K).mp h)
  exact ⟨(CylinderThesis.field_iff_region K).mp hf,hp⟩

#print axioms green_error
#print axioms green_norm_error
#print axioms green_iff
#print axioms green_to_cylinder
end XiTent
end
