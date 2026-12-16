import LiuMarks
import LiuAxes

/-! The two-axis matrix test for every field and the existing three-quaternion test
for the degree-24 field, with exactly the shifts required by the grid. -/
noncomputable section
namespace FieldTarget.LiuWindows
open Filter Topology NumberField Real MinimalCompositum PrimeHorn
open ArtinPrimitiveRootsConjecture
open LiuAxes
open scoped Classical

def amplitude (δ T : ℝ) (i : ℕ) (p : Nat.Primes) :=
  (((p.val:ℝ)-1) / p.val^2) *
    LiuPrime.gaussian (δ^2/10^12*T) (log p.val - (T - (i:ℝ)/T))

theorem nonneg (δ T : ℝ) (i : ℕ) (p : Nat.Primes) :
    0 ≤ amplitude δ T i p := by
  have hp : 0 ≤ (p.val:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast p.property.one_lt.le)
  unfold amplitude LiuPrime.gaussian
  positivity

theorem term_eq (δ T : ℝ) (i : ℕ) :
    LiuDifference.term δ T i = fun p => amplitude δ T i p * log p.val := by
  funext p
  unfold LiuDifference.term amplitude
  ring

abbrev Reading := ℝ → ℝ → ℕ → Finset Nat.Primes → ℝ → ℝ → Prop

def Windows (R : Reading) : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, ∃ᶠ T : ℝ in atTop,
    ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
    ∃ S : Finset Nat.Primes, (∀ p, p ∈ S ↔ |log p.val - T + (i:ℝ)/T| ≤ δ*T/20000) ∧
      (∀ p ∈ S, 23 < p.val) ∧ R δ T i S C (exp ((-1/2+3*δ)*T))

variable (K : Type) [Field K] [NumberField K]

def MatrixTest : Prop := Windows fun δ T i S C E => Fits K S (amplitude δ T i) C E

def QuaternionTest (P : PlaceChoices) : Prop := Windows fun δ T i S C E =>
  LiuMarks.quaternionTest P (S.image (fun p : Nat.Primes => p.val))
    (LiuMarks.extend (LiuDifference.term δ T i)) ≤ C * E

/-- All shifts, even the last one, eventually miss the small primes. -/
theorem large {δ T : ℝ} {i : ℕ} (hδ : δ < 1/4) (hT : 100 ≤ T)
    (hi : (i:ℝ)/T ≤ δ*T) {p : Nat.Primes}
    (hp : |log p.val - T + (i:ℝ)/T| ≤ δ*T/20000) : 23 < p.val := by
  by_contra! h
  have hl := log_le_sub_one_of_pos (Nat.cast_pos.mpr p.property.pos : 0 < (p.val:ℝ))
  have h23 : (p.val:ℝ) ≤ 23 := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right hδ.le (show 0 ≤ T by linarith),(abs_le.mp hp).1]

theorem to_windows {R : Reading} (h : LiuDifference.Bound K)
    (step : ∀ δ T i S C E, (∀ p ∈ S, 23 < p.val) →
      LiuDifference.discrepancy K S (LiuDifference.term δ T i) ≤ C * E → R δ T i S C E) :
    Windows R := by
  apply (h.and_eventually (eventually_mem_set.mpr (Ioo_mem_nhdsGT
    (show (0:ℝ) < 1/4 by norm_num)))).mono
  rintro δ ⟨⟨C,hC⟩,hd⟩
  refine ⟨C,(hC.and_eventually (eventually_ge_atTop 100)).mono ?_⟩
  rintro T ⟨hw,hT⟩ i hi
  obtain ⟨S,hS,hb⟩ := hw i hi
  have hg : ∀ p ∈ S, 23 < p.val := fun p hp => large hd.2 hT hi ((hS p).mp hp)
  exact ⟨S,hS,hg,step _ _ _ _ _ _ hg hb⟩

theorem of_windows {R : Reading} (h : Windows R) (b : ℝ)
    (step : ∀ δ T i S C E, (∀ p ∈ S, 23 < p.val) → 0 < E →
      R δ T i S C E → LiuDifference.discrepancy K S (LiuDifference.term δ T i) ≤ (C+b) * E) :
    LiuDifference.Bound K := by
  apply h.mono
  rintro δ ⟨C,hC⟩
  refine ⟨C+b,hC.mono ?_⟩
  intro T hw i hi
  obtain ⟨S,hS,hg,hb⟩ := hw i hi
  exact ⟨S,hS,step _ _ _ _ _ _ hg (exp_pos _) hb⟩

theorem matrix_iff : MatrixTest K ↔ LiuDifference.Bound K := by
  constructor
  · intro h
    apply of_windows K h 1
    intro δ T i S C E hg hE hb
    rw [term_eq]
    exact le_of_fits K S (fun p hp => lt_trans (by decide) (hg p hp))
      _ (nonneg δ T i) hE hb
  · intro h
    apply to_windows K h
    intro δ T i S C E hg hb
    rw [term_eq] at hb
    exact fits_of_le K S (fun p hp => lt_trans (by decide) (hg p hp)) _ (nonneg δ T i) hb

theorem quaternion_iff (P : PlaceChoices) :
    QuaternionTest P ↔ LiuDifference.Bound Upper := by
  constructor
  · intro h
    apply of_windows Upper h 0
    intro δ T i S C E hg _ hb
    rw [add_zero, ← LiuMarks.quaternion_eq P _ _ hg]
    exact hb
  · intro h
    apply to_windows Upper h
    intro δ T i S C E hg hb
    exact (LiuMarks.quaternion_eq P _ _ hg).le.trans hb

theorem upper_iff (P : PlaceChoices) :
    QuaternionTest P ↔ DedekindZetaRH Upper ∧ DedekindZetaRH ℚ :=
  (quaternion_iff P).trans ((LiuDifference.iff_test Upper).trans (LiuCylinder.field_iff Upper))

def AllMatrices : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], MatrixTest L

theorem all_iff : AllMatrices ↔ LiuCancellation.Bound := by
  constructor
  · intro h L _ _ _
    exact (matrix_iff L).mp (h L)
  · intro h L _ _ _
    exact (matrix_iff L).mpr (h L)

theorem grid_iff : AllMatrices ↔ LiuGrid.Line := all_iff.trans LiuCancellation.grid_iff
theorem criterion : AllMatrices ↔ _root_.ExtendedRiemannHypothesis.Statement :=
  all_iff.trans LiuCancellation.criterion

end FieldTarget.LiuWindows
#print axioms FieldTarget.LiuWindows.matrix_iff
#print axioms FieldTarget.LiuWindows.upper_iff
#print axioms FieldTarget.LiuWindows.grid_iff
#print axioms FieldTarget.LiuWindows.criterion
