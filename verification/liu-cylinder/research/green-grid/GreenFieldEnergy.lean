import GreenSignedError
import AllFieldGreenRanks
import NonCMFieldRelativeArea

/-! One-sided counterpart to the smaller-area test. The positive and negative
parts use identical clipped cells. No bound on the signed total is assumed. -/
noncomputable section
namespace GreenFieldEnergy
open FieldTarget DyadicPrimeWindow GreenWaveCell GreenWaveEnergy Finset
open ArtinPrimitiveRootsConjecture
variable (f : ℕ → ℝ) (U V : ℝ)

def net := ∑ i ∈ s U V, h U V i * f i
def join := GreenJoin.cost (s U V) (fun i => h U V i * f i)
def gap := energy (s U V) (h U V) f - energy (s U V) (h U V) (fun i => |f i|)
def pos := positiveAreaCellSum f (1/2) U V

theorem split : pos f U V = join f U V + max (net f U V) 0 := by
  have e : 2 * pos f U V = (∑ i ∈ s U V, |h U V i * f i|) + net f U V := by
    rw [pos,cell_price,net,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total 0 (h U V i * f i) with h|h
    · rw [max_eq_left h,abs_of_nonneg h]; ring
    · rw [max_eq_right h,abs_of_nonpos h]; ring
  unfold join GreenJoin.cost
  change pos f U V = ((_ - |net f U V|)/2) + _
  rcases le_total 0 (net f U V) with ht|ht
  · rw [abs_of_nonneg ht,max_eq_left ht]; linarith only [e]
  · rw [abs_of_nonpos ht,max_eq_right ht]; linarith only [e]

theorem product : gap f U V = 4 * pos f U V * (pos f U V - net f U V) := by
  have e : gap f U V = 4 * join f U V * (join f U V + |net f U V|) :=
    sub_eq_iff_eq_add.mpr (remainder _ _ _ (fun i _ => h_nonneg U V i))
  rw [e,split]
  rcases le_total 0 (net f U V) with ht|ht
  · rw [abs_of_nonneg ht,max_eq_left ht]; ring
  · rw [abs_of_nonpos ht,max_eq_right ht]; ring

theorem test {B : ℝ} (hb : 0 < B) :
    pos f U V ≤ B ↔ gap f U V ≤ 4*B*(B - net f U V) := by
  have hj : 0 ≤ join f U V := by
    rw [join,GreenJoin.cost_eq_join]
    exact le_min (sum_nonneg fun i _ => le_max_right _ _) (sum_nonneg fun i _ => le_max_right _ _)
  have hp : 0 < pos f U V + B - net f U V := by
    rw [split]
    linarith only [hb,hj,le_max_left (net f U V) 0]
  rw [product]
  constructor
  · intro he
    nlinarith only [mul_nonneg (sub_nonneg.mpr he) hp.le]
  · intro he
    by_contra! hbad
    nlinarith only [he,mul_pos (sub_pos.mpr hbad) hp]

def marked (n : ℕ) (B : ℝ) : Prop :=
  let z := GreenSignedError.layer (net f U V) n
  gap f U V ≤ 4*B*(B-GreenSignedError.restore z)

theorem marked_iff (n : ℕ) {B : ℝ} (hb : 0 < B) :
    marked f U V n B ↔ pos f U V ≤ B := by
  simp only [marked,GreenSignedError.restore_eq,test f U V hb]

def budget (depth : ℝ → ℝ → ℕ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ u ≥ t, 0 ≤ u ∧
    marked f u ((1+δ)*u) (depth u ((1+δ)*u)) (Real.exp (κ*u))

theorem criterion (depth : ℝ → ℝ → ℕ) :
    budget f depth ↔ CofinalPositiveCellArea f := by
  simp only [budget,CofinalPositiveCellArea,marked_iff _ _ _ _ (Real.exp_pos _),pos]

theorem all_fields (depth : ℝ → ℝ → ℕ)
    (hd : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      budget (centeredSplitPrimeCellScore L) depth)
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K := by
  apply allRH_of_twelfth_root_sextic_overfield_green_rank_area _ K
  intro L _ _ _ r i
  simp only [fieldGreenRankArea_eq]
  exact (criterion _ depth).mp (hd L r i)

theorem relative (depth : ℝ → ℝ → ℕ)
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (hd : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      budget (relativeNonsplitPrimeCellScore
        (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) L) depth)
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K :=
  allRH_of_dirichlet_and_twelfth_root_sextic_relative_area hD
    (fun L _ _ _ r i => (criterion _ depth).mp (hd L r i)) K

#print axioms split
#print axioms product
#print axioms test
#print axioms marked_iff
#print axioms criterion
#print axioms all_fields
#print axioms relative
end GreenFieldEnergy
