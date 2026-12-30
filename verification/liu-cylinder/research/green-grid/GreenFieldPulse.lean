import GreenFieldGram
import Batteries.Tactic.OpenPrivate
import DedekindCenteredPrimeArea

noncomputable section
namespace GreenFieldPulse
open FieldTarget DyadicPrimeWindow ArtinPrimitiveRootsConjecture Finset
open GreenFieldEnergy GreenPrimeGram GreenGramMerge GreenWaveEnergy GreenWaveCell
open scoped Classical
open private FieldTarget.cellIndices_card from DedekindCenteredPrimeArea

variable (L : Type) [Field L] [NumberField L]

def coeff (n : ℕ) : ℝ :=
  1 - (Module.finrank ℚ L : ℝ) *
    (if n.Prime then (if rationalPrimeSplitsCompletely L n then Real.log n else 0) else 0)

theorem cell (i : ℕ) :
    ∑ n ∈ cellIndices i, coeff L n = centeredSplitPrimeCellScore L i := by
  simp only [coeff,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,
    centeredSplitPrimeCellScore,FieldTarget.cellIndices_card,sum_filter]

abbrev active (i n : ℕ) := n ∈ cellIndices i

theorem columns (S : Finset ℕ) {i : ℕ} (hi : i ∈ S) :
    ∑ n ∈ indices S, pulse active (coeff L) i n = centeredSplitPrimeCellScore L i := by
  have sub : cellIndices i ⊆ indices S :=
    fun n hn => mem_biUnion.mpr ⟨i,hi,hn⟩
  rw [← cell,← sum_subset sub (f := pulse active (coeff L) i)
    (fun n _ hn => by simp [pulse,active,hn])]
  exact sum_congr rfl fun n hn => by simp [pulse,active,hn]

variable (U V : ℝ)

def pairs : ℝ :=
  let S := s U V
  let w := h U V
  ∑ p ∈ indices S, ∑ q ∈ indices S, coeff L p * coeff L q *
    (T S w * overlap active S w p q - W active S w p * W active S w q)

theorem tree (n : ℕ) : GreenFieldGram.total (pulse active (coeff L)) U V
    (indices (s U V)) n = pairs L U V := by
  simp only [GreenFieldGram.total,GreenFieldGram.tree_eq,factor,pairs]

theorem exact_energy :
    pairs L U V = energy (s U V) (h U V) (centeredSplitPrimeCellScore L) := by
  rw [← tree L U V 0]
  simp only [GreenFieldGram.total,GreenFieldGram.tree_eq,sum_K]
  unfold energy
  congr 1
  · congr 1
    exact sum_congr rfl fun m hm => by simp only [columns L _ hm]
  · congr 1
    exact sum_congr rfl fun m hm => by simp only [columns L _ hm]

def limit (B : ℝ) :=
  4*B*(B-net (centeredSplitPrimeCellScore L) U V) +
    energy (s U V) (h U V) (fun i => |centeredSplitPrimeCellScore L i|)

theorem test {B : ℝ} (hb : 0 < B) :
    pos (centeredSplitPrimeCellScore L) U V ≤ B ↔ pairs L U V ≤ limit L U V B := by
  rw [GreenFieldEnergy.test _ _ _ hb,gap,sub_le_iff_le_add,exact_energy,limit]

def budget : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ u ≥ t, 0 ≤ u ∧
    pairs L u ((1+δ)*u) ≤ limit L u ((1+δ)*u) (Real.exp (κ*u))

theorem criterion : budget L ↔ CofinalPositiveCellArea (centeredSplitPrimeCellScore L) := by
  simp only [budget,CofinalPositiveCellArea,← test _ _ _ (Real.exp_pos _),pos]

theorem all_fields
    (hd : ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
      (∃ ζ : M, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] M) → budget M)
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K := by
  apply allRH_of_twelfth_root_sextic_overfield_green_rank_area _ K
  intro M _ _ _ r i
  simp only [fieldGreenRankArea_eq]
  exact (criterion M).mp (hd M r i)

#print axioms cell
#print axioms columns
#print axioms tree
#print axioms exact_energy
#print axioms test
#print axioms criterion
#print axioms all_fields
end GreenFieldPulse
