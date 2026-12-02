import CubicWeilGroupedVacuum
import Discriminant23ThetaCoupling193
import Discriminant23ThetaPaint
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Test the grouped scaling on the three cyclically ordered, reduced theta
labels. The positive frame and the swapped frame give different answers. -/

namespace SuperZetaResearch.LiuComparison

open Matrix

variable {R : Type*} [CommRing R]

def groupedLabelMatrix (t : R) : Matrix (Fin 3) (Fin 3) R :=
  diagonal ![t, t, 1]

/-- Extend the ordered residue row by cyclic translations. Row zero is the
archived row itself. The order test below uses only its last coefficient. -/
def cyclicFrameBlock (row : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  fun i j => row (j - i)

theorem grouped_label_position (t : R) (x : CubicPosition R) :
    let y := scaleCubicLabels t t 1 x
    (groupedLabelMatrix t).mulVec ![x.1, x.2.1, x.2.2] = ![y.1, y.2.1, y.2.2] := by
  funext i
  fin_cases i <;> simp [groupedLabelMatrix, mulVec_diagonal, scaleCubicLabels]

theorem grouped_frame_entry (t : R) (row : Fin 3 → R) :
    (groupedLabelMatrix t * cyclicFrameBlock row - cyclicFrameBlock row * groupedLabelMatrix t) 0 2 =
      (t - 1) * row 2 := by
  simp [groupedLabelMatrix, cyclicFrameBlock, diagonal_mul, mul_diagonal, sub_mul]

private theorem grouped_matrix_cancel {t s : R} (h : s * t = 1) :
    groupedLabelMatrix s * groupedLabelMatrix t = 1 := by
  rw [groupedLabelMatrix, groupedLabelMatrix, diagonal_mul_diagonal]
  have he : (fun i : Fin 3 => (![s,s,1] : Fin 3 → R) i * (![t,t,1] : Fin 3 → R) i) = fun _ => 1 := by
    funext i
    fin_cases i <;> simp [h]
  rw [he, diagonal_one]

theorem grouped_frame_transport {t s : R} (h : s * t = 1) (M : Matrix (Fin 3) (Fin 3) R) :
    (groupedLabelMatrix t * M * groupedLabelMatrix s) * groupedLabelMatrix t =
      groupedLabelMatrix t * M := by
  rw [Matrix.mul_assoc, grouped_matrix_cancel h, mul_one]

theorem grouped_transport_cross_entry (t s : R) (M : Matrix (Fin 3) (Fin 3) R) :
    (groupedLabelMatrix t * M * groupedLabelMatrix s) 0 2 = t * M 0 2 := by
  simp [groupedLabelMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Transform the form on the same indexed columns. All entries of their
Gram matrix then agree, for any initial form H. -/
theorem grouped_gram_transport [StarRing R] {ι : Type*} {t s : R} (h : s * t = 1)
    (H : Matrix (Fin 3) (Fin 3) R) (X : Matrix (Fin 3) ι R) :
    let D := groupedLabelMatrix t
    let S := groupedLabelMatrix s
    (D * X)ᴴ * (Sᴴ * H * S) * (D * X) = Xᴴ * H * X := by
  let D := groupedLabelMatrix t
  let S := groupedLabelMatrix s
  have hX : S * (D * X) = X := by rw [← Matrix.mul_assoc, grouped_matrix_cancel h, Matrix.one_mul]
  change (D * X)ᴴ * (Sᴴ * H * S) * (D * X) = _
  calc
    _ = (S * (D * X))ᴴ * H * (S * (D * X)) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hX]

private theorem single_partner_block {row : Fin 3 → R}
    (h : ∀ j, row j = if j = 0 then 1 else 0) : cyclicFrameBlock row = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cyclicFrameBlock, h]

end SuperZetaResearch.LiuComparison

namespace SuperZetaResearch.Discriminant23SplitMass

open FieldTarget IsDedekindDomain NumberField Polynomial Matrix SuperZetaResearch.LiuComparison
open scoped NumberField
open private cubic cubic_map cubic_integral_splits from Discriminant23FactorialSplitMask
open private cutoff_residue_char from Discriminant23OrderedResidue
open private cubic_roots_coefficients from Discriminant23ThetaCoupling193

noncomputable section

local notation "O23" => (𝓞 Discriminant23GaloisField)

/-- At every place of the sextic above 193, with the archived phase 84,
the positive frame detects the order, the single-partner frame commutes,
and the transported positive block acts on the same scaled column. -/
theorem actual_193_grouped_theta_order (P : HeightOneSpectrum O23)
    (hP : P.asIdeal.LiesOver (cutoffRationalPrime
      same_mod23_distinct_cubic_root_counts.2.1).asIdeal) :
    let K := O23 ⧸ P.asIdeal
    letI : P.asIdeal.IsMaximal := P.isMaximal
    letI : Field K := Ideal.Quotient.field _
    let w := (84 : K)
    ∃ a b c : K, (cubic K).roots = {a,b,c} ∧
      let u := ((w - 1) * a + (w - w^2) * b) / 3
      let v := ((w^2 - 1) * a + (w^2 - w) * b) / 3
      let pos := cyclicFrameBlock (fun j => cubicFramePair u v
        (1 / (3 * (w ^ (j : ℕ) * u))) (1 / (3 * (w ^ (2 * (j : ℕ)) * v))))
      let mix := cyclicFrameBlock (fun j => cubicFramePair u v
        (w ^ (j : ℕ) * u) (w ^ (2 * (j : ℕ)) * v))
      let D := groupedLabelMatrix (w - 1)
      (D * pos - pos * D) 0 2 = 82 * pos 0 2 ∧ (D * pos - pos * D) 0 2 ≠ 0 ∧
      mix = 1 ∧ Commute D mix ∧
      (D * pos * groupedLabelMatrix (100 : K)) * D = D * pos ∧
      (D * pos * groupedLabelMatrix (100 : K)) 0 2 ≠ 0 := by
  let K := O23 ⧸ P.asIdeal
  let : P.asIdeal.IsMaximal := P.isMaximal
  let : Field K := Ideal.Quotient.field _
  let : Fact (Nat.Prime 193) := ⟨same_mod23_distinct_cubic_root_counts.2.1⟩
  let : CharP K 193 := cutoff_residue_char same_mod23_distinct_cubic_root_counts.2.1 P hP
  let z := ZMod.castHom (dvd_refl 193) K
  have hw : (84 : K)^2 + 84 + 1 = 0 := by
    simpa only [map_add, map_pow, map_ofNat, map_one, map_zero] using
      congrArg z (by decide +kernel : (84 : ZMod 193)^2 + 84 + 1 = 0)
  have h3 : (3 : K) ≠ 0 := by
    rw [← map_ofNat z]
    exact (_root_.map_ne_zero z).2 (by decide +kernel)
  have h23 : (23 : K) ≠ 0 := by
    rw [← map_ofNat z]
    exact (_root_.map_ne_zero z).2 (by decide +kernel)
  have h82 : (82 : K) ≠ 0 := by
    rw [← map_ofNat z]
    exact (_root_.map_ne_zero z).2 (by decide +kernel)
  have hinv : (100 : K) * (84 - 1) = 1 := by
    simpa only [map_mul, map_sub, map_ofNat, map_one] using
      congrArg z (by decide +kernel : (100 : ZMod 193)*(84-1) = 1)
  have hSplit : (cubic K).Splits := by
    rw [← cubic_map (Ideal.Quotient.mk P.asIdeal)]
    exact cubic_integral_splits.map _
  obtain ⟨a,b,c,hr,hc,hp,hq⟩ := cubic_roots_coefficients hSplit
  refine ⟨a,b,c,hr,?_⟩
  obtain ⟨hp', hq'⟩ := cubic_frame_products h3 hw hc hp hq
  dsimp only
  have hmix := single_partner_block (mixed_cubic_frame_single_slot h3 hw hp')
  rw [grouped_frame_entry, hmix, grouped_transport_cross_entry]
  simp only [cyclicFrameBlock, sub_zero]
  have hcoeff := positive_cubic_frame_no_zero_slot h3 h23 hw hp' hp' hq' rfl rfl (2 : Fin 3)
  rw [show (84 : K) - 1 - 1 = 82 by norm_num]
  exact ⟨rfl, mul_ne_zero h82 hcoeff, True.intro, Commute.one_right _,
    grouped_frame_transport hinv _, mul_ne_zero (right_ne_zero_of_mul_eq_one hinv) hcoeff⟩

end
end SuperZetaResearch.Discriminant23SplitMass

#print axioms SuperZetaResearch.LiuComparison.grouped_label_position
#print axioms SuperZetaResearch.LiuComparison.grouped_frame_entry
#print axioms SuperZetaResearch.LiuComparison.grouped_frame_transport
#print axioms SuperZetaResearch.LiuComparison.grouped_transport_cross_entry
#print axioms SuperZetaResearch.LiuComparison.grouped_gram_transport
#print axioms SuperZetaResearch.Discriminant23SplitMass.actual_193_grouped_theta_order
