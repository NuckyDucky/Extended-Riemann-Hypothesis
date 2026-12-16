import LiuGrid
import LiuGaussian

/-!
The replacement input and its precise strength. No assumed theorem is
registered as an axiom. To use this entry point, supply the inequality
'PrimeBound' proved independently for the indicated fields.
-/
namespace FieldTarget.LiuImport

open PrimePairs PrimePairs.RelativeSelector NumberField
open ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn
open OAI.NumberTheory.ExtendedRiemannHypothesis
open LiuOneWeight (weight residue analytic detect sign)
open scoped Classical

def Test (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] : Prop :=
  LiuGaussian.Mesh (weight K) 2

def PrimeBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Test K

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem top (test : Test K) : DedekindZetaRH K := by
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  obtain ⟨F,hF,_⟩ := existsContinuation ℚ
  exact detect hf hz F (LiuGaussian.vanish (analytic hf hF) (sign hf hF) test z hl hu)

theorem base (test : Test K) : DedekindZetaRH ℚ := by
  apply RelativeERH.from_right
  intro F hF z hl hu hz
  obtain ⟨f,hf,_⟩ := existsContinuation K
  have he := LiuGaussian.vanish (analytic hf hF) (sign hf hF) test z hl hu
  have hn : (LiuOneWeight.scale K : ℂ) ≠ 0 := by exact_mod_cast (LiuOneWeight.scale_pos K).ne'
  rw [residue,base_order_zero hf (top test) hl hu,mul_zero,zero_sub] at he
  exact div_ne_zero (neg_ne_zero.mpr (order_detects hF hz)) hn he

theorem test_of_fields (hk : DedekindZetaRH K) (hq : DedekindZetaRH ℚ) : Test K := by
  obtain ⟨f,hf,_⟩ := existsContinuation K
  obtain ⟨F,hF,_⟩ := existsContinuation ℚ
  apply LiuGaussian.of_vanish (analytic hf hF)
  intro z hl hu
  rw [residue,base_order_zero hf hk hl hu,base_order_zero hF hq hl hu,mul_zero,sub_zero,zero_div]

theorem field_iff : Test K ↔ DedekindZetaRH K ∧ DedekindZetaRH ℚ :=
  ⟨fun t => ⟨top t,base t⟩,fun h => test_of_fields h.1 h.2⟩

theorem strip (bound : PrimeBound) (F : Type) [Field F] [NumberField F] : DedekindZetaRH F := by
  apply allRH_of_twelfth_root_sextic_overfield_RH _ F
  intro L _ _ _ _ _
  exact top (bound L)

theorem line (bound : PrimeBound) : LiuGrid.Line := LiuGrid.line_of_strip (strip bound)

/-- This route passes through the original finite polynomial limit. -/
theorem conclusion (bound : PrimeBound) : _root_.ExtendedRiemannHypothesis.Statement :=
  LiuGrid.of_line (line bound)

theorem recover (h : _root_.ExtendedRiemannHypothesis.Statement) : PrimeBound := by
  have all (L : Type) [Field L] [NumberField L] : DedekindZetaRH L := by
    apply RelativeERH.from_right
    intro f hf z hl hu hz
    obtain ⟨g,hg,eq,zeros⟩ := h L
    rw [hf.eq_of_agrees hg eq] at hz
    exact hl.ne' (zeros z (by linarith) hz)
  intro L _ _ _
  exact test_of_fields (all L) (all ℚ)

theorem criterion : PrimeBound ↔ _root_.ExtendedRiemannHypothesis.Statement :=
  ⟨conclusion,recover⟩

theorem grid_iff : PrimeBound ↔ LiuGrid.Line :=
  ⟨line,fun h => recover (LiuGrid.of_line h)⟩

end FieldTarget.LiuImport

#print axioms FieldTarget.LiuImport.field_iff
#print axioms FieldTarget.LiuImport.conclusion
#print axioms FieldTarget.LiuImport.criterion
#print axioms FieldTarget.LiuImport.grid_iff
