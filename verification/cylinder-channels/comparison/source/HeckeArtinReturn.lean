import DerivedComparisonERH
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.CriticalStrip

/-!
# The two continuation conventions, and the return to L-functions

This uses the conditional implications from the pinned comparison library.
The field input below comes from the project's nonidentity test.
-/
namespace FieldTarget.PrimePairs.HeckeArtinReturn
open ArtinPrimitiveRootsConjecture
open OAI.NumberTheory.ExtendedRiemannHypothesis

theorem project_iff_line :
    _root_.ExtendedRiemannHypothesis.Statement ↔ CriticalLine := by
  rw [NinthPass.supplied_erh_iff_all_field_rh]
  constructor
  · intro h K _ _
    obtain ⟨f,hf,_⟩ := existsContinuation K
    have hz : IsDedekindZeta K (meromorphicZeta f) :=
      ⟨fun _ hs => (hf.analyticAt hs).differentiableAt.differentiableWithinAt,
       fun _ hs => hf.meromorphicZeta_eq hs⟩
    refine ⟨f,hf.entire,hf.one_ne_zero,hf.eqOn,?_⟩
    intro s h0 h1 hzero
    have hs : s ≠ 1 := by rintro rfl; exact lt_irrefl _ h1
    exact (dedekindZetaRH_iff_strip hz).mp (h K) s h0 h1
      ((meromorphicZeta_zero_iff hs).mpr hzero)
  · intro h K _ _
    obtain ⟨f,hf₁,hf₂,hf₃,hline⟩ := h K
    have hf : IsContinuation K f := ⟨hf₁,hf₂,hf₃⟩
    have hz : IsDedekindZeta K (meromorphicZeta f) :=
      ⟨fun _ hs => (hf.analyticAt hs).differentiableAt.differentiableWithinAt,
       fun _ hs => hf.meromorphicZeta_eq hs⟩
    refine (dedekindZetaRH_iff_strip hz).mpr ?_
    intro s h0 h1 hzero
    have hs : s ≠ 1 := by rintro rfl; exact lt_irrefl _ h1
    exact hline s h0 h1 ((meromorphicZeta_zero_iff hs).mp hzero)

theorem of_project (h : _root_.ExtendedRiemannHypothesis.Statement) :
    RiemannHypothesis ∧ HeckeCriticalStrip ∧ ArtinCriticalStrip := by
  have hline := project_iff_line.mp h
  exact ⟨hline.riemannHypothesis, heckeCriticalStrip_of_criticalLine hline,
    artinCriticalStrip_of_criticalLine hline⟩

theorem ordinary : RiemannHypothesis :=
  (project_iff_line.mp DerivedComparisonERH.supplied_erh).riemannHypothesis

theorem hecke : HeckeCriticalStrip :=
  heckeCriticalStrip_of_criticalLine (project_iff_line.mp DerivedComparisonERH.supplied_erh)

theorem artin : ArtinCriticalStrip :=
  artinCriticalStrip_of_criticalLine (project_iff_line.mp DerivedComparisonERH.supplied_erh)

end FieldTarget.PrimePairs.HeckeArtinReturn
#print axioms FieldTarget.PrimePairs.HeckeArtinReturn.project_iff_line
#print axioms FieldTarget.PrimePairs.HeckeArtinReturn.of_project
#print axioms FieldTarget.PrimePairs.HeckeArtinReturn.ordinary
#print axioms FieldTarget.PrimePairs.HeckeArtinReturn.hecke
#print axioms FieldTarget.PrimePairs.HeckeArtinReturn.artin
