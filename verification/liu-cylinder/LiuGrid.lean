import FiniteGridLimit
import RecoverySeries
import LiuOneWeight

/-!
An alternative entry point to the same finite polynomial limit.
The zero test takes the Liu weight bound in place of RecoveryERH.
The separate namespace allows a definitional comparison in a downstream test.
-/
noncomputable section
namespace FieldTarget.LiuGrid

open NumberField SuperZeta ArtinPrimitiveRootsConjecture
open OAI.NumberTheory.ExtendedRiemannHypothesis

def field (K : Type) [Field K] [NumberField K] := FiniteGrid.limit (Prefix.value K)

variable {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ}

theorem two_limits (hf : IsContinuation K f) : field K = Recovery.reading K :=
  (FiniteGrid.limit_eq (Series.entire hf) (Prefix.precision hf)).trans (Recovery.reading_eq hf).symm

theorem zeros (hf : IsContinuation K f) {s : ℂ} (hs : 0 < s.re) :
    field K s = 0 ↔ f (2*s) = 0 := by
  rw [two_limits hf]
  exact Recovery.reading_zero hf hs

def Line : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∀ ⦃s : ℂ⦄, 0 < s.re → field K s = 0 → s.re = 1/4

theorem line_of_strip (hstrip : ∀ (F : Type) [Field F] [NumberField F], DedekindZetaRH F) : Line := by
  intro K _ _ s hs hz
  obtain ⟨f,hf,_⟩ := existsContinuation K
  have hit := (zeros hf hs).mp hz
  have pos : 0 < (2*s).re := by simp only [Complex.mul_re,Complex.re_ofNat,
    Complex.im_ofNat,zero_mul,sub_zero]; linarith
  rcases lt_or_ge (2*s).re 1 with hu|hu
  · have hn : 2*s ≠ 1 := by rintro h; rw [h,Complex.one_re] at hu; exact (lt_irrefl _ hu)
    have h := hstrip K _ (PrimePairs.RelativeSelector.continuation_dedekind hf)
      (2*s) pos hu ((meromorphicZeta_zero_iff hn).mpr hit)
    simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at h
    linarith
  · exact (AxisLayer.right hf hu hit).elim

theorem line (tests : LiuOneWeight.AllTests) : Line := line_of_strip (LiuOneWeight.strip tests)

theorem of_line (hline : Line) :
    _root_.ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨f,hf,_⟩ := existsContinuation F
  refine ⟨f,hf.entire,hf.eqOn,fun z hp hz => ?_⟩
  have hs : 0 < (z/2).re := by rw [Complex.div_ofNat_re]; linarith
  have hit : field F (z/2) = 0 := by rw [zeros hf hs,show 2*(z/2)=z by ring,hz]
  have h := hline F hs hit
  rw [Complex.div_ofNat_re] at h
  linarith

theorem conclusion (tests : LiuOneWeight.AllTests) : _root_.ExtendedRiemannHypothesis.Statement :=
  of_line (line tests)

end FieldTarget.LiuGrid

#print axioms FieldTarget.LiuGrid.two_limits
#print axioms FieldTarget.LiuGrid.line
#print axioms FieldTarget.LiuGrid.conclusion
