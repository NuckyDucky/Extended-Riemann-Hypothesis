import LiuNewtonPrimes
import LiuPaintERH

/-! Real arithmetic tests on a cofinal family of disks. Only the implication
from the closed right edge to a fixed local radius is unconditional. -/
noncomputable section
namespace FieldTarget.Newton
open Complex Metric Filter NumberField ArtinPrimitiveRootsConjecture
open scoped ComplexConjugate

variable (K : Type) [Field K] [NumberField K]

/-- For each fixed centre the estimate already reaches past Re s = 1. -/
theorem local_estimate {a : ℝ} (ha : 1 < a) :
    ∃ R : ℝ, a-1 < R ∧ R < a-1/2 ∧ Lower (error K a) R := by
  obtain ⟨F,hf,hm⟩ := PaintBlock.entire_solution K
  exact fixed_radius hf (expansion K hf hm ha) ha fun _ hs => PrimeEdge.closed_right K hf hm hs

theorem of_right {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hm : ∀ s : ℂ, 1 < s.re → F s = (s-1)*dedekindZeta K s)
    (hn : ∀ s : ℂ, 1/2 < s.re → F s ≠ 0) : DedekindZetaRH K := by
  rw [dedekindZetaRH_iff_strip (mixedThetaContinuation_isDedekind K)]
  intro s hl hu hz
  have ex (w : ℂ) (h : 1/2 < w.re) (h' : w.re < 1) : mixedThetaContinuation K w ≠ 0 := by
    have hw : w ≠ 1 := by rintro rfl; norm_num at h'
    have he := continuation_eq_off_one (PaintBlock.remove_at_one K hf hm)
      (mixedThetaContinuation_isDedekind K) hw
    exact he ▸ div_ne_zero (hn w h) (sub_ne_zero.mpr hw)
  rcases lt_trichotomy s.re (1/2) with h|h|h
  · have h1 : 1/2 < (1-conj s).re := by simp; linarith
    have h2 : (1-conj s).re < 1 := by simp; linarith
    exact (ex _ h1 h2 (mixedThetaContinuation_reflects K s hl hu hz)).elim
  · exact h
  · exact (ex s h hu hz).elim

/-- Any test implied by a closed zero-free disk and implying the open disk
can be sampled at arbitrarily late centres. The step may depend on the field. -/
theorem criterion {T : ℕ → Prop}
    (sufficient : ∀ (F : ℂ → ℂ), Differentiable ℂ F →
      (∀ s : ℂ, 1 < s.re → F s = (s-1)*dedekindZeta K s) →
      ∀ k, T k → ∀ s : ℂ, dist s (center k:ℂ) < radius k → F s ≠ 0)
    (necessary : ∀ (F : ℂ → ℂ), Differentiable ℂ F →
      (∀ s : ℂ, 1 < s.re → F s = (s-1)*dedekindZeta K s) →
      ∀ k, (∀ s ∈ closedBall (center k:ℂ) (radius k), F s ≠ 0) → T k) :
    DedekindZetaRH K ↔ ∃ᶠ k : ℕ in atTop, T k := by
  constructor
  · intro h
    obtain ⟨F,hf,hm,hz⟩ := (PaintBlock.entire_iff_field K).mpr h
    apply Eventually.frequently
    filter_upwards with k
    apply necessary F hf hm k
    intro s hs h0
    have htt := inside k hs
    exact htt.ne' (hz s (by linarith) h0)
  · intro h
    obtain ⟨F,hf,hm⟩ := PaintBlock.entire_solution K
    apply of_right K hf hm
    intro s hs
    obtain ⟨k,hk,hz⟩ := (h.and_eventually (covers hs)).exists
    exact sufficient F hf hm k hk s hz

def RealTest : Prop :=
  ∃ᶠ k : ℕ in atTop, Lower (error K (center k)) (radius k)

theorem field_iff_real : DedekindZetaRH K ↔ RealTest K := by
  apply criterion
  · intro F hf hm k hk s hz
    have h := (geometry k).1
    exact disk_of_lower hf (PrimeEdge.closed_right K hf hm (s:=center k) h.le)
      (geometry k).2.1 (expansion K hf hm h) hk hz
  · intro F hf hm k hn
    exact lower_of_closed hf (expansion K hf hm (geometry k).1) (geometry k).2.1 hn

theorem statement_iff_real : _root_.ExtendedRiemannHypothesis.Statement ↔
    ∀ (K : Type) [Field K] [NumberField K], RealTest K := by
  exact ⟨fun h K _ _ => (field_iff_real K).mp ((PaintBlock.entire_iff_field K).mp (h K)),
    fun h K _ _ => (PaintBlock.entire_iff_field K).mpr ((field_iff_real K).mpr (h K))⟩

theorem real_iff_fixed_order : RealTest K ↔ PaintBlock.fixedOrder K :=
  (field_iff_real K).symm.trans (PaintBlock.field_iff_aligned K)

end FieldTarget.Newton
end
#print axioms FieldTarget.Newton.local_estimate
#print axioms FieldTarget.Newton.statement_iff_real
#print axioms FieldTarget.Newton.real_iff_fixed_order
