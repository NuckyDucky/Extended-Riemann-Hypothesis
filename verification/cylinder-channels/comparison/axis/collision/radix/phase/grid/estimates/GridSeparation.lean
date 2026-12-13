import PacketDisk

/-!
# A criterion using only the finite polynomials

No zeros of the limit on a compact set is equivalent to a single
positive lower bound there for all sufficiently late polynomials.
The bound can depend on the field and the compact set.
-/
namespace FieldTarget.FiniteGrid
open Filter Topology NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis

theorem stable_iff (K : Type) [Field K] [NumberField K] {S : Set ℂ}
    (hc : IsCompact S) (hn : S.Nonempty) :
    (∀ s ∈ S, field K s ≠ 0) ↔
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, ∀ s ∈ S,
        δ ≤ ‖approximation (Prefix.value K) k s‖ := by
  constructor
  · intro nz
    obtain ⟨f,hf,_⟩ := existsContinuation K
    have h : Differentiable ℂ (field K) := by rw [field_eq hf]; exact Series.entire hf
    have a : Recovery.Accurate (field K) (Prefix.value K) := by
      rw [field_eq hf]
      exact Prefix.precision hf
    obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn h.continuous.norm.continuousOn
    obtain ⟨y,_,hmax⟩ := hc.exists_isMaxOn hn
      (show Continuous (fun s : ℂ => ‖s-1‖) by fun_prop).continuousOn
    have hp := half_pos (norm_pos_iff.mpr (nz x hx))
    obtain ⟨L,_,late⟩ := PacketDisk.uniform h a (norm_nonneg (y-1))
    have ht : Tendsto (fun k => L * Prefix.rate k) atTop (𝓝 0) := by
      simpa only [mul_zero] using Prefix.rate_zero.const_mul L
    refine ⟨_,hp,?_⟩
    filter_upwards [late,ht.eventually (gt_mem_nhds hp)] with k he hsmall
    intro s hs
    have lo : ‖field K x‖ ≤ ‖field K s‖ := hmin hs
    have hi := he s (hmax hs)
    have he' := norm_sub_norm_le (field K s) (approximation (Prefix.value K) k s)
    rw [norm_sub_rev] at he'
    linarith
  · rintro ⟨δ,hp,h⟩ s hs hz
    have low := ge_of_tendsto (tends K s).norm (h.mono fun _ hk => hk s hs)
    rw [hz,norm_zero] at low
    exact hp.not_ge low

def Separated : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set ℂ), IsCompact S → S.Nonempty →
    (∀ s ∈ S, 0 < s.re ∧ s.re ≠ 1/4) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, ∀ s ∈ S,
      δ ≤ ‖approximation (Prefix.value K) k s‖

theorem separated_iff_line : Separated ↔ Line := by
  constructor
  · intro sep K _ _ s hs hz
    by_contra ne
    have hn : ({s} : Set ℂ).Nonempty := Set.singleton_nonempty _
    have c : IsCompact ({s} : Set ℂ) := isCompact_singleton
    have off : ∀ z ∈ ({s} : Set ℂ), 0 < z.re ∧ z.re ≠ 1/4 := by
      simpa only [Set.mem_singleton_iff,forall_eq] using And.intro hs ne
    exact (stable_iff K c hn).mpr (sep K _ c hn off) s (Set.mem_singleton s) hz
  · intro h K _ _ S hc hn off
    apply (stable_iff K hc hn).mp
    intro s hs hz
    exact (off s hs).2 (h K (off s hs).1 hz)

theorem separated_iff_erh : Separated ↔ _root_.ExtendedRiemannHypothesis.Statement :=
  separated_iff_line.trans equivalence

theorem separated : Separated := separated_iff_line.mpr supplied_line

end FieldTarget.FiniteGrid

#print axioms FieldTarget.FiniteGrid.stable_iff
#print axioms FieldTarget.FiniteGrid.Separated
#print axioms FieldTarget.FiniteGrid.separated_iff_line
#print axioms FieldTarget.FiniteGrid.separated_iff_erh
#print axioms FieldTarget.FiniteGrid.separated
