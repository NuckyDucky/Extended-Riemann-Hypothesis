import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Two uses of Descartes' rule in the interpolation proof.
The quotients after removing the prescribed factors have no sign
variations. A polynomial with fewer changes than nodes must be
detected by at least one node. -/

noncomputable section
namespace FieldTarget.CylinderThesis.Quartic

open Polynomial

theorem visible_sample {p : ℝ[X]} (hp : p ≠ 0) (s : Finset ℝ)
    (hs : ∀ x ∈ s, 0 < x) (hv : p.signVariations < s.card) :
    ∃ x ∈ s, p.eval x ≠ 0 := by
  classical
  by_contra! h
  have hsub : s ⊆ (p.roots.filter (0 < ·)).toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
      ⟨(mem_roots hp).mpr (h x hx), hs x hx⟩)
  have hcard := (Finset.card_le_card hsub).trans
    (Multiset.toFinset_card_le (m := p.roots.filter (0 < ·)))
  rw [← Multiset.countP_eq_card_filter] at hcard
  exact (not_le.mpr hv) (hcard.trans p.roots_countP_pos_le_signVariations)

def attach : List ℝ → ℝ[X] → ℝ[X]
  | [], q => q
  | x::xs, q => (X-C x) * attach xs q

theorem variation_drop (xs : List ℝ) (h : ∀ x ∈ xs, 0 < x)
    {q : ℝ[X]} (hq : q ≠ 0) :
    attach xs q ≠ 0 ∧ q.signVariations + xs.length ≤ (attach xs q).signVariations := by
  induction xs with
  | nil => simp [attach, hq]
  | cons x xs ih =>
    obtain ⟨hn, hv⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have step := succ_signVariations_le_X_sub_C_mul (h x (List.mem_cons_self ..)) hn
    rw [attach, List.length_cons]
    exact ⟨mul_ne_zero (X_sub_C_ne_zero x) hn, by omega⟩

theorem cardinal_quotient (xs : List ℝ) (h : ∀ x ∈ xs, 0 < x)
    {q : ℝ[X]} (hq : q ≠ 0) (hv : (attach xs q).signVariations ≤ xs.length) :
    q.signVariations = 0 := by
  have := (variation_drop xs h hq).2
  omega

end FieldTarget.CylinderThesis.Quartic
