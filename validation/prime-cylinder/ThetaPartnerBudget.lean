import Mathlib.Data.List.Forall2
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Init
import Lean.Elab.Tactic.Omega

/-! Degree restrictions on terms of a theta exponential when several
sources share one differentiated partner. This is the coefficient support
calculation, independent of the local theta normal form. -/
namespace SuperZetaResearch.LiuComparison

theorem copies_fit_source_degree {q j r : ℕ} (hq : 0 < q) :
    q * r ≤ j ↔ r ≤ j / q := by
  simpa only [Nat.mul_comm] using
    (Nat.le_div_iff_mul_le hq : r ≤ j / q ↔ r * q ≤ j).symm

private theorem sum_le_of_degree_caps {counts caps : List ℕ}
    (h : List.Forall₂ (· ≤ ·) counts caps) : counts.sum ≤ caps.sum := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons h _ ih => exact Nat.add_le_add h ih

private theorem realize_sum_under_degree_caps (caps : List ℕ) (t : ℕ) (ht : t ≤ caps.sum) :
    ∃ counts, List.Forall₂ (· ≤ ·) counts caps ∧ counts.sum = t := by
  induction caps generalizing t with
  | nil =>
    have ht₀ : t = 0 := Nat.eq_zero_of_le_zero ht
    exact ⟨[], .nil, ht₀.symm⟩
  | cons cap caps ih =>
    let used := min cap t
    have hUsed : used ≤ t := by dsimp only [used]; omega
    have hHead : used ≤ cap := by dsimp only [used]; omega
    have hTail : t - used ≤ caps.sum := by
      simp only [List.sum_cons] at ht
      dsimp only [used]
      omega
    obtain ⟨counts, hCaps, hSum⟩ := ih (t - used) hTail
    refine ⟨used :: counts, .cons hHead hCaps, ?_⟩
    simp only [List.sum_cons, hSum]
    omega

/-- Each source contributes at most its own quotient of degrees. If all
copies use one common partner, every copy also spends one unit there.
The joint bound is attained in the set of eligible exponent choices. -/
theorem shared_theta_partner_exact_capacity (caps : List ℕ) (s : ℕ) :
    (∀ counts, List.Forall₂ (· ≤ ·) counts caps → counts.sum ≤ s →
      counts.sum ≤ min caps.sum s) ∧
      ∃ counts, List.Forall₂ (· ≤ ·) counts caps ∧ counts.sum = min caps.sum s := by
  constructor
  · intro counts hCaps hPartner
    have hSum := sum_le_of_degree_caps hCaps
    omega
  · exact realize_sum_under_degree_caps caps _ (by omega)

end SuperZetaResearch.LiuComparison

#print axioms SuperZetaResearch.LiuComparison.copies_fit_source_degree
#print axioms SuperZetaResearch.LiuComparison.shared_theta_partner_exact_capacity
