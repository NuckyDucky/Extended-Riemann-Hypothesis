import CylinderTransportDual

namespace PrimeHorn.PrimePair
open Finset
noncomputable section

/-- The transported amount is zero at zero-capacity vertices. Nonpositive
edge values also need no separate dual certificate. -/
def RestrictedDualFeasible (N : ℕ) (a b : ℝ) (f g : ℕ → ℝ) : Prop :=
  (∀ p ∈ range N, 0 ≤ f p) ∧ (∀ q ∈ range N, 0 ≤ g q) ∧
    (∀ p ∈ range N, ∀ q ∈ range N,
      0 < positiveWeight p → 0 < negativeWeight q →
      0 < pairValue a b p q → pairValue a b p q ≤ f p + g q)

def dualExtensionBound (N : ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ range N, ∑ q ∈ range N, max 0 (pairValue a b p q)

theorem dual_extension_bound_nonneg (N : ℕ) (a b : ℝ) :
    0 ≤ dualExtensionBound N a b := by
  unfold dualExtensionBound
  exact Finset.sum_nonneg (fun p _ =>
    Finset.sum_nonneg (fun q _ => le_max_left _ _))

theorem pair_value_le_extension_bound {N : ℕ} (a b : ℝ)
    {p q : ℕ} (hp : p ∈ range N) (hq : q ∈ range N) :
    pairValue a b p q ≤ dualExtensionBound N a b := by
  unfold dualExtensionBound
  calc
    _ ≤ max 0 (pairValue a b p q) := le_max_right _ _
    _ ≤ ∑ j ∈ range N, max 0 (pairValue a b p j) :=
      Finset.single_le_sum (fun j _ => le_max_left 0 (pairValue a b p j)) hq
    _ ≤ _ := Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg (fun j _ =>
        le_max_left 0 (pairValue a b i j))) hp

def extendPotential (w f : ℕ → ℝ) (B : ℝ) (p : ℕ) : ℝ :=
  if w p = 0 then B else f p

theorem extend_potential_nonneg (w f : ℕ → ℝ) {B : ℝ} {p : ℕ}
    (hB : 0 ≤ B) (hf : 0 ≤ f p) :
    0 ≤ extendPotential w f B p := by
  unfold extendPotential
  split_ifs <;> assumption

theorem extend_potential_weighted (w f : ℕ → ℝ) (B : ℝ) (p : ℕ) :
    w p * extendPotential w f B p = w p * f p := by
  by_cases h : w p = 0 <;> simp [extendPotential,h]

/-- Lift a sparse positive-capacity dual to the original full-index
dual. The extension costs exactly zero in the dual objective. -/
theorem restricted_dual_extension {N : ℕ} {a b : ℝ} {f g : ℕ → ℝ}
    (h : RestrictedDualFeasible N a b f g) :
    ∃ F G : ℕ → ℝ, DualFeasible N a b F G ∧
      dualValue N F G = dualValue N f g := by
  obtain ⟨hf,hg,he⟩ := h
  let B := dualExtensionBound N a b
  let F := extendPotential positiveWeight f B
  let G := extendPotential negativeWeight g B
  have hB : 0 ≤ B := dual_extension_bound_nonneg N a b
  have hF : ∀ p ∈ range N, 0 ≤ F p :=
    fun p hp => extend_potential_nonneg _ _ hB (hf p hp)
  have hG : ∀ q ∈ range N, 0 ≤ G q :=
    fun q hq => extend_potential_nonneg _ _ hB (hg q hq)
  refine ⟨F,G,⟨hF,hG,?_⟩,?_⟩
  · intro p hp q hq
    have hb : pairValue a b p q ≤ B :=
      pair_value_le_extension_bound a b hp hq
    by_cases hp0 : positiveWeight p = 0
    · have hfB : F p = B := by simp [F,extendPotential,hp0]
      rw [hfB]
      linarith only [hb,hG q hq]
    by_cases hq0 : negativeWeight q = 0
    · have hgB : G q = B := by simp [G,extendPotential,hq0]
      rw [hgB]
      linarith only [hb,hF p hp]
    have hfEq : F p = f p := by simp [F,extendPotential,hp0]
    have hgEq : G q = g q := by simp [G,extendPotential,hq0]
    rw [hfEq,hgEq]
    by_cases hk : 0 < pairValue a b p q
    · exact he p hp q hq
        (lt_of_le_of_ne (show 0 ≤ positiveWeight p from le_max_right _ _) (fun h => hp0 (Eq.symm h)))
        (lt_of_le_of_ne (show 0 ≤ negativeWeight q from le_max_right _ _) (fun h => hq0 (Eq.symm h))) hk
    · exact (le_of_not_gt hk).trans (add_nonneg (hf p hp) (hg q hq))
  · unfold dualValue
    change (∑ p ∈ range N, positiveWeight p *
        extendPotential positiveWeight f B p) +
      (∑ q ∈ range N, negativeWeight q *
        extendPotential negativeWeight g B q) = _
    simp only [extend_potential_weighted]

theorem overlap_le_restricted_dual {N : ℕ} (A : Allocation N)
    (a b : ℝ) (f g : ℕ → ℝ) (h : RestrictedDualFeasible N a b f g) :
    overlap A a b ≤ dualValue N f g := by
  obtain ⟨F,G,hD,hV⟩ := restricted_dual_extension h
  rw [← hV]
  exact overlap_le_dual A a b F G hD

/-- The interval-certificate interface. A feasible primal gives an upper
bound on the optimal residual, while the restricted dual gives a lower
bound on the residual of every allocation. No exact optimality equality
or solver-dependent premise is needed. -/
theorem residual_enclosure_of_transport_bounds {N : ℕ}
    (A : Allocation N) (a b : ℝ) (f g : ℕ → ℝ)
    (primalLower dualUpper grossLower grossUpper : ℝ)
    (hD : RestrictedDualFeasible N a b f g)
    (hP : primalLower ≤ overlap A a b)
    (hV : dualValue N f g ≤ dualUpper)
    (hGlo : grossLower ≤ min (gross N positiveWeight a b) (gross N negativeWeight a b))
    (hGhi : min (gross N positiveWeight a b) (gross N negativeWeight a b) ≤ grossUpper) :
    (∀ B : Allocation N, grossLower-dualUpper ≤
      min (gross N positiveWeight a b) (gross N negativeWeight a b) - overlap B a b) ∧
    min (gross N positiveWeight a b) (gross N negativeWeight a b) - overlap A a b ≤
      grossUpper-primalLower := by
  constructor
  · intro B
    have hB := overlap_le_restricted_dual B a b f g hD
    linarith only [hB,hV,hGlo]
  · linarith only [hP,hGhi]

end
end PrimeHorn.PrimePair

#print axioms PrimeHorn.PrimePair.dual_extension_bound_nonneg
#print axioms PrimeHorn.PrimePair.pair_value_le_extension_bound
#print axioms PrimeHorn.PrimePair.extend_potential_nonneg
#print axioms PrimeHorn.PrimePair.extend_potential_weighted
#print axioms PrimeHorn.PrimePair.restricted_dual_extension
#print axioms PrimeHorn.PrimePair.overlap_le_restricted_dual
#print axioms PrimeHorn.PrimePair.residual_enclosure_of_transport_bounds
