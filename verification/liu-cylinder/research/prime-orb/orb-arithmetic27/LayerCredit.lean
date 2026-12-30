import LayerSplit

/-! ## Adding the disjoint contributions of earlier intervals -/
noncomputable section
namespace OrbArithmetic.Layers
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points

variable {c : ℝ} {N D d : ℕ} {w : Nat.Primes → ℝ}
def Supports (c : ℝ) (d : ℕ) (w : Nat.Primes → ℝ) (D : ℕ) : Prop :=
  ∀ {N : ℕ} (R : Row c N) (i : Fin N) (x : ℝ), 0 < x →
    log x ∈ Set.Icc (R.start i) (R.start i + R.width i) →
    credit c d * ↑(i.val/D) ≤ (R.band (prior D i)).weight x w

theorem supports (hc : 0 < c) (hd : 0 < d) (den : Density d w) (hw : ∀ p, 0 ≤ w p) :
    ∃ D : ℕ, 2 ≤ D ∧ Supports c d w D := by
  obtain ⟨D,hD,sup⟩ := den_range hc hd den
  refine ⟨D,hD,?_⟩
  intro N R i x hx h
  let part (j : Fin N) := (base hc).primes (x/exp (R.lo j))
  have dis : (↑(prior D i) : Set (Fin N)).PairwiseDisjoint part := by
    intro j _ k _ hne
    apply Finset.disjoint_left.mpr
    intro p hj hk
    exact hne (R.unique (R.in_prior j hx (p := p) hj) (R.in_prior k hx (p := p) hk))
  have sub : (prior D i).biUnion part ⊆ (R.band (prior D i)).primes x := by
    intro p hp
    obtain ⟨j,hj,hp'⟩ := Finset.mem_biUnion.mp hp
    exact (R.band _).mem_primes.mpr (R.contains hj (mul_pos hx
      (by exact_mod_cast p.property.pos)) (R.in_prior j hx (p := p) hp'))
  rw [Band.weight]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => hw p))
  rw [Finset.sum_biUnion dis]
  calc
    _ = ∑ _j ∈ prior D i, credit c d := by
      rw [Finset.sum_const,nsmul_eq_mul,prior_card,mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun j hj => sup _ (div_pos hx (exp_pos _))
      (R.has_credit hD hj hx h))

#print axioms supports
end OrbArithmetic.Layers
