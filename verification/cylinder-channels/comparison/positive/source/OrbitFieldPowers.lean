import OrbitObstruction
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess

/-!
# Passing from a physical prime reading to the exact comparison

This file uses the positive version of ScaleParams. The exponent J in
the center b^(2J+100) may be zero. The comparison exponent is positive.
-/
namespace FieldTarget.OrbitFieldPowers
open Filter NumberField
open OrbitRescale (exponent)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {K : Type} [Field K] [NumberField K]
  {A J q : ℕ} {c : ℝ}

/-- The geometric digit schedule and the physical observation give
the same obstruction on every cofinal subsequence of bases. -/
theorem frequent (g : Gal(K/ℚ)) (ha : 2 ≤ A) (hq : 1 < q) (hc : 0 < c)
    (hw : OrbitCenters.Witness q A J (Module.finrank ℚ K) c (primeWeight g)) :
    ∃ᶠ s in Scale.large q ⟨exponent A J,OrbitRescale.pos ha,c,hc⟩, s.Excess g⁻¹ := by
  by_contra hn
  have hx := not_frequently.mp hn
  rw [Scale.large, eventually_comap] at hx
  have cap : OrbitRange.Bound q (exponent A J) (Module.finrank ℚ K) c
      (fun _ : Unit => primeWeight g) := by
    unfold OrbitRange.Bound
    filter_upwards [eventually_ge_atTop 2, hx] with t ht hh
    intro m u hu L core H hL hH _
    let s : Scale q ⟨exponent A J,OrbitRescale.pos ha,c,hc⟩ :=
      ⟨t,m,u,ht,rfl,hu,L,core,H,hL,hH⟩
    have h := hh s rfl
    rw [Scale.Excess, inv_inv] at h
    exact h
  exact OrbitCenters.obstruction ha hq cap () hw

end FieldTarget.OrbitFieldPowers

#print axioms FieldTarget.OrbitFieldPowers.frequent
