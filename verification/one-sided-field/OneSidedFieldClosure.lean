import CompactDirichletFieldLink
import GaussianPrimeOnlyWindow

/-!
The weak star estimate implies a one-sided rational remainder bound and
then RH and Dirichlet GRH. The supplied estimate is used explicitly in the
proof, following the pinned compact source. The later declarations put our
Gaussian remainder into epsilon notation and feed the quartic criterion.

The final theorem asks for the quartic conclusion without an arithmetic
hypothesis. If the existing results do not discharge the bound, Lean must
report the remaining goal. No missing proof is replaced by an axiom.
-/

namespace AlpogeSuperZeta.OneSidedFieldClosure

open ArtinPrimitiveRootsConjecture Filter

noncomputable section

/- The rational implication below adapts the two transition proofs from
lsernau/grh-lean, grh-compact/src/New/Main.lean, commit
72fead102f663d5c7a407964a13dc0cf9d977207 (Levent Alpoge's proof, with Claude).
The star estimate is an explicit hypothesis used in the first transition. -/
namespace RationalStar

-- Match the elaboration settings of the pinned compact proof.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module

/-- The weak star estimate: budget = f * a * (log b)^3. -/
def WeakStar : Prop :=
  ∀ (P : Parameters) (D : Data P),
    D.m * D.remainder ≤ D.logB ^ 2 * D.budget

/-- Admissible data, the remainder identity and a good second cutoff turn
the supplied star estimate into a one-sided rational remainder bound. -/
theorem primeError_of_weakStar (hstar : WeakStar)
    (P : Parameters) {ε : ℝ}
    (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop,
      primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  filter_upwards [h.elim (exists_data P),
    tendsto_log_atTop.const_mul_atTop (r := 1e6) (by bound)
      ((isPolar_primeError PrimeSevenModEight.mod_eight
        (P.coprime_N₁_d 0).coprime_mul_right).exists_window_sub_mul_le
        (isPolar_primeError PrimeSevenModEight.mod_eight
          P.d.coprime_one_left))]
    with x ⟨D, _, _, l, e, H'⟩ W
  subst x
  simp only [log_exp, Set.mem_preimage, ← exp_mul] at *
  obtain := D.hasLogLower_of_le H', D.scale
  obtain ⟨u, ⟨a, b⟩, w⟩ :=
    W (towerDeg D.s / #D.thick) ⟨by bound, D.le_of_hasLogBound⟩
  let D' := {D with logX₁ := u, scale := by grw [b, l] <;> grind}
  have := D'.hasLogLower_of_le H'
  calc
    primeError P.d P.N₀ D.x =
        D'.m * D'.remainder / D'.m / D'.a / #D.thick +
          (primeError P.d P.N₀ D'.x₁ -
            towerDeg D.s / #D.thick * primeError P.d 1 D'.x₁) := by
      simp [remainder_eq, tops, card_placeClass_eq, field,
        HasLogBound.pos D', ne_of_gt]
    _ ≤ D'.logB ^ 2 * D'.budget / D'.m / D'.a / #D.thick +
        exp (-(1e6 * D.logX)) := by
      grw [hstar P D', w]
    _ ≤ _ := D'.le_of_hasLogBound (by grind)

/-- Modulus enlargement and the quadratic-twist Landau criterion consume
the rational remainder bound obtained from the supplied star estimate. -/
theorem nonvanishing_of_weakStar (hstar : WeakStar) :
    DirichletLNonvanishingRightOfHalf := fun q _ χ ρ hρ pole zero ↦ by
  set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51
  have induced :
      entireL (χ.changeLevel (dvd_mul_left q 18480)) ρ = 0 := by
    rw [entireL]
    grind [LFunction_changeLevel, changeLevel_eq_one_iff]
  refine entireL_ne_zero_of_primeError_le
    (β := 8 * ε + 2⁻¹) (by grind)
    (.of_mul_eq_one (9240 * q - 1)
      (by grind [natCast_self (18480 * q)]) :
      IsUnit (9240 * q - 1 : ZMod (18480 * q)))
    (fun d h ↦ ?_) ρ (by grind) _ induced
  let P := mk _ d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, h]
    norm_cast
    simp [↓natCast_eq_zero_iff, ← mul_assoc, mul_dvd_mul_iff_right])
  exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩,
    primeError_of_weakStar hstar P (by grind)⟩

/-- The requested star-to-RH/GRH implication, using both preceding steps. -/
theorem rh_and_dirichlet_grh_of_weakStar (hstar : WeakStar) :
    RiemannHypothesis ∧ DirichletLZerosOnLine := by
  have hright := nonvanishing_of_weakStar hstar
  exact ⟨New.zeta_zeros_on_line hright, New.zeros_on_line hright⟩

/-- The imported geometric proof supplies the weak star premise. -/
theorem published_weakStar : WeakStar :=
  fun P D => @_root_.star_inequality P D

/-- Instantiate the checked implication with the proved star estimate. -/
theorem rational_chain_checked :
    RiemannHypothesis ∧ DirichletLZerosOnLine :=
  rh_and_dirichlet_grh_of_weakStar published_weakStar

#print axioms primeError_of_weakStar
#print axioms nonvanishing_of_weakStar
#print axioms rh_and_dirichlet_grh_of_weakStar
#print axioms published_weakStar
#print axioms rational_chain_checked

end RationalStar

/-- The normalized Gaussian remainder bound in epsilon notation. -/
def GaussianEpsilonUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∃ C ≥ 0, ∀ᶠ x in atTop,
      archivedGaussianPrimeError x ≤ C * x ^ (-(1 / 2 : ℝ) + ε)

/-- This is exactly the theta-indexed input in the existing field theorem. -/
theorem gaussianEpsilonUpper_iff :
    GaussianEpsilonUpper ↔
      (∀ θ : ℝ, 1 / 2 < θ → θ < 1 →
        ∃ C ≥ 0, ∀ᶠ x in atTop,
          archivedGaussianPrimeError x ≤ C * x ^ (θ - 1)) := by
  constructor
  · intro h θ hθlo hθhi
    obtain ⟨C, hC, hbound⟩ :=
      h (θ - 1 / 2) (by linarith) (by linarith)
    refine ⟨C, hC, ?_⟩
    have hexp : -(1 / 2 : ℝ) + (θ - 1 / 2) = θ - 1 := by ring
    simpa only [hexp] using hbound
  · intro h ε hεlo hεhi
    obtain ⟨C, hC, hbound⟩ :=
      h (1 / 2 + ε) (by linarith) (by linarith)
    refine ⟨C, hC, ?_⟩
    have hexp : (1 / 2 : ℝ) + ε - 1 = -(1 / 2 : ℝ) + ε := by ring
    simpa only [hexp] using hbound

/-- The reassembled star argument supplies the rational Dirichlet input. -/
theorem rational_dirichlet_control : DirichletLZerosOnLine :=
  RationalStar.rational_chain_checked.2

/-- Ordinary RH follows from the same reassembled star argument. -/
theorem ordinary_rh_control : RiemannHypothesis :=
  RationalStar.rational_chain_checked.1

/-- The normalized bound closes the quartic argument. -/
theorem quartic_rh_of_epsilon_upper (h : GaussianEpsilonUpper) :
    DedekindZetaRH QuarticModel.K :=
  quartic_rh_of_archived_gaussian_prime_error
    rational_dirichlet_control
    (gaussianEpsilonUpper_iff.mp h)

#check @quartic_rh_of_archived_gaussian_prime_error
#print axioms gaussianEpsilonUpper_iff
#print axioms rational_dirichlet_control
#print axioms ordinary_rh_control
#print axioms quartic_rh_of_epsilon_upper

/-- Try to close the actual field target from the imported results.
A failed search reports an unclosed goal; it is not a proof of impossibility. -/
set_option maxHeartbeats 1000000 in
theorem quartic_rh_from_existing_results :
    DedekindZetaRH QuarticModel.K := by
  apply quartic_rh_of_archived_gaussian_prime_error
    rational_dirichlet_control
  intro θ hθlo hθhi
  trace_state
  first
  | exact?
  | aesop

#print axioms quartic_rh_from_existing_results

end
end AlpogeSuperZeta.OneSidedFieldClosure
