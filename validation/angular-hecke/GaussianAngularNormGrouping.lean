import DottieAngularContinuation
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace GaussianAngular73.DottieOrbit.DepthSix.Mellin

open Complex
noncomputable section

/-- Each nonzero Gaussian ideal representative is counted in its norm shell.
At norm n, j+1 is the positive real coordinate, and representative checks
whether the nonnegative imaginary coordinate exists. -/
def weightedRepresentative (weight : ℕ → ℂ) (x : (n : ℕ) × Fin n) : ℂ :=
  representative x.1 x.2.val * weight x.1

theorem marked_shell (n : ℕ) (weight : ℕ → ℂ) :
    ∑ j : Fin n, weightedRepresentative weight ⟨n,j⟩ =
      (n:ℂ)^2 * angularCoefficient n * weight n := by
  simp only [weightedRepresentative, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
  change raw n * weight n = (n:ℂ)^2 * (raw n / (n:ℂ)^2) * weight n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [raw]
  · have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp

/-- Absolute convergence over the individual representatives warrants
grouping the marked values before applying a common norm weight. -/
theorem marked_grouping {weight : ℕ → ℂ}
    (decay : Summable fun n : ℕ => (n:ℝ)^3 * ‖weight n‖) :
    Summable (weightedRepresentative weight) ∧
    ∑' x, weightedRepresentative weight x =
      ∑' n : ℕ, (n:ℂ)^2 * angularCoefficient n * weight n := by
  have absSum : Summable fun x => ‖weightedRepresentative weight x‖ := by
    rw [summable_sigma_of_nonneg (fun x => norm_nonneg _)]
    refine ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype]
    apply decay.of_nonneg_of_le (fun n => Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
    intro n
    calc
      _ ≤ ∑ _j : Fin n, (n:ℝ)^2 * ‖weight n‖ := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [weightedRepresentative, norm_mul] using
          mul_le_mul_of_nonneg_right (representative_bound n j.val) (norm_nonneg (weight n))
      _ = _ := by simp; ring
  refine ⟨absSum.of_norm, ?_⟩
  rw [absSum.of_norm.tsum_sigma]
  apply tsum_congr
  intro n
  rw [tsum_fintype, marked_shell]

/-- For the heat weight used in the project's angular Poisson calculation
the convergence hypothesis is discharged at every positive scale. -/
theorem gaussian_grouping (t : ℝ) (ht : 0 < t) :
    let weight (n : ℕ) : ℂ := (Real.exp (-(Real.pi*t)*(n:ℝ)) : ℝ)
    Summable (weightedRepresentative weight) ∧
    ∑' x, weightedRepresentative weight x =
      ∑' n : ℕ, (n:ℂ)^2 * angularCoefficient n * weight n := by
  dsimp only
  apply marked_grouping
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
    Real.summable_pow_mul_exp_neg_nat_mul 3 (mul_pos Real.pi_pos ht)

private def latticeNorm (p : ℕ × ℕ) : ℕ := (p.1+1)^2 + p.2^2

private def shellAddress (p : ℕ × ℕ) : (n : ℕ) × Fin n :=
  ⟨latticeNorm p, ⟨p.1, by unfold latticeNorm; nlinarith [Nat.zero_le (p.2^2)]⟩⟩

private def coordinates (s : (n : ℕ) × Fin n) : ℕ × ℕ :=
  (s.2.val, Nat.sqrt (s.1-(s.2.val+1)^2))

private theorem coordinates_address (p : ℕ × ℕ) : coordinates (shellAddress p) = p := by
  simp [coordinates, shellAddress, latticeNorm, Nat.sqrt_eq']

private theorem address_support (weight : ℕ → ℂ) :
    Function.support (weightedRepresentative weight) ⊆ Set.range shellAddress := by
  rintro ⟨n,⟨j,hj⟩⟩ h
  have hm : (j+1)^2 + (Nat.sqrt (n-(j+1)^2))^2 = n := by
    by_contra hn
    exact h (by simp [weightedRepresentative, representative, hn])
  refine ⟨(j, Nat.sqrt (n-(j+1)^2)), ?_⟩
  apply Sigma.ext hm
  exact (Fin.heq_ext_iff hm).mpr rfl

def heatWeight (t : ℝ) (n : ℕ) : ℂ := (Real.exp (-(Real.pi*t)*(n:ℝ)) : ℝ)

def latticeHeatTerm (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  (jacobiSym (((p.1+1:ℕ):ℤ) + 11825711960877*(p.2:ℤ)) conductor : ℂ) *
    (⟨((p.1+1:ℕ):ℝ),(p.2:ℝ)⟩:ℂ)^4 * heatWeight t ((p.1+1)^2+p.2^2)

def latticeHeat (t : ℝ) : ℂ := ∑' p, latticeHeatTerm t p

def groupedHeat (t : ℝ) : ℂ := ∑' n : ℕ, (n:ℂ)^2 * angularCoefficient n * heatWeight t n

/-- The left sum uses independent lattice coordinates, one representative
a+bi per nonzero ideal with a positive and b nonnegative. The right sum
uses one marked coefficient per norm. Both series converge. -/
theorem lattice_gaussian_eq_grouped (t : ℝ) (ht : 0 < t) :
    Summable (latticeHeatTerm t) ∧ latticeHeat t = groupedHeat t := by
  let wt := heatWeight t
  have hinj : Function.Injective shellAddress := (show Function.LeftInverse coordinates shellAddress
    from coordinates_address).injective
  have grouped := gaussian_grouping t ht
  have equate := hinj.tsum_eq (address_support wt)
  have absSum := grouped.1.comp_injective hinj
  have term_eq (p : ℕ × ℕ) :
      weightedRepresentative wt (shellAddress p) = latticeHeatTerm t p := by
    simp [weightedRepresentative, representative, shellAddress, latticeNorm, Nat.sqrt_eq',
      latticeHeatTerm, wt]
  exact ⟨absSum.congr term_eq, (tsum_congr term_eq).symm.trans (equate.trans grouped.2)⟩

/-- Grouping preserves the complete two-scale identity, including the same
phase and conjugation on the dual sum. The archived Poisson formula uses
u = 1/(D*t) and its explicit conductor-dependent factor for B. -/
theorem grouping_preserves_theta_identity {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (B : ℂ) :
    (latticeHeat t = B * star (latticeHeat u)) ↔
      (groupedHeat t = B * star (groupedHeat u)) := by
  rw [(lattice_gaussian_eq_grouped t ht).2, (lattice_gaussian_eq_grouped u hu).2]

#print axioms marked_shell
#print axioms marked_grouping
#print axioms gaussian_grouping
#print axioms lattice_gaussian_eq_grouped
#print axioms grouping_preserves_theta_identity

end
end GaussianAngular73.DottieOrbit.DepthSix.Mellin
