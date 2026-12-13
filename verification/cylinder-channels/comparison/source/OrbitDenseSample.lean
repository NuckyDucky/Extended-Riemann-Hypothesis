import OrbitChoice
import OrbitDenseExposure
import OrbitDenseEnergy
import OrbitPeriods
import ShiftEvents

/-!
# One painting for all translations

A finite family of weighted tests represents the full real shift orbit
exactly. The price of simultaneous selection uses the local multiplicity and squared
weights of the sample. All tests and the final band use the same trim.
-/
namespace FieldTarget.OrbitDenseSample
open Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
variable {ι : Type*} {B R U V M δ θ ε : ℝ} {N : ℕ}

/-- A single assignment survives the entire real shift orbit.
The bound involves neither an inverse trim nor a maximum cell weight. -/
theorem all_shifts (g : Mesh B N) (P : Finset ι) (x w : ι → ℝ)
    (K : Finset ℤ) (hK : K.Nonempty) (u : Fin N → ℤ → ℝ)
    (hu : ∀ i, ∀ k ∈ K, 0 ≤ u i k) (hs : ∀ i, ∑ k ∈ K, u i k ≤ 1)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hδ : 0 < δ) (hθ : 0 < θ) (hU : 0 < U)
    (hspace : ∀ p ∈ P, ∀ r ∈ P, p ≠ r → 1/U ≤ |x p - x r|)
    (hv : (2*(B/N)*U+1) * (∑ p ∈ P, (w p)^2) ≤ V)
    (hc : ((2*(N*K.card*P.card)+1:ℕ):ℝ) ≤ exp (θ*ε - θ^2/2*V)) :
    ∃ a : Fin N → ℤ, (∀ i, a i ∈ K) ∧ ∀ t : ℝ,
      (∑ i, ∑ k ∈ K, u i k * g.score P x w δ i k t) ≤
      (∑ i, g.score P x w δ i (a i) t) + ε := by
  obtain ⟨T,hT,heq⟩ := ShiftRank.events g P x K δ
  have hs0 (i : Fin N) (k : ℤ) (_ : k ∈ K) (t : ℝ) (_ : t ∈ T) :
      0 ≤ g.score P x w δ i k t := by
    exact sum_nonneg fun p hp => by split <;> [exact hw p hp; exact le_rfl]
  have hc' : (T.card : ℝ) ≤ exp (θ*ε - θ^2/2*V) := (Nat.cast_le.mpr hT).trans hc
  have cost : (∑ t ∈ T, exp ((∑ i, ∑ k ∈ K, u i k * ((θ * g.score P x w δ i k t)^2 / 2))
      - θ * ε)) ≤ 1 := by
    calc
      _ ≤ ∑ _t ∈ T, exp (-(θ*ε - θ^2/2*V)) := by
        apply sum_le_sum
        intro t _
        have h := (OrbitDenseEnergy.budget (θ := θ) g P x w K u hu hs hδ hU hspace t).trans
          (mul_le_mul_of_nonneg_left hv (by positivity))
        exact exp_le_exp.mpr (by linarith only [h])
      _ ≤ 1 := by
        rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
        exact hc'
  obtain ⟨a,ha,h⟩ := OrbitChoice.moments T hK (g.score P x w δ) u (fun _ => θ)
    (fun _ => ε) hu hs hs0 (fun _ _ => hθ) cost
  refine ⟨a,ha,fun t => ?_⟩
  obtain ⟨y,hy,eq⟩ := heq t
  refine le_trans ?_ ((h y hy).trans ?_)
  · exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun k hk =>
      congrArg (u i k * ·) (eq w i k hk))
  · exact le_of_eq (congrArg (· + ε) (sum_congr rfl fun i _ => (eq w i (a i) (ha i)).symm))

/-- Midpoint sampling with a global bound on boundary contacts. -/
theorem simultaneous (g : Mesh B N) (P : Finset ι) (x w : ι → ℝ)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z+k*B) ≤ 1)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hR : 4*B ≤ R) {C : ℝ}
    (hbulk : ∀ (t : ℝ) (S : Finset ι), S ⊆ P →
      (∀ p ∈ S, ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |x p+t-g.left i k| ≤ δ) →
      (S.card:ℝ) ≤ C)
    (hδ : 0 < δ) (hθ : 0 < θ) (hU : 0 < U)
    (hspace : ∀ p ∈ P, ∀ r ∈ P, p ≠ r → 1/U ≤ |x p - x r|)
    (hv : (2*(B/N)*U+1) * (∑ p ∈ P, (w p)^2) ≤ V) (hP : (P.card:ℝ) ≤ U)
    (hc : 2*((N:ℝ)*(2*R/B)*U)+1 ≤ exp (θ*ε - θ^2/2*V)) :
    ∃ a : Fin N → ℤ, (∀ i, -R ≤ g.left i (a i) ∧ g.right i (a i) ≤ R) ∧
      ∀ t : ℝ, (∑ p ∈ P, w p * if |x p+t| ≤ R/2 then W (x p+t) else 0) ≤
        ((∑ i, g.score P x w δ i (a i) t) + ε) +
          (C*M + (∑ p ∈ P, w p) * (B/N)) := by
  have hB := g.period_pos
  obtain ⟨K,hK,hsize,hmem⟩ := OrbitPeriods.choose hB hR
  let u (i : Fin N) (k : ℤ) := W (OrbitExposure.center g i + k*B)
  have hcount := (OrbitPeriods.event_bound (N := N) hB (by linarith : 0 ≤ R) hsize hP).trans hc
  obtain ⟨a,ha,h⟩ := all_shifts g P x w K hK u (fun _ _ _ => hW _) (fun _ => hprob _ _)
    (fun p hp => (hw p hp).1) hδ hθ hU hspace hv hcount
  refine ⟨a,fun i => ?_,fun t => ?_⟩
  · obtain ⟨hl,hr⟩ := (hmem _).mp (ha i)
    exact ⟨hl.trans (g.bounds _ _).1,(g.bounds _ _).2.trans hr⟩
  · have h1 (z : ℝ) : W z ≤ 1 := by simpa using hprob z {0}
    exact (OrbitDenseExposure.bound g P x w (fun p => if |x p+t| ≤ R/2 then W (x p+t) else 0)
      W hW h1 hlip hM hw hR hbulk K hmem t (fun _ _ => rfl)).trans (add_le_add (h t) le_rfl)

end FieldTarget.OrbitDenseSample

#print axioms FieldTarget.OrbitDenseSample.all_shifts
#print axioms FieldTarget.OrbitDenseSample.simultaneous
