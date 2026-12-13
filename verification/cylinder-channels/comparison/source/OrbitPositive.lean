import OrbitLeader
import OrbitSignal

/-!
# Positive Gaussian windows from a fixed leader

This assembly and the signed coefficient selection adapt the local PositiveSelection
module and OpenAI math, Primes/Select/Dominance, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
We use the deterministic intercept and slope choice, centered phase arcs and
the two-label weighted estimate.
-/
namespace FieldTarget.OrbitPositive
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection (phase score)
open scoped ComplexConjugate
open Filter Real Set Topology

variable {c : ℝ} {S : Finset ℂ}
variable {G : Type*} [Fintype G]

lemma choose_positive_coefficient {z : ℂ} (C : G → ℂ → ℂ) (hnz : ∃ g, C g z ≠ 0)
    (hconj : ∀ g, C g (conj z) = conj (C g z)) (hsum : z.im = 0 → 0 ≤ (∑ g, C g z).re) :
    ∃ g, C g z ≠ 0 ∧ (z.im = 0 → (C g z).arg = 0) := by
  obtain ⟨g, hg⟩ := hnz
  by_cases h : z.im = 0
  swap
  · exact ⟨g, hg, fun H => (h H).elim⟩
  have him (k) : (C k z).im = 0 := Complex.conj_eq_iff_im.mp (by
    rw [← hconj, Complex.conj_eq_iff_im.mpr h])
  have hpos : ∃ k, 0 < (C k z).re := by
    by_contra! hnonpos
    have : ∑ k, (C k z).re < 0 :=
      Finset.sum_neg' (fun _ _ => hnonpos _) ⟨g, Finset.mem_univ _, (hnonpos g).lt_of_ne
        (fun e => hg (Complex.ext e (him _)))⟩
    rw [← Complex.re_sum] at this
    exact (not_lt_of_ge (hsum h)) this
  obtain ⟨k, hk⟩ := hpos
  exact ⟨k, fun e => by simp [e] at hk, fun _ => Complex.arg_eq_zero_iff.mpr ⟨hk.le, him _⟩⟩

/-- A regularly spaced family of windows with large real part of the exponential sum.
For all large `T`, in every block of some fixed length `L` contained in `[a*T,b*T]`
there is a good window of fixed positive length `ℓ`. -/
theorem positive_windows (hc : 0 < c) {B radius : ℝ} (hr : 0 < radius)
    {ρ : ℂ} (hρ : ρ ∈ S) (hB : B < score c ρ 0)
    (C : G → ℂ → ℂ) (hnz : ∀ z ∈ S, ∃ g, C g z ≠ 0)
    (hconj : ∀ z ∈ S, ∀ g, C g (conj z) = conj (C g z))
    (hsum : ∀ z ∈ S, z.im = 0 → 0 ≤ (∑ g, C g z).re) :
    ∃ g : G, ∃ a b L ℓ : ℝ, 0 < a ∧ a < b ∧ b < radius ∧ 0 < L ∧ 0 < ℓ ∧
      ∀ᶠ T in atTop, ∀ t, a * T ≤ t → t + L ≤ b * T →
        ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ),
          exp (B * T) ≤ ∑ z ∈ S, (C g z * Complex.exp (phase c T u z)).re := by
  obtain ⟨z, hz, a, b, gap, ha, hab, hb, hgap, hs⟩ := OrbitLeader.leading_score hc hr hρ hB
  obtain ⟨g, hnz', harg⟩ := choose_positive_coefficient C (hnz z hz) (hconj z hz) (hsum z hz)
  obtain ⟨L, ℓ, hL, hℓ, hwin⟩ := OrbitPhase.phase_windows c z (C g z) harg
  refine ⟨g, a, b, L, ℓ, ha, hab, hb, hL, hℓ, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    OrbitPhase.sum_lower_bound (c := c) (B := B) hz (C g) hnz' (hconj z hz g) hgap] with T hT hsum' t ht ht'
  obtain ⟨x, hx, hx', hw⟩ := hwin T t
  refine ⟨x, hx, hx', fun u hu => ?_⟩
  have hinter : u / T ∈ Icc a b :=
    ⟨(le_div_iff₀ hT).mpr ((ht.trans hx).trans hu.1),
     (div_le_iff₀ hT).mpr ((hu.2.trans hx').trans ht')⟩
  exact hsum' u (hs _ hinter).1 (hs _ hinter).2 (hw _ hu)

end FieldTarget.OrbitPositive

#print axioms FieldTarget.OrbitPositive.choose_positive_coefficient
#print axioms FieldTarget.OrbitPositive.positive_windows
