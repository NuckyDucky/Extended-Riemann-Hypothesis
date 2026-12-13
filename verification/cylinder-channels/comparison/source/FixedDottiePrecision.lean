import FixedDottieUniform
import FixedDottieBudget
import FixedDottieTwo

/-!
# One field cap and a common precision across the whole grid

A rational upper bound for the cap at s = 2 also bounds the omitted Mellin
tail by B / S. The order m, cutoff S and precision n may grow independently.
After choosing the inverse column, every sufficiently accurate measurement
of the finite moments will pass.
-/

namespace FieldTarget.FixedDottieMesh

open Metric Filter DiskMatrix ArtinPrimitiveRootsConjecture
open DedekindZetaZeroFree.AbelianQuotient

noncomputable section

variable (K : Type) [Field K] [NumberField K]

def NearMoments (a : Address) (m S n : ℕ) (A : Fin m → ℚ × ℚ) : Prop :=
  ∀ i < m, ‖momentJet K S a i - column A i‖ ≤ 2 * (dyadicStep n : ℝ)

def Stable (a : Address) (B : ℚ) (m S n : ℕ) : Prop :=
  ∃ (d : ℕ) (b : Fin d → ℚ × ℚ), ∀ A : Fin m → ℚ × ℚ,
    NearMoments K a m S n A → checkAt a B S n A b = true

theorem dyadic_near (a : Address) (m S n : ℕ) :
    NearMoments K a m S n (dyadicCenters m (momentJet K S a) n) := by
  intro i hi
  rw [column, dite_eq_left hi]
  exact dyadic_point_bound n (momentJet K S a i)

theorem twoMass_le_twoCap : twoMass K ≤ twoCap K :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (norm_nonneg _))

variable (B : ℚ)

theorem twoCap_sign (hB : twoCap K ≤ B) : 0 ≤ B := by
  have h := (twoMass_nonneg K).trans ((twoMass_le_twoCap K).trans hB)
  exact_mod_cast h

/-- The exact rational allowance covers both the tail and any admitted
measurement error on the finite integral. -/
theorem errorQ_encloses (hB : twoCap K ≤ B) {a : Address} {m S n : ℕ}
    {A : Fin m → ℚ × ℚ} (hS : 1 ≤ S) (ha : NearMoments K a m S n A) :
    ∀ i < m, thetaTail K S * (outer a)⁻¹ ^ i + ‖momentJet K S a i - column A i‖ ≤
      allow (errorQ a B m S n) i := by
  have ht := (thetaTail_le_twoMass K (S := (S : ℝ)) (by exact_mod_cast hS)).trans
    (div_le_div_of_nonneg_right ((twoMass_le_twoCap K).trans hB) (Nat.cast_nonneg _))
  have hR := (size_pos a).trans (size_lt_outer a)
  intro i hi
  rw [errorQ_cast a B m S n i hi, outerQ_cast]
  exact add_le_add (mul_le_mul_of_nonneg_right ht (pow_nonneg (inv_nonneg.mpr hR.le) _)) (ha i hi)

theorem checkAt_sound (hB : twoCap K ≤ B) {a : Address} {m S n d : ℕ}
    {A : Fin m → ℚ × ℚ} {b : Fin d → ℚ × ℚ} (ha : NearMoments K a m S n A)
    (hp : checkAt a B S n A b = true) :
    ∀ z ∈ closedBall (point a) (size a), mixedThetaContinuation K z ≠ 0 := by
  obtain ⟨⟨hS, hd⟩, hpass⟩ := (checkAt_iff _ _ _ _ _ _).mp hp
  exact covered_sound K a B ((fieldCap_le_twoCap K).trans hB) hS
    ⟨d, hd, b, A, errorQ a B m S n, errorQ_encloses K B hB hS ha, hpass⟩

theorem stable_sound (hB : twoCap K ≤ B) {a : Address} {m S n : ℕ}
    (h : Stable K a B m S n) :
    ∀ z ∈ closedBall (point a) (size a), mixedThetaContinuation K z ≠ 0 := by
  obtain ⟨d, b, hb⟩ := h
  have ha := dyadic_near K a m S n
  exact checkAt_sound K B hB ha (hb _ ha)

/-- One column for this disk works on a full product of tails in m, S and n.
It also works for every choice of the measured vector within tolerance. -/
theorem eventually_stable_column (hB : twoCap K ≤ B) (a : Address)
    (h : ∀ z ∈ closedBall (point a) (size a), mixedThetaContinuation K z ≠ 0) :
    ∃ (d : ℕ) (b : Fin d → ℚ × ℚ), ∀ᶠ p : ℕ × ℕ × ℕ in atTop,
      ∀ A : Fin p.1 → ℚ × ℚ, NearMoments K a p.1 p.2.1 p.2.2 A →
        checkAt a B p.2.1 p.2.2 A b = true := by
  have hB0 := twoCap_sign K B hB
  obtain ⟨d, b, hb⟩ := DiskMatrix.eventually_small (size_pos a).le (size_lt_outer a)
    (outer_diff K a) ((reading_nonzero_iff K a).mpr h) B (show (0 : ℝ) < 1/4 by norm_num)
  obtain ⟨m₀, hm⟩ := eventually_atTop.mp hb
  have hn := errorQ_noise_eventually a b hB0
    (by rw [innerQ_cast]; exact (size_pos a).le)
    (by rw [outerQ_cast]; exact (size_pos a).trans (size_lt_outer a))
    (by rw [innerQ_cast, outerQ_cast]; exact ratio a)
  refine ⟨d, b, ?_⟩
  filter_upwards [eventually_ge_atTop ((m₀,1,0) : ℕ × ℕ × ℕ), hn] with p hp hnoise
  obtain ⟨hd, hs⟩ := hm p.1 hp.1
  have hS : 1 ≤ p.2.1 := hp.2.1
  intro A ha
  have he := errorQ_encloses K B hB hS ha
  have hu : ∀ i < p.1, ‖jet (mixedThetaCompletedReading K) (point a) i - column A i‖ ≤
      allow (errorQ a B p.1 p.2.1 p.2.2) i := by
    intro i hi
    have ht := dist_triangle (jet (mixedThetaCompletedReading K) (point a) i)
      (momentJet K p.2.1 a i) (column A i)
    simp only [dist_eq_norm] at ht
    have ht' := moment_jet_error K (S := (p.2.1 : ℝ)) (by exact_mod_cast hS) a i
    exact (ht.trans (add_le_add ht' le_rfl)).trans (he i hi)
  refine (checkAt_iff _ _ _ _ _ _).mpr ⟨⟨hS, hd⟩, passes_of_enclosure (innerQ_nonneg a)
    (innerQ_lt_outerQ a) hB0 (errorQ_nonneg a hB0) hu ?_⟩
  rw [← innerQ_cast, ← outerQ_cast] at hs
  linarith only [hs, hnoise]

theorem clear_iff_eventually_stable (hB : twoCap K ≤ B) (N H : ℕ) :
    Clear K N H ↔ ∀ᶠ p : ℕ × ℕ × ℕ in atTop,
      ∀ a ∈ grid N H, Stable K a B p.1 p.2.1 p.2.2 := by
  constructor
  · intro h
    refine (Finset.eventually_all (grid N H)).mpr ?_
    intro a ha
    obtain ⟨d, b, hb⟩ := eventually_stable_column K B hB a (h a ha)
    exact hb.mono fun _ hp => ⟨d, b, hp⟩
  · intro h
    obtain ⟨p, hp⟩ := h.exists
    exact fun a ha => stable_sound K B hB (hp a ha)

/-- In particular one integer t may serve as order, cutoff and precision. -/
theorem rh_iff_common_precision (hB : twoCap K ≤ B) :
    DedekindZetaRH K ↔ ∀ k : ℕ, ∀ᶠ t : ℕ in atTop, ∀ a ∈ grid k k, Stable K a B t t t := by
  constructor
  · intro h k
    obtain ⟨p, hp⟩ := eventually_atTop.mp
      ((clear_iff_eventually_stable K B hB k k).mp (clear_of_rh K h k k))
    refine eventually_atTop.mpr ⟨max p.1 (max p.2.1 p.2.2), fun t ht => hp (t,t,t) ?_⟩
    exact ⟨(max_le_iff.mp ht).1, max_le_iff.mp (max_le_iff.mp ht).2⟩
  · intro h
    apply rh_of_cofinal_clear K
    intro k
    obtain ⟨t, ht⟩ := (h k).exists
    exact ⟨k, le_rfl, k, le_rfl, fun a ha => stable_sound K B hB (ht a ha)⟩

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.dyadic_near
#print axioms FieldTarget.FixedDottieMesh.twoMass_le_twoCap
#print axioms FieldTarget.FixedDottieMesh.twoCap_sign
#print axioms FieldTarget.FixedDottieMesh.errorQ_encloses
#print axioms FieldTarget.FixedDottieMesh.checkAt_sound
#print axioms FieldTarget.FixedDottieMesh.stable_sound
#print axioms FieldTarget.FixedDottieMesh.eventually_stable_column
#print axioms FieldTarget.FixedDottieMesh.clear_iff_eventually_stable
#print axioms FieldTarget.FixedDottieMesh.rh_iff_common_precision
