import OrbitGaussBox
import OrbitPositive

/-!
# A direction selected before choosing a log period

Use local finiteness only in the compact region where a residue can beat B.
The leader there beats every residue anywhere in the open strip. Only the
chosen direction will need a contour rectangle.
-/
namespace FieldTarget.OrbitGauss
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection (score)
open scoped ComplexConjugate
open Real Set

variable {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ}
  {d : ℕ} {ρ : ℂ} {c δ B : ℝ}

/-- Only poles inside a fixed compact rectangle can compete, for all v in the interval. -/
theorem competitive (hc : 0 < c) (hcδ : c ≤ δ) (hB : -1/2 + 3*δ < B)
    {z : ℂ} (hz : 1/2 < z.re) (hz' : z.re < 1)
    {v : ℝ} (hv : v ∈ Icc 0 δ) (hs : B < score c z v) :
    1/2 + δ < z.re ∧ |z.im| ≤ √(2/c) := by
  have hslope : (1-z.re)*v ≤ δ := by
    simpa using mul_le_mul (show 1-z.re ≤ 1 by linarith) hv.2 hv.1 zero_le_one
  have hcurvature : c * (z.re-1)^2 ≤ δ := by
    exact (mul_le_of_le_one_right hc.le (by nlinarith only [hz,hz'])).trans hcδ
  unfold score at hs
  have hi := mul_nonneg hc.le (sq_nonneg z.im)
  constructor
  · linarith only [hslope,hcurvature,hs,hi,hB,hc,hcδ]
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs, le_div_iff₀' hc]
    linarith only [hslope,hcurvature,hs,hB,hc,hcδ,hz']

/-- Choose both the leading pole and the direction using the raw residues.
The gap holds for all poles, independently of a later rectangle or period. -/
theorem direction
    (han : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hc : 0 < c) (hcδ : c ≤ δ) (hB : -1/2 + 3*δ < B)
    (hρ : 1/2 < ρ.re) (hρ' : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0)
    (hs : B < score c ρ 0) :
    ∃ g, ∃ z : ℂ, 1/2 + δ < z.re ∧ z.re < 1 ∧ r g z ≠ 0 ∧ (z.im = 0 → (r g z).arg = 0) ∧
      ∃ a b gap, 0 < a ∧ a < b ∧ b < δ ∧ 0 < gap ∧ ∀ v ∈ Icc a b,
        B + gap ≤ score c z v ∧ ∀ y : ℂ, 1/2 < y.re → y.re < 1 →
          (∃ k, r k y ≠ 0) → y ≠ z → y ≠ conj z → score c y v + gap ≤ score c z v := by
  classical
  have hδ := hc.trans_le hcδ
  let L := √(2/c)
  let K := (Icc (1/2 + δ) 1) ×ℂ (Icc (-L) L)
  let A := {z : ℂ | 1/2 + δ < z.re ∧ z.re < 1 ∧ |z.im| ≤ L ∧ ∃ g, r g z ≠ 0}
  have hf : A.Finite := by
    have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
    have hRe : ∀ z ∈ K, 1/2 < z.re :=
      fun z hz => (lt_add_of_pos_right _ hδ).trans_le (Complex.mem_reProdIm.mp hz).1.1
    refine (finite_iUnion (fun g => (han g).hasResidues.finite hK hRe)).subset ?_
    rintro z ⟨hz,hz',hi,g,hg⟩
    exact mem_iUnion.mpr ⟨g,Complex.mem_reProdIm.mpr ⟨⟨hz.le,hz'.le⟩,abs_le.mp hi⟩,hg⟩
  have mem {y : ℂ} (hy : 1/2 < y.re) (hy' : y.re < 1) (hr : ∃ g, r g y ≠ 0)
      {v : ℝ} (hv : v ∈ Icc 0 δ) (h : B < score c y v) : y ∈ hf.toFinset := by
    obtain ⟨h₁,h₂⟩ := competitive hc hcδ hB hy hy' hv h
    exact hf.mem_toFinset.mpr ⟨h₁,hy',h₂,hr⟩
  obtain ⟨z,hz,a,b,gap,ha,hab,hb,hgap,hdom⟩ := OrbitLeader.leading_score hc hδ
    (mem hρ hρ' hpole ⟨le_rfl,hδ.le⟩ hs) hs
  obtain ⟨hz₁,hz₂,_,hnz⟩ := hf.mem_toFinset.mp hz
  have hz₀ := (lt_add_of_pos_right _ hδ).trans hz₁
  obtain ⟨g,hg,harg⟩ := OrbitPositive.choose_positive_coefficient r hnz
    (fun i => (han i).conj hz₀) (by
      intro him
      have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
      simpa only [he] using hreal z.re hz₀ hz₂)
  refine ⟨g,z,hz₁,hz₂,hg,harg,a,b,gap,ha,hab,hb,hgap,fun v hv => ?_⟩
  obtain ⟨hle,hrest⟩ := hdom v hv
  refine ⟨hle,fun y hy hy' hr hne hne' => ?_⟩
  rcases le_or_gt (score c y v) B with hs' | hs'
  · exact (add_le_add_left hs' _).trans hle
  · exact hrest y (mem hy hy' hr ⟨ha.le.trans hv.1,hv.2.trans hb.le⟩ hs') hne hne'

end FieldTarget.OrbitGauss

#print axioms FieldTarget.OrbitGauss.competitive
#print axioms FieldTarget.OrbitGauss.direction
