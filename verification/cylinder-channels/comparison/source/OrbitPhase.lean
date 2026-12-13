import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Dominance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centered Gaussian phase windows

The phase and the half-height interface come from OpenAI math, Primes/Select/Dominance,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0. Here a ceiling selects
the first center a whole arc can fit around. The radius and block length are explicit.
-/
namespace FieldTarget.OrbitPhase
open Real Set
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection

/-- The selected center is an exact winding, with room for both halves of the arc. -/
theorem centered {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hπ : α < π/2) (θ t : ℝ) :
    ∃ y : ℝ, t + α/γ ≤ y ∧ y < t + α/γ + 2*π/γ ∧
      (∃ n : ℤ, γ*y = θ + n*(2*π)) ∧
      ∀ u : ℝ, |u-y| ≤ α/γ → cos α ≤ cos (θ - γ*u) := by
  let P := 2*π/γ
  have hp : 0 < P := by unfold P; positivity
  let v := (t + α/γ - θ/γ) / P
  let n := ⌈v⌉
  let y := θ/γ + n*P
  have hl : t + α/γ - θ/γ ≤ (n:ℝ)*P := (div_le_iff₀ hp).mp (Int.le_ceil v)
  have hu : (n:ℝ)*P < t + α/γ - θ/γ + P := by
    have h := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one v) hp
    rw [add_mul,one_mul,show v*P = t + α/γ - θ/γ from div_mul_cancel₀ _ hp.ne'] at h
    exact h
  have hy : γ*y = θ + n*(2*π) := by unfold y P; field_simp
  refine ⟨y, by unfold y; linarith only [hl], ?_, ⟨n,hy⟩, ?_⟩
  · change y < t + α/γ + P
    unfold y
    linarith only [hu]
  · intro u h
    have hdist : |γ*(u-y)| ≤ α := by
      rw [abs_mul, abs_of_pos hγ, mul_comm]
      exact (le_div_iff₀ hγ).mp h
    have hid : θ - γ*u = -(γ*(u-y)) - n*(2*π) := by linarith only [hy]
    rw [hid, cos_sub_int_mul_two_pi, cos_neg, ← cos_abs (γ*(u-y))]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hdist

/-- Explicit full width and block overhead for every nonzero signed frequency. -/
theorem arc {γ α : ℝ} (hγ : γ ≠ 0) (hα : 0 < α) (hπ : α < π/2) (θ t : ℝ) :
    ∃ x, t ≤ x ∧ x + 2*(α/|γ|) ≤ t + (2*π/|γ| + 2*(α/|γ|)) ∧
      ∀ u ∈ Icc x (x + 2*(α/|γ|)), cos α ≤ cos (θ - γ*u) := by
  have oriented : ∃ φ : ℝ, ∀ u : ℝ, cos (φ - |γ| * u) = cos (θ - γ*u) := by
    rcases lt_or_gt_of_ne hγ with hn | hp
    · refine ⟨-θ, fun u => ?_⟩
      rw [abs_of_neg hn, show -θ - -γ*u = -(θ - γ*u) by ring, cos_neg]
    · exact ⟨θ,fun _ => by rw [abs_of_pos hp]⟩
  obtain ⟨φ,hφ⟩ := oriented
  obtain ⟨y,hl,hu,_,hw⟩ := centered (abs_pos.mpr hγ) hα hπ φ t
  refine ⟨y - α/|γ|,by linarith only [hl],by linarith only [hu],?_⟩
  rintro u ⟨hu₁,hu₂⟩
  rw [← hφ]
  exact hw u (abs_le.mpr (by constructor <;> linarith only [hu₁,hu₂]))

theorem windows (c : ℝ) (z A : ℂ) (harg : z.im = 0 → A.arg = 0)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ T t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), κ ≤ cos (A.arg + (phase c T u z).im) := by
  by_cases hz : z.im = 0
  · refine ⟨1,1,one_pos,one_pos,fun T t => ⟨t,le_rfl,le_rfl,fun u _ => ?_⟩⟩
    simpa [phase, harg hz, hz, pow_two] using hκ1.le
  have hα := arccos_pos.mpr hκ1
  have hp := arccos_lt_pi_div_two.mpr hκ
  have hf := abs_pos.mpr hz
  refine ⟨2*π/|z.im| + 2*(arccos κ/|z.im|), 2*(arccos κ/|z.im|),
    by positivity, by positivity, fun T t => ?_⟩
  obtain ⟨x,hl,hu,h⟩ := arc hz hα hp (A.arg + (phase c T 0 z).im) t
  refine ⟨x,hl,hu,fun u hmem => ?_⟩
  have hlin : A.arg + (phase c T u z).im =
      A.arg + (phase c T 0 z).im - z.im*u := by simp [phase]; ring
  rw [hlin]
  simpa only [cos_arccos (by linarith : -1 ≤ κ) hκ1.le] using h u hmem

theorem phase_windows (c : ℝ) (z A : ℂ) (harg : z.im = 0 → A.arg = 0) :
    ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ T t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), 1 / 2 ≤ cos (A.arg + (phase c T u z).im) :=
  windows c z A harg (by norm_num) (by norm_num)

end FieldTarget.OrbitPhase

#print axioms FieldTarget.OrbitPhase.centered
#print axioms FieldTarget.OrbitPhase.arc
#print axioms FieldTarget.OrbitPhase.windows
#print axioms FieldTarget.OrbitPhase.phase_windows
