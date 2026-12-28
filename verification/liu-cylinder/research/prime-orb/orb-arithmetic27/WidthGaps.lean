import WidthRadius

/-! ## Bounded gaps in every dyadic range give the matching order of position radius -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

/-- A quantitative input about ordinary primes, stated separately.
The unbounded sequence formulation of a liminf would be weaker. -/
def Dyadic (D : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∃ p t : Nat.Primes, x ≤ p.val ∧ (p.val:ℝ) < t.val ∧
    (t.val:ℝ) ≤ 2*x+D ∧ (t.val:ℝ)-p.val ≤ D

lemma quarter (s : Scale q sa) : s.X / s.b ≤ s.b*s.X / 4 := by
  have b2 : (2:ℝ) ≤ s.b := by exact_mod_cast s.b_ge
  have b : 0 < (s.b:ℝ) := by linarith
  rw [div_le_div_iff₀ b (by norm_num)]
  have e : (4:ℝ) ≤ s.b*s.b := by nlinarith only [b2]
  linarith only [mul_le_mul_of_nonneg_left e s.X_pos.le]

/-- For each large prime scale, use x = (U-D)/2. The upper endpoint U is
composite. The factor is D, including the translation by the largest shift. -/
theorem bounded_radius (hq : q.Prime) {D : ℝ} (gaps : Dyadic D) :
    ∀ᶠ s : Scale q sa in Scale.large q sa, ∀ ρ : ℝ, 0 ≤ ρ → Separates (span s) ρ →
      ρ*(s.b*s.X) < D := by
  have y : Tendsto (fun s : Scale q sa => ((s.b:ℝ)*s.X-D)/2) (Scale.large q sa) atTop :=
    tendsto_atTop.2 fun A => by
      filter_upwards [total_top.eventually (eventually_ge_atTop (2*A+D))] with s hs
      linarith only [hs]
  filter_upwards [y.eventually gaps, total_top.eventually (eventually_gt_atTop (2*D)),
    total_top.eventually (eventually_gt_atTop 0)] with s h big pos
  intro ρ _ law
  obtain ⟨p,t,lo,lt,hi,d⟩ := h
  let U := (s.b:ℝ)*s.X
  have e : (t.val:ℝ) < U := (show (t.val:ℝ) ≤ U by unfold U;linarith only [hi]).lt_of_ne
    ((edge s hq).2 t)
  have l : s.X/s.b ≤ (p.val:ℝ) := by linarith only [quarter s,lo,big]
  have hp : p ∈ span s := (mem_span s).mpr ⟨l,lt.trans e⟩
  have ht : t ∈ span s := (mem_span s).mpr ⟨l.trans lt.le,e⟩
  have bound := law.gap hp ht (by rintro rfl;exact lt_irrefl _ lt)
  rw [abs_of_pos (sub_pos.mpr lt)] at bound
  have ps := add_pos (ppos p) (ppos t)
  have U0 : 0 < U := pos
  apply lt_of_mul_lt_mul_right _ ps.le
  have adj : (U-D) ≤ 2*(p.val:ℝ) := by unfold U; linarith only [lo]
  have nd : 0 ≤ D := ((sub_pos.mpr lt).trans_le d).le
  have ne : 0 ≤ U-D := by unfold U; linarith only [big,nd]
  change ρ*U*((p.val:ℝ)+t.val) < D*_
  linarith only [mul_lt_mul_of_pos_right bound U0,
    mul_le_mul_of_nonneg_right d ne,mul_le_mul_of_nonneg_left adj nd]

#print axioms bounded_radius
end OrbArithmetic.Peak
