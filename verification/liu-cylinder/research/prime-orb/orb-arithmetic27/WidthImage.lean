import WidthRealize

/-! ## An exact description of every possible selection and of the maximum -/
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

open OrbArithmetic.Sampling

lemma same_span {t : Scale q sa} (b : t.b = s.b) (m : t.m = s.m) : span t = span s := by
  rw [span,span,t.X_eq,s.X_eq,b,m]

theorem possible (s : Scale q sa) (hq : q.Prime) (S : Finset Nat.Primes) :
    (∃ t : Scale q sa, t.b = s.b ∧ t.m = s.m ∧ t.H = s.H ∧
      t.L.card ≤ t.m^3 ∧ Reads t S) ↔ S ⊆ span s := by
  refine ⟨?_,realize s hq S⟩
  rintro ⟨t,b,m,_,_,h⟩
  rw [← same_span b m,← (h 1 (phase_at _)).1]
  exact contained _ hq (phase_at _) _ t.regL.subset

def Saturated (s : Scale q sa) : Prop := Reads s (span s)

theorem attain (s : Scale q sa) (hq : q.Prime) :
    ∃ t : Scale q sa, t.b = s.b ∧ t.m = s.m ∧ t.H = s.H ∧
      t.L.card ≤ t.m^3 ∧ Saturated t := by
  obtain ⟨t,b,m,H,card,h⟩ := realize s hq _ (Finset.Subset.refl (span s))
  exact ⟨t,b,m,H,card,by rw [Saturated,same_span b m];exact h⟩

theorem Saturated.maximal (h : Saturated s) (hq : q.Prime)
    (T : Band) (sub : T.carrier ⊆ Set.Icc (1/(s.b:ℝ)) (s.b:ℝ))
    {u v : ℝ} (hu : Phase s u) (hv : Phase s v)
    {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p) :
    T.weight (u/s.X) w ≤ s.core.weight (v/s.X) w := by
  rw [Band.weight,Band.weight,(h v hv).2]
  exact sum_le_sum_of_subset_of_nonneg (contained _ hq hu _ sub) (fun p _ _ => hw p)

lemma span_bottom (s : Scale q sa) : base s ≤ s.X/s.b := by
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have b1 : (1:ℝ) ≤ s.b := by exact_mod_cast s.b_pos
  rw [s.X_eq,le_div_iff₀ b,base,mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b1 (by decide)) (by positivity)

lemma span_ends (s : Scale q sa) : s.X/s.b ≤ s.b*s.X := by
  have b1 : (1:ℝ) ≤ s.b := by exact_mod_cast s.b_pos
  exact (div_le_self s.X_pos.le b1).trans (le_mul_of_one_le_left s.X_pos.le b1)

theorem Good.span_average (h : Good K s) (g : Gal(K/ℚ)) :
    |(∑ p ∈ span s, ordinary g p) - 2*log s.b/Module.finrank ℚ K| ≤ toll s := by
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have x := s.X_pos
  have e := h _ _ (span_bottom s) (span_ends s) g
  rw [show log (s.b*s.X)-log (s.X/s.b) = 2*log s.b by
    rw [log_mul b.ne' x.ne',log_div x.ne' b.ne'];ring] at e
  exact e

#print axioms possible
#print axioms attain
#print axioms Saturated.maximal
#print axioms Good.span_average
end OrbArithmetic.Peak
