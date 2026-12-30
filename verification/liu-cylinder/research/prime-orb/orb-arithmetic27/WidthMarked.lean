import WidthDrop

/-! ## Sustained excess on components of the original band -/
noncomputable section
namespace OrbArithmetic.Width
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical



open OrbArithmetic.Points OrbArithmetic.Layers
open Activation.Extraction Activation.LowSensors
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams} {q : ℕ}

theorem late (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ s in Scale.large Q.q sa, RunBound K s E := by
  obtain ⟨B,D,E,he,h⟩ := uniform_drop Q hq
  have ev := ((isLittleO_pow_log_id_atTop (n := D)).const_mul_left
    ((sa.J:ℝ)^D)).bound one_pos
  refine ⟨E,he,?_⟩
  filter_upwards [Scale.tendsto_b.eventually (eventually_ge_atTop B),
    Scale.tendsto_b_real.eventually ev] with s hb hd
  apply h s hb
  rw [s.m_eq,Nat.cast_pow,log_pow,mul_pow]
  simpa [Real.norm_eq_abs] using (le_abs_self _).trans hd

variable {s : Scale q sa} {E : ℝ}

def marked (s : Scale q sa) (F : ℝ) (g : Gal(K/ℚ)) : Finset (ℝ × ℝ) :=
  s.H.intervals.filter fun p => ∀ u ∈ Set.Icc p.1 p.2,
    log q / Module.finrank ℚ K + F/s.m ≤ s.core.weight (u/s.X) (primeWeight g)

theorem RunBound.marked_length (h : RunBound K s E) (g : Gal(K/ℚ)) :
    (∑ p ∈ marked s (E+surcharge K sa.c_pos) g, (log p.2 - log p.1)) <
      ceiling (Module.finrank ℚ K) E := by
  let S := marked s (E+surcharge K sa.c_pos) g
  let I := ↥S
  have mem (i : I) := (Finset.mem_filter.mp i.property).1
  let l (i : I) := log i.val.1 - log s.X
  let w (i : I) := log i.val.2 - log i.val.1
  have lo (i : I) : sa.c ≤ w i := s.regH.length _ (mem i)
  have rel (i : I) : l i + w i = log i.val.2 - log s.X := by unfold l w;ring
  have sep (i j : I) (h : i.val.2 ≤ j.val.1) : l i + w i ≤ l j := by
    rw [rel]
    exact sub_le_sub_right (log_le_log
      ((s.H.pos _ (mem i)).trans (s.H.lt _ (mem i))) h) _
  have dis (i j : I) (ne : i ≠ j) : l i+w i ≤ l j ∨ l j+w j ≤ l i :=
    (s.H.separated _ (mem i) _ (mem j) (fun h => ne (Subtype.ext h))).imp (sep i j) (sep j i)
  have high (i : I) (x : ℝ) (hx : x ∈ Set.Icc (l i) (l i + w i)) :
      HighPoint s (Module.finrank ℚ K) (primeWeight g) (E+surcharge K sa.c_pos) x := by
    have u : exp (x + log s.X) ∈ Set.Icc i.val.1 i.val.2 := by
      constructor
      · apply (log_le_iff_le_exp (s.H.pos _ (mem i))).mp
        exact sub_le_iff_le_add.mp hx.1
      · apply (le_log_iff_exp_le ((s.H.pos _ (mem i)).trans (s.H.lt _ (mem i)))).mp
        exact le_sub_iff_add_le.mp (hx.2.trans_eq (rel i))
    have hot := (Finset.mem_filter.mp i.property).2 _ u
    have inH := s.H.interval_subset (mem i) u
    have dom := div_le_div_of_nonneg_right (s.regH.subset inH).2 s.X_pos.le
    rw [exp_add, exp_log s.X_pos, mul_div_cancel_right₀ _ s.X_pos.ne'] at hot dom
    exact ⟨dom,hot⟩
  obtain ⟨N,R,runs,sz⟩ := Layers.partition sa.c_pos l w lo dis high
  have eq := sz.trans (S.sum_attach (fun i => log i.2 - log i.1))
  exact eq.symm.trans_lt (h sa.c_pos R g runs)

theorem RunBound.marked_size (h : RunBound K s E) (g : Gal(K/ℚ)) :
    ((marked s (E+surcharge K sa.c_pos) g).card:ℝ) * sa.c <
      ceiling (Module.finrank ℚ K) E := by
  apply lt_of_le_of_lt _ (h.marked_length g)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun p hp => s.regH.length p (Finset.mem_filter.mp hp).1

#print axioms late
#print axioms RunBound.marked_length
#print axioms RunBound.marked_size
end OrbArithmetic.Width
