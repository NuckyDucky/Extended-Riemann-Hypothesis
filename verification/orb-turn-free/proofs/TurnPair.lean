import TurnShift
import TurnLocal

/-!
# Two positive quadratic integrals determine the signed prime comparison

The width constraint applies to the chosen subinterval, not to the
components required by regularity. The comparison is exact.
-/
noncomputable section
namespace PrimeOrb.TurnPair
open Real MeasureTheory Filter Finset FieldTarget AggregateReceiver
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points
open PrimeOrb.TurnMean PrimeOrb.TurnSquare PrimeOrb.TurnRays
open PrimeOrb.TurnRaw PrimeOrb.TurnExact PrimeOrb.TurnShift
open scoped Classical Topology ENNReal
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {q : ℕ} {P : ScaleParams} (s : Scale q P) {l r n : ℝ}
local notation "K₀" => Discriminant23GaloisField

lemma positive_shift (lr : l < r) (large : (r-l)*s.b ≤ n)
    {v : ℝ} (hv : v ∈ logs s.core) :
    0 ≤ E s l r v + n*exp (-v) := by
  have b := s.b_pos
  have ve := exp_le_exp.mpr (core_subset s hv).2
  rw [exp_log (by positivity : 0 < (s.b:ℝ))] at ve
  have h : r-l ≤ n * exp (-v) := by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos v)]
    exact (mul_le_mul_of_nonneg_left ve (sub_nonneg.mpr lr.le)).trans large
  have low : -(r-l) ≤ E s l r v := by
    unfold E Peak.slice
    rw [← zero_sub]
    exact sub_le_sub (sum_nonneg fun p _ => positive_turn p) le_rfl
  linarith only [low,h]

theorem adjacent (lr : l < r) (large : (r-l)*s.b ≤ n) :
    shifted s l r (n+1) - shifted s l r n =
      (2*n+1)*reciprocal s + 2*discrepancy s l r := by
  have b := s.b_pos
  have hn := le_trans (mul_nonneg (sub_nonneg.mpr lr.le)
    (Nat.cast_nonneg _ : (0:ℝ) ≤ s.b)) large
  have up : (r-l)*s.b ≤ n+1 := large.trans (le_add_of_nonneg_right zero_le_one)
  change (∫ v in logs s.core, moved s l r (n+1) v) - (∫ v in logs s.core, moved s l r n v)
    = (2*n+1)*(∫ v in logs s.core, exp (-v)) + 2*(∫ v in logs s.core, E s l r v)
  rw [← integral_sub (moved_int s l r (by positivity)) (moved_int s l r hn),
    ← integral_const_mul,← integral_const_mul,
    ← integral_add ((reciprocal_integrable s).const_mul _) ((E_integrable s l r).const_mul _)]
  refine setIntegral_congr_fun (logs_measurable _) ?_
  intro v hv
  dsimp only
  rw [moved,moved,max_eq_left (positive_shift s lr up hv),max_eq_left (positive_shift s lr large hv),
    exp_neg]
  field_simp
  ring

theorem two (lr : l < r) (short : r-l ≤ 1/(s.b:ℝ)) :
    shifted s l r 2 - shifted s l r 1 = 3*reciprocal s + 2*discrepancy s l r := by
  have hb : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have a := adjacent s lr ((le_div_iff₀ hb).mp short)
  norm_num at a
  exact a

def Test (A l r : ℝ) : Prop :=
  l < r ∧ Set.Icc l r ⊆ logs s.H ∧
    shifted s l r 2 - shifted s l r 1 <
      3*reciprocal s + 2*((r-l)*(A-s.core.logLength))

theorem paired_iff (A : ℝ) :
    (∃ u ∈ s.H.carrier, Paper.turnMass s u < A) ↔
      ∃ l r : ℝ, r-l < 1/(s.b:ℝ) ∧ Test s A l r := by
  have b := s.b_pos
  rw [TurnLocal.signed_iff s A (show 0 < 1/(s.b:ℝ) by positivity)]
  refine exists_congr fun l => exists_congr fun r => and_congr_right fun width => ?_
  unfold Test TurnLocal.Test
  refine and_congr_right fun lr => and_congr_right fun _ => ?_
  rw [two s lr width.le]
  constructor <;> intro h <;> linarith only [h]

theorem aggregate_iff :
    AggregateNoExcess K₀ ↔ ∃ q : ℕ, 1 < q ∧ ∀ P : ScaleParams,
      ∀ᶠ s in Scale.large q P, ∃ l r : ℝ,
        r-l < 1/(s.b:ℝ) ∧ Test s (log q + 6*(s.b:ℝ)/s.m) l r := by
  rw [TurnLocal.aggregate_iff zero_lt_one]
  refine exists_congr fun q => and_congr_right fun _ => forall_congr' fun P => ?_
  apply Filter.eventually_congr
  filter_upwards with s
  rw [← TurnLocal.signed_iff s _ zero_lt_one,← paired_iff]

#print axioms positive_shift
#print axioms adjacent
#print axioms two
#print axioms paired_iff
#print axioms aggregate_iff
end PrimeOrb.TurnPair
end
