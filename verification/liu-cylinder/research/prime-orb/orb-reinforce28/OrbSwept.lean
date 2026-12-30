import OrbWeighted
import OrbMany

/-! Moving strip proof of the common point and the embedded tests. -/
noncomputable section
namespace OrbArithmetic.Common
open Filter Real NumberField MeasureTheory FieldTarget AggregateReceiver
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes
open OrbArithmetic.Windows OrbArithmetic.Points OrbArithmetic.Rungs
open PrimeOrb.Strips
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem swept_point (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q P, Dip K s s.b := by
  let g : Gal(K/ℚ) → Gal(K/ℚ) := id
  obtain ⟨C,L,_,h⟩ := Rungs.swept Q hq
  let p := Sweep.amount (Module.finrank ℚ K) 1 2 1
  have hq' : 0 < log (Q.q:ℝ) := log_pos (by exact_mod_cast Q.prime_q.one_lt)
  obtain ⟨k,hk⟩ := exists_nat_gt ((p+L)/(log Q.q/100))
  have price : p < k * log Q.q/100 - L := by
    have t := (div_lt_iff₀ (show 0 < log (Q.q:ℝ)/100 by positivity)).mp hk
    linarith only [t]
  let W := (Thin.overhead Q k+1)*(Module.finrank ℚ K)+1
  obtain ⟨B,D,late⟩ := h k 1 W le_rfl (lt_add_one _) price
  have hw : 0 ≤ W := by
    have ho := Thin.overhead_pos Q k
    unfold W
    positivity
  have ev := ((isLittleO_pow_log_id_atTop (n := D)).const_mul_left
    ((P.J:ℝ)^D)).bound one_pos
  filter_upwards [Scale.tendsto_b.eventually (eventually_ge_atTop B),
    Scale.tendsto_b_real.eventually ev,length_grows Q.q P (W * count g)] with s hb hd wide
  have hp : (log s.m)^D ≤ (s.b : ℝ) := by
    rw [s.m_eq,Nat.cast_pow,log_pow,mul_pow]
    simpa [Real.norm_eq_abs] using (le_abs_self _).trans hd
  obtain ⟨fits,cap,_⟩ := late s hb hp
  have dip : Dip K s (line C s.m-2) := selected g hw (fun j => (cap j).1.le) wide
  exact dip.raise (by linarith only [fits])

open PrimeOrb.Embedded
theorem swept_tests (k : Type) [Field k] [NumberField k] {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    canonical k t := by
  let L := RationalNormalClosure k
  let : Fintype Gal(L/ℚ) := Fintype.ofFinite _
  obtain ⟨Q,hq⟩ := hasDigitPrimes L 1000000
  exact quiet (algebraMap k L) ht hu Q.prime_q.one_lt (swept_point Q hq.le)

theorem swept_statement : _root_.ExtendedRiemannHypothesis.Statement :=
  PrimeOrb.Embedded.conclusion fun k _ _ =>
    swept_tests k LiuOneWeight.range.1.le (LiuOneWeight.range.2.trans_lt (by norm_num))

#print axioms swept_point
#print axioms swept_tests
#print axioms swept_statement
end OrbArithmetic.Common
