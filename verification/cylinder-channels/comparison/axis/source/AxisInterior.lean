import AxisRestore
import OrbitCapacity
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Schedule

/-!
# Retaining the prime sets of any regular scale under small log shifts

The fundamental band, the original scale and the shift tolerance are fixed.
Given an admissible new exponent and a sufficiently small regularity parameter,
arbitrarily large scales reuse that fundamental band and contain every shifted
prime set from the original core.

Interfaces from OpenAI math, Primes/Scale and Activation/High/Schedule,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.AxisInterior
open Filter Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

variable {q : ℕ} {P : ScaleParams}

/-- A single positive tolerance works simultaneously for every dilation and prime. -/
private theorem tolerance (s : Scale q P) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : ℝ, 0 < x → 0 < y → |log y-log x| < r →
      ∀ p ∈ s.core.primes x, |y*(p.val:ℝ)-x*p.val| ≤ 1/(s.m:ℝ)^100/2 := by
  let ε := 1/(s.m:ℝ)^100/2
  have hm : 0 < (s.m:ℝ) := Nat.cast_pos.mpr s.m_pos
  have hb : 0 < (s.b:ℝ) := Nat.cast_pos.mpr s.b_pos
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp
    (continuous_exp.continuousAt (x := (0:ℝ))) (ε/s.b) (by positivity)
  refine ⟨r,hr,fun x y hx hy hxy p hp => ?_⟩
  have hx' := s.core.mem_primes.mp hp
  have hbound := (s.regL.subset (s.regL.core_subset hx')).2
  have hratio : |exp (log y-log x)-1| < ε/s.b := by
    simpa only [Real.dist_eq,exp_zero] using h (x := log y-log x)
      (by rwa [Real.dist_eq,sub_zero])
  have he : y*(p.val:ℝ)-x*p.val = (exp (log y-log x)-1)*(x*p.val) := by
    rw [exp_sub,exp_log hx,exp_log hy,sub_mul,one_mul,← mul_assoc,div_mul_cancel₀ _ hx.ne']
  rw [he,abs_mul,abs_of_pos (s.core.pos_of_mem hx')]
  exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans ((lt_div_iff₀ hb).mp hratio).le

/-- The exponent can be chosen freely, subject only to regular H capacity.
The same L and the same fixed log shift work along the whole cofinal family. -/
theorem revisit_at (hq : 1 < q) (s : Scale q P) :
    ∃ r : ℝ, 0 < r ∧ ∀ P' : ScaleParams, 0 < P'.J → P'.c < 1 →
      P'.c^2*(P'.J:ℝ) < 2 →
      ∃ᶠ t in Scale.large q P', t.L = s.L ∧
        ∀ x y : ℝ, 0 < x → 0 < y → |log y - log x| < r →
          s.core.primes x ⊆ t.core.primes y := by
  obtain ⟨r,hr,ht⟩ := tolerance s
  refine ⟨r,hr,fun P' hJ hu hp => ?_⟩
  have hh := OrbitCapacity.eventual P'.c_pos hu hp hJ
  have hc := (tendsto_pow_atTop hJ.ne').eventually (restore s)
  rw [Scale.large,frequently_comap,frequently_atTop]
  intro n
  obtain ⟨k,⟨hn,hb⟩,⟨H,hH⟩,hcore⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually
      (((eventually_ge_atTop n).and (eventually_ge_atTop s.b)).and (hh.and hc))).exists
  obtain ⟨C,hC,hkeep⟩ := hcore _ hb
  let t : Scale q P' := ⟨q^k,(q^k)^P'.J,k*P'.J,s.b_ge.trans hb,rfl,
    (pow_mul ..).symm,s.L,C,H,hC,hH⟩
  refine ⟨_,hn,t,rfl,rfl,fun x y hx hy hxy p hm => ?_⟩
  exact C.mem_primes.mpr (hkeep _ (s.core.mem_primes.mp hm) _ (ht x y hx hy hxy p hm))

theorem revisit (hq : 1 < q) (s : Scale q P) :
    ∃ P' : ScaleParams, ∃ᶠ t in Scale.large q P', ∀ (x y : ℝ),
      0 < x → 0 < y → |log y - log x| ≤ (radius P').outer →
      s.core.primes x ⊆ t.core.primes y := by
  obtain ⟨r,hr,ht⟩ := revisit_at hq s
  let c := min r (1/1000)
  have hc : 0 < c := by unfold c; positivity
  have hu : c ≤ 1/1000 := min_le_right ..
  let P' : ScaleParams := ⟨100000,by decide,c,hc⟩
  have hp : c^2*(100000:ℝ) < 2 := by
    nlinarith only [hc,hu]
  have hs : (radius P').outer < r :=
    (min_le_right (1/4:ℝ) (c/4)).trans_lt (by linarith only [hr,show c ≤ r from min_le_left ..])
  refine ⟨P',(ht P' (by decide : 0 < (100000:ℕ)) (show c < 1 by linarith only [hu])
    (by simpa only [P',Nat.cast_ofNat] using hp)).mono ?_⟩
  exact fun t h x y hx hy hxy => h.2 x y hx hy (hxy.trans_lt hs)

end FieldTarget.AxisInterior

#print axioms FieldTarget.AxisInterior.revisit_at
#print axioms FieldTarget.AxisInterior.revisit
