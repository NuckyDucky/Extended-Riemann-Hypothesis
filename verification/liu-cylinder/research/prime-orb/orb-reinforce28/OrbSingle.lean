import LiuLayer
import AxisMean
import OrbitAny
import OrbitRescale
import AggregateReceiver

/-! A single nonnegative weight can be given directly to AxisMean.
The same exponent and the same positive width then work at every base.
Both parameters precede the choice of the base. -/
noncomputable section
namespace PrimeOrb.Single
open Filter Real FieldTarget AggregateReceiver
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 5400

variable {d : ℕ} {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {z : ℂ}

def Quiet (d : ℕ) (w : Nat.Primes → ℝ) :=
  ∃ q : ℕ, 1 < q ∧ ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P,
    ¬ BandExcess s.b s.m q s.H s.core d w

theorem dense (h : PrimeAnalytic w r d)
    (sign : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re)
    {J : ℕ} (hj : 100000 ≤ J)
    (hit : 1/2 + 51 / (2*(J:ℝ)+100) < z.re) (hu : z.re < 1) (hne : r z ≠ 0) :
    ∃ P : ScaleParams, P.J = J ∧ ∀ q : ℕ, 1 < q →
      ∀ᶠ k : ℕ in atTop, ∃ s : Scale q P, s.b = q^k ∧
        BandExcess s.b s.m q s.H s.core d w := by
  obtain ⟨c,hc,late⟩ := AxisMean.select (w := fun _ : Unit => w)
    (fun _ => h.nonneg) (fun _ => h.le) (r := r) (d := d) (by simpa using h) sign
    (by omega : 0 < J) hit hu hne
  let P : ScaleParams := ⟨J,hj,c,hc⟩
  refine ⟨P,rfl,fun q hq => ?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  filter_upwards [ht.eventually (eventually_ge_atTop 2),ht.eventually (late q hq),
    ht.eventually (OrbitAny.rounded q J hq)] with k hb hs hround
  obtain ⟨_,H,hH,hsm⟩ := hs
  obtain ⟨L,core,hL,hex⟩ := hround H _ _ hH.subset h.nonneg h.le hsm
  exact ⟨⟨q^k,(q^k)^J,k*J,hb,rfl,(pow_mul ..).symm,L,core,H,hL,hH⟩,rfl,hex⟩

theorem to_band (test : Quiet d w) : LiuLayer.BandCap w d := by
  obtain ⟨q,hq,late⟩ := test
  apply Filter.Eventually.frequently
  refine Filter.Eventually.of_forall fun J hj c hc => ⟨q,hq,?_⟩
  have ev := late ⟨J,hj,c,hc⟩
  rw [Scale.large, eventually_comap] at ev
  exact ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually ev).frequently

theorem zero (h : PrimeAnalytic w r d)
    (sign : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re)
    (test : Quiet d w) (hl : 1/2 < z.re) (hu : z.re < 1) : r z = 0 :=
  LiuLayer.vanish h sign (LiuLayer.smooth_of_band h (to_band test)) hl hu

theorem rounded : RoundStatement := fun q J hq _ => OrbitAny.rounded q J hq

#print axioms dense
#print axioms to_band
#print axioms zero
#print axioms rounded
end PrimeOrb.Single
