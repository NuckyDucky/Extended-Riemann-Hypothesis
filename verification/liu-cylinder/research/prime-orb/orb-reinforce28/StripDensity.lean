import StripShape

/-!
## Select only after fixing the actual charge of the earlier sensors

The two density limits are independent. We keep their exact endpoints.
Only the sum must have strict slack. The core prime cutoff follows from
the location of the low band.
-/
noncomputable section
namespace OrbArithmetic.Rungs
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
open OrbArithmetic.Windows
open PrimeOrb.Strips
open scoped Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h x R U : ℝ} {j : ℕ}


lemma core_primes (s : Scale q P) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ p ∈ s.core.primes y, s.m < p.val := by
  have h : 0 < (1:ℝ)/s.b := one_div_pos.mpr (by exact_mod_cast s.b_pos)
  have sm : ∀ᶠ y in 𝓝 (0:ℝ), y*s.m < (1:ℝ)/s.b :=
    (continuous_id'.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa only [zero_mul] using h : (0:ℝ)*s.m < 1/s.b))
  filter_upwards [self_mem_nhdsWithin,sm.filter_mono nhdsWithin_le_nhds] with y hy le p hp
  have lo := (s.regL.subset (s.regL.core_subset (s.core.mem_primes.mp hp))).1
  have pos : 0 < y := hy
  exact_mod_cast (mul_lt_mul_iff_right₀ pos).mp (le.trans_le lo)

lemma available {wa wb : Nat.Primes → ℝ}
    (ha : Density d wa) (hb : Density d wb)
    (room : h < s.m*(s.core.logLength/d) + B.logLength/d) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), h ≤ s.m*s.core.weight y wa + B.weight y wb := by
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  obtain ⟨v,hv,hc⟩ := exists_between
    (show (h-B.logLength/d)/s.m < s.core.logLength/d by
      rw [div_lt_iff₀ hm]; linarith only [room])
  rw [div_lt_iff₀ hm] at hv
  filter_upwards [ha s.core v hc,hb B (h-s.m*v) (by linarith only [hv])] with y h1 h2
  linarith only [mul_le_mul_of_nonneg_left h1 hm.le,h2]

theorem choose {wa wb : Nat.Primes → ℝ} (ha : Density d wa) (hb : Density d wb)
    (room : h < s.m*(s.core.logLength/d) + B.logLength/d)
    (U : ℝ) (hR : 0 < R) (hx : 0 < x) (j : ℕ) :
    ∃ b : ℝ, 0 < b ∧ b < 1 / s.b ∧ (∀ u ∈ B.carrier, b < u) ∧ b*U ≤ R ∧
      ∀ y ∈ Set.Icc (left d x j b) (9*b),
        h ≤ s.m*s.core.weight y wa + B.weight y wb ∧
        ∀ p ∈ s.core.primes y, s.m < p.val := by
  have good := (available ha hb room).and (core_primes s)
  obtain ⟨v,hv,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp good
  have cheap : ∀ᶠ b : ℝ in 𝓝 0, b*U ≤ R := by
    have h : 0*U < R := by rwa [zero_mul]
    exact (continuous_id'.mul continuous_const).continuousAt.eventually (ge_mem_nhds h)
  have hs' : 0 < 1 / (s.b:ℝ) := one_div_pos.mpr (by exact_mod_cast s.b_pos)
  have hsmall : ∀ᶠ b in 𝓝 (0:ℝ), b < 1 / (s.b:ℝ) ∧ b < v/9 :=
    (eventually_lt_nhds hs').and (eventually_lt_nhds (div_pos hv (by norm_num : (0:ℝ)<9)))
  obtain ⟨b,hb,hbB,hold,hle,hv'⟩ := ((show ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b from self_mem_nhdsWithin).and
    ((tiny_below B).and ((cheap.and hsmall).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨b,hb,hle,hbB,hold,?_⟩
  intro y hy
  exact hs (show y ∈ Set.Ioo 0 v from
    ⟨(left_pos d j hx hb).trans_le hy.1,hy.2.trans_lt (by linarith only [hv'])⟩)

#print axioms core_primes
#print axioms available
#print axioms choose
end OrbArithmetic.Rungs
