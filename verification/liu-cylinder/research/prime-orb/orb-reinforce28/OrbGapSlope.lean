import OrbGap

/-! Quantitative separation at the same field, scale, band and weight. -/
noncomputable section
namespace PrimeOrb.Separation
open Filter Real Finset NumberField
open OrbArithmetic.Points OrbArithmetic.Moving OrbArithmetic.Common
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget AggregateReceiver LipschitzTest
open FieldTarget.LiuOneWeight (θ)
open scoped Classical Topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {ι : Type} [Fintype ι] {q j : ℕ} {P : ScaleParams} {s : Scale q P}
    {d : ℕ} {w : Nat.Primes → ℝ} {R : ℝ}
open OrbArithmetic.Peak OrbArithmetic.Sampling

def Reading (K : Type) [Field K] [NumberField K] (s : Scale q P) (d : ℕ)
    (w : Nat.Primes → ℝ) : Prop :=
  ∀ u ∈ s.H.carrier,
  let loss := ((Module.finrank ℚ K:ℝ)/d)*toll s
  let mean := 2*log s.b/d
  mean - 2*loss ≤ s.core.weight (u/s.X) w ∧
  s.core.weight (u/s.X) w ≤ mean + loss

omit [IsGalois ℚ K] in
theorem linear (good : Good K s) (test : Testable s) (hd : 0 < d)
    (ok : Matches K s.b d w) (u : ℝ) (phase : Phase s u) :
    let fee := ((Module.finrank ℚ K:ℝ)/d)*toll s
    2*log s.b/d - 2*fee ≤ s.core.weight (u/s.X) w ∧
    s.core.weight (u/s.X) w ≤ 2*log s.b/d + fee := by
  obtain ⟨ι,inst,g,a,pos,one,same⟩ := ok
  let D := (Module.finrank ℚ K:ℝ)/d
  have kp : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have Dp : 0 < D := div_pos kp dp
  have match_core : s.core.weight (u/s.X) w =
      D * s.core.weight (u/s.X) (OrbArithmetic.Common.blend g a) := by
    rw [Band.weight,Band.weight,mul_sum]
    have hu : u ∈ s.H.carrier := by rw [test.1]; exact phase_inside s phase
    exact sum_congr rfl fun p hp => same p (s.b_le_m.trans (Pullback.escape hu hp))
  let M := 2*log s.b/Module.finrank ℚ K
  let V := fun i => s.core.weight (u/s.X) (primeWeight (g i))
  have lo : M - 2*toll s ≤ ∑ i, a i * V i := by
    calc
      _ = ∑ i, a i * (M - 2*toll s) := by rw [← sum_mul,one,one_mul]
      _ ≤ _ := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (good.value test.2.2 phase (g i)).1 (pos i)
  have hi : (∑ i, a i * V i) ≤ M + toll s := by
    calc
      _ ≤ ∑ i, a i * (M + toll s) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (good.value test.2.2 phase (g i)).2 (pos i)
      _ = _ := by rw [← sum_mul,one,one_mul]
  have ref : D*M = 2*log s.b/d := by unfold M D; field_simp
  rw [match_core,read_blend]
  have lo' := mul_le_mul_of_nonneg_left lo Dp.le
  have hi' := mul_le_mul_of_nonneg_left hi Dp.le
  rw [mul_sub,ref,mul_left_comm D 2] at lo'
  rw [mul_add,ref] at hi'
  exact ⟨lo',hi'⟩

theorem each (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hp : q.Prime) (hq : 1 ≤ log q) (hj : 100000 ≤ j) (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Scale q (params q j hq hj), s.b = q^n ∧ High K s L := by
  let d := (Module.finrank ℚ K:ℝ)
  have hd : 0 < d := by unfold d; exact_mod_cast Module.finrank_pos
  let C := (log q + (3+L)*d)/2
  have ev : ∀ᶠ s in Scale.large q (params q j hq hj), C < log s.b :=
    (tendsto_log_atTop.comp Scale.tendsto_b_real).eventually (eventually_gt_atTop _)
  have both := (eventually_good K q _).and ev
  rw [Scale.large,eventually_comap] at both
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually both] with n hn late
  obtain ⟨s,hb,h⟩ := example_scale hp hq hj n hn
  obtain ⟨good,big⟩ := late s hb
  refine ⟨s,hb,h,good,fun u hu => ⟨by rw [h.1]; exact phase_inside s hu,fun g => ?_⟩⟩
  have b : (s.b:ℝ) / s.m ≤ 1 :=
    (div_le_one (by exact_mod_cast s.m_pos : 0 < (s.m:ℝ))).mpr (by exact_mod_cast s.b_le_m)
  have ref : log q / d + (3+L) < 2 * log s.b / d := by
    unfold C at big
    field_simp
    linarith only [big]
  exact lt_of_lt_of_le (by
    change log q / d + _ + L < 2 * log s.b / d - 2 * toll s
    linarith only [ref,b,toll_one s]) (good.value h.2.2 hu g⁻¹).1

def Whole (s : Scale q P) : Prop :=
  s.H.card = 1 ∧ s.H.carrier = Set.Icc 1 (1+1/(4*((s.b:ℝ)*s.X))) ∧
  ∀ (T : Band), T.carrier ⊆ Set.Icc (1/(s.b:ℝ)) (s.b:ℝ) →
    ∀ u ∈ s.H.carrier, ∀ v ∈ s.H.carrier, ∀ w : Nat.Primes → ℝ, (∀ p, 0 ≤ w p) →
      T.weight (u/s.X) w ≤ s.core.weight (v/s.X) w

theorem every_power (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hp : q.Prime) (hq : 1 ≤ log q) (hj : 100000 ≤ j) (hr : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
      ∃ (P : ScaleParams) (s : Scale q P), P.J = j ∧ P.c < δ ∧
        s.b = q^n ∧ Whole s ∧ ∀ d : ℕ, 0 < d → d ≤ 2 * Module.finrank ℚ K →
          ∀ w, Matches K s.b d w → Gap s d w R ∧ Reading K s d w := by
  filter_upwards [each K hp hq hj (2*(1+R)),
    (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually (low K j)]
    with n p late δ hd
  obtain ⟨s,big,peak⟩ := p
  obtain ⟨U,z,e,sm,b,m,_,core,card,carrier,h⟩ := shrink peak hd
  have x : z.X = s.X := by rw [z.X_eq,s.X_eq,b,m]
  have phase (u : ℝ) (hu : u ∈ z.H.carrier) : Phase s u := by
    rw [carrier] at hu
    rw [Phase,abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith only [hu.2]
  have equal : z.b = q^n := b.trans big
  have whole : Whole z := by
    refine ⟨card,by rw [carrier,b,x],fun T sub u hu v hv w hw => ?_⟩
    rw [b] at sub
    rw [x,core]
    exact peak.1.2.2.maximal hp T sub (phase u hu) (phase v hv) hw
  have je : U.J = j := e
  refine ⟨U,z,je,sm,equal,whole,fun d dp bound w ok => ?_⟩
  have upper := high hr h dp bound ok
  refine ⟨⟨upper,fun u hu => (le_add_of_nonneg_right hr).trans (upper u hu).le,?_⟩,?_⟩
  · rw [← equal] at late
    rw [z.m_eq,je]
    exact late q hp.one_lt d dp w ok z.H card z.regH.subset
  · intro u hu
    rw [b] at ok
    dsimp only
    unfold OrbArithmetic.Peak.toll
    rw [core,x,b,m]
    exact linear peak.2.1 peak.1 dp ok u (phase u hu)

#print axioms linear
#print axioms each
#print axioms every_power
end PrimeOrb.Separation
