import OrbAllBases
import MovingBand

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

def Gap (s : Scale q P) (d : ℕ) (w : Nat.Primes → ℝ) (R : ℝ) : Prop :=
  (∀ u ∈ s.H.carrier, log q / d + s.b / (s.m:ℝ) + R < s.core.weight (u/s.X) w) ∧
  BandExcess s.b s.m q s.H s.core d w ∧ ¬ Smoothed s.b s.m q s.H d w

def Matches (K : Type) [Field K] [NumberField K] (b d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (g : ι → Gal(K/ℚ)) (a : ι → ℝ),
    (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
    ∀ p : Nat.Primes, b ≤ p.val → w p = ((Module.finrank ℚ K:ℝ) / d) *
      OrbArithmetic.Common.blend g a p

omit [IsGalois ℚ K] in
theorem height (h : Strong K s R) (g : ι → Gal(K/ℚ)) (a : ι → ℝ)
    (pos : ∀ i, 0 ≤ a i) (one : ∑ i, a i = 1) (u : ℝ) (hu : u ∈ s.H.carrier) :
    log q / Module.finrank ℚ K + s.b / (s.m:ℝ) + R <
      s.core.weight (u/s.X) (OrbArithmetic.Common.blend g a) := by
  have step (i : ι) := h u hu (g i)⁻¹
  simp only [inv_inv] at step
  obtain ⟨i,hi⟩ : ∃ i, 0 < a i := by
    by_contra! no
    have hzero := sum_nonpos (s := univ) (fun k _ => no k)
    linarith only [one,hzero]
  rw [read_blend]
  let T := log q / Module.finrank ℚ K + s.b / (s.m:ℝ) + R
  calc
    _ = ∑ i, a i * T := by rw [← sum_mul,one,one_mul]
    _ < _ := sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (step k).le (pos k))
      ⟨i,mem_univ i,mul_lt_mul_of_pos_left (step i) hi⟩

omit [IsGalois ℚ K] in
theorem high (hr : 0 ≤ R) (h : Strong K s (2*(1+R))) (hd : 0 < d)
    (bound : d ≤ 2 * Module.finrank ℚ K) (ok : Matches K s.b d w)
    (u : ℝ) (hu : u ∈ s.H.carrier) :
    log q / d + s.b / (s.m:ℝ) + R < s.core.weight (u/s.X) w := by
  obtain ⟨ι,inst,g,a,pos,one,same⟩ := ok
  let D := (Module.finrank ℚ K:ℝ)/d
  have kp : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have Dp : 0 < D := div_pos kp dp
  have lo : 1 ≤ 2*D := by
    unfold D
    rw [← mul_div_assoc,le_div_iff₀ dp,one_mul]
    exact_mod_cast bound
  have match_core : s.core.weight (u/s.X) w =
      D * s.core.weight (u/s.X) (OrbArithmetic.Common.blend g a) := by
    rw [Band.weight,Band.weight,mul_sum]
    exact sum_congr rfl fun p hp => same p (s.b_le_m.trans (Pullback.escape hu hp))
  rw [match_core]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (height h g a pos one u hu) Dp)
  have base : D * (log q / Module.finrank ℚ K) = log q / d := by unfold D; field_simp
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have tiny : s.b / (s.m:ℝ) ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast s.b_le_m)
  have charge : 1+R ≤ D * (2*(1+R)) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (by linarith) (by rw [mul_comm];exact lo)
  rw [mul_add,mul_add,base]
  linarith only [charge,tiny,show 0 ≤ D * (s.b/(s.m:ℝ)) by positivity]

theorem low (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (J : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ q : ℕ, 1 < q → ∀ d : ℕ, 0 < d →
      ∀ w : Nat.Primes → ℝ, Matches K b d w →
      ∀ H : Band, H.card = 1 → H.carrier ⊆ Set.Icc (1/(b:ℝ)) b →
        ¬Smoothed b (b^J) q H d w := by
  filter_upwards [convex K J,eventually_gt_atTop 1,
    eventually_ge_atTop (Module.finrank ℚ K)] with b cap hb big q hq d hd w ok H oneH sub
  obtain ⟨ι,inst,g,a,pos,one,same⟩ := ok
  let D := (Module.finrank ℚ K:ℝ)/d
  have hp : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have dp' : 0 < D := div_pos hp dp
  have db : D ≤ b :=
    (div_le_self hp.le (by exact_mod_cast hd : (1:ℝ) ≤ d)).trans (by exact_mod_cast big)
  rintro ⟨W,nn,lip,per,hit⟩
  have non : 0 < H.intervals.card := by change 0 < H.card; omega
  obtain ⟨i,hi⟩ := card_pos.mp non
  have mem := H.interval_subset hi (Set.left_mem_Icc.mpr (H.lt i hi).le)
  have test := make nn lip per
  have hm : 0 < b^J := by positivity
  have main : (∑' p, w p * part b (b^J) i.1 W p) ≤ log q/d + (b:ℝ)/(b^J:ℕ) := by
    rw [LipschitzTest.finite hb hm (sub mem)]
    calc
      _ = D * ∑ p ∈ frame b (b^J), OrbArithmetic.Common.blend g a p * part b (b^J) i.1 W p := by
        rw [mul_sum]
        refine sum_congr rfl fun p he => ?_
        rw [same p (past hb hm p he),mul_assoc]
      _ ≤ D * (log q/Module.finrank ℚ K + slack b (b^J)) :=
        mul_le_mul_of_nonneg_left (cap _ (log_pos (by exact_mod_cast hq : (1:ℝ) < q))
          W test i.1 ι g a pos one) dp'.le
      _ ≤ _ := by
        have eq : D * (log q/Module.finrank ℚ K) = log q/d := by unfold D; field_simp
        rw [mul_add,eq]
        exact add_le_add le_rfl (allowance hb hm db)
  have e := (hit i.1 mem).trans main
  have z : 0 < (b:ℝ)/((b^J:ℕ):ℝ) := by positivity
  linarith only [z,e]

theorem simultaneous (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hp : q.Prime) (hq : 1 ≤ log q) (hj : 100000 ≤ j)
    (B : ℕ) (hr : 0 ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : ScaleParams) (s : Scale q P), P.J = j ∧ P.c < δ ∧
      B ≤ s.b ∧ s.H.card = 1 ∧ ∀ d : ℕ, 0 < d → d ≤ 2 * Module.finrank ℚ K →
        ∀ w : Nat.Primes → ℝ, Matches K s.b d w → Gap s d w R := by
  obtain ⟨N,late⟩ := eventually_atTop.1 (low K j)
  obtain ⟨P,s,e,sm,big,card,h,_⟩ :=
    OrbArithmetic.Moving.large K hp hq hj (max B N) (2*(1+R)) hδ
  refine ⟨P,s,e,sm,(le_max_left _ _).trans big,card,fun d hd bound w ok => ?_⟩
  have high' := high hr h hd bound ok
  refine ⟨high',fun u hu => (le_add_of_nonneg_right hr).trans (high' u hu).le,?_⟩
  rw [s.m_eq,e]
  exact late s.b ((le_max_right _ _).trans big) q hp.one_lt d hd w ok s.H card s.regH.subset

#print axioms height
#print axioms high
#print axioms low
#print axioms simultaneous
end PrimeOrb.Separation
