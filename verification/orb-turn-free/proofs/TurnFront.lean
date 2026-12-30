import TurnSquare

/-!
# A fixed interval at the left endpoint of the dilation band

The length estimate follows OrbArithmetic.Points.length_lower in RateLength.
The choice of the first component is the one used in WindowTests, § left edge.
Here we use the unsmoothed sum and the full fixed width c. The second-moment
bound in the last two implications is a hypothesis.
-/
noncomputable section
namespace PrimeOrb.TurnFront
open Real Finset Filter MeasureTheory FieldTarget AggregateReceiver
open OrbArithmetic.Points
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnSquare
open scoped Classical Topology ENNReal
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)
local notation "K₀" => Discriminant23GaloisField

def First (i : ℝ × ℝ) : Prop :=
  i ∈ s.H.intervals ∧ ∀ j ∈ s.H.intervals, i.1 ≤ j.1

theorem length_lower : P.c^2 * log s.m ≤ s.H.logLength := by
  calc
    _ = (P.c*log s.m)*P.c := by ring
    _ ≤ (s.H.card:ℝ)*P.c := mul_le_mul_of_nonneg_right s.regH.le_card P.c_pos.le
    _ = ∑ _ ∈ s.H.intervals, P.c := by rw [Finset.sum_const,nsmul_eq_mul]; rfl
    _ ≤ _ := Finset.sum_le_sum s.regH.length

theorem first_exists : ∃ i, First s i := by
  have hm : 0 < log s.m := log_pos (by exact_mod_cast (show 1 < s.m from s.m_ge))
  have hc : (0:ℝ) < s.H.card := (mul_pos P.c_pos hm).trans_le s.regH.le_card
  have hn : 0 < s.H.intervals.card := by
    change 0 < s.H.card
    exact_mod_cast hc
  obtain ⟨i,hi,h⟩ := s.H.intervals.exists_min_image Prod.fst (Finset.card_pos.mp hn)
  exact ⟨i,hi,h⟩

theorem inside {i : ℝ × ℝ} (hi : i ∈ s.H.intervals) :
    Set.Ioc (log i.1) (log i.1 + P.c) ⊆ logs s.H := by
  have a := s.H.pos i hi
  have b := a.trans (s.H.lt i hi)
  intro y hy
  have e := s.regH.length i hi
  exact s.H.interval_subset hi ⟨((log_lt_iff_lt_exp a).mp hy.1).le,
    (le_log_iff_exp_le b).mp (by linarith only [hy.2,e])⟩

theorem left_endpoint {i : ℝ × ℝ} (fi : First s i) :
    log i.1 ≤ log s.b - P.c^2 * log s.m := by
  have bi := s.H.pos i fi.1
  have b : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
  have le : i.1 ≤ s.b :=
    (s.regH.subset (s.H.interval_subset fi.1 ⟨le_rfl,(s.H.lt i fi.1).le⟩)).2
  have nonneg : 0 ≤ log s.b - log i.1 := sub_nonneg.mpr (log_le_log bi le)
  have sub : logs s.H ⊆ Set.Icc (log i.1) (log s.b) := by
    intro y hy
    have mem : exp y ∈ s.H.carrier := hy
    obtain ⟨j,hj,h⟩ := s.H.mem_carrier.mp mem
    exact ⟨(log_le_iff_le_exp bi).mpr ((fi.2 j hj).trans h.1),
      (le_log_iff_exp_le b).mpr (s.regH.subset mem).2⟩
  have v := measure_mono (μ := volume) sub
  rw [volume_logs,Real.volume_Icc,ENNReal.ofReal_le_ofReal_iff nonneg] at v
  linarith only [v,length_lower s]

def threshold (c : ℝ) (b m : ℕ) :=
  36*c^2*(b:ℝ)^100*exp (c^2*log m-c)

theorem allowance {i : ℝ × ℝ} (fi : First s i) :
    threshold P.c s.b s.m ≤
      36*(log i.1+P.c-log i.1)^2*(s.b:ℝ)^101/exp (log i.1+P.c) := by
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have h : exp (P.c^2 * log s.m-P.c) * exp (log i.1+P.c) ≤ s.b := by
    rw [← exp_add,← le_log_iff_exp_le b]
    linarith only [left_endpoint s fi]
  rw [le_div_iff₀ (exp_pos _),threshold,mul_assoc (36*P.c^2*(s.b:ℝ)^100),
    show log i.1+P.c-log i.1 = P.c by ring]
  convert mul_le_mul_of_nonneg_left h (show 0 ≤ 36*P.c^2*(s.b:ℝ)^100 by positivity) using 1
  ring

theorem front_dip {i : ℝ × ℝ} (fi : First s i)
    (small : energy s (log i.1) (log i.1+P.c) ≤ threshold P.c s.b s.m) :
    ∃ y ∈ Set.Ioo (log i.1) (log i.1+P.c),
      Paper.turnMass s (exp y) < log q + 6*(s.b:ℝ)/s.m :=
  scaled_dip s (lt_add_of_pos_right _ P.c_pos) (inside s fi.1)
    (small.trans (allowance s fi))

theorem no_excess {i : ℝ × ℝ} (fi : First s i)
    (small : energy s (log i.1) (log i.1+P.c) ≤ threshold P.c s.b s.m) :
    ¬ BandExcess s.b s.m q s.H s.core 6 (derivedAverage K₀) := by
  obtain ⟨y,hy,low⟩ := front_dip s fi small
  have mem : exp y ∈ s.H.carrier := inside s fi.1 ⟨hy.1,hy.2.le⟩
  rw [Paper.turn_band _ _ mem,mul_div_assoc] at low
  intro bad
  have contra := bad _ mem
  rw [show Xval s.b s.m = s.X from rfl] at contra
  norm_num at contra
  linarith only [low,contra]

theorem aggregate (q : ℕ) (hq : 1 < q)
    (small : ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P, ∃ i, First s i ∧
      energy s (log i.1) (log i.1+P.c) ≤ threshold P.c s.b s.m) :
    AggregateNoExcess K₀ := by
  unfold AggregateNoExcess
  rw [discriminant23_galois_field_finrank]
  refine ⟨q,hq,fun P => ?_⟩
  filter_upwards [small P] with s hs
  obtain ⟨i,fi,h⟩ := hs
  exact no_excess s fi h

/-- An exponent 100 + o(1) suffices. The little-o is taken separately
for each fixed pair (J,c), after q has been chosen. -/
theorem subpower (q : ℕ) (hq : 1 < q)
    (bound : ∀ P : ScaleParams, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ s in Scale.large q P, ∃ i, First s i ∧
        energy s (log i.1) (log i.1+P.c) ≤ (s.b:ℝ)^100*exp (ε*log s.b)) :
    AggregateNoExcess K₀ := by
  apply aggregate q hq
  intro P
  let ε : ℝ := P.c^2*P.J/2
  have hc := P.c_pos
  have hj : 0 < P.J := lt_of_lt_of_le (by decide) P.J_large
  have ep : 0 < ε := by unfold ε; positivity
  have et : Tendsto (fun s : Scale q P => ε * log s.b) (Scale.large q P) atTop :=
    (tendsto_log_atTop.comp Scale.tendsto_b_real).const_mul_atTop ep
  filter_upwards [bound P ε ep,et.eventually (eventually_ge_atTop
    (P.c - log (36*P.c^2)))] with s hb hs
  obtain ⟨i,fi,hi⟩ := hb
  refine ⟨i,fi,hi.trans ?_⟩
  have eq : P.c^2 * log s.m = 2 * (ε * log s.b) := by
    rw [s.m_eq,Nat.cast_pow,log_pow]
    unfold ε
    ring
  have le : exp (ε * log s.b) ≤ (36*P.c^2) * exp (P.c^2*log s.m-P.c) := by
    calc
      _ ≤ exp (log (36*P.c^2) + (P.c^2*log s.m-P.c)) := by
        apply exp_le_exp.mpr
        linarith only [hs,eq]
      _ = _ := by rw [exp_add,exp_log (by positivity)]
  rw [threshold,mul_comm (36*P.c^2) ((s.b:ℝ)^100),mul_assoc]
  exact mul_le_mul_of_nonneg_left le (by positivity)

end PrimeOrb.TurnFront
end

#print axioms PrimeOrb.TurnFront.length_lower
#print axioms PrimeOrb.TurnFront.first_exists
#print axioms PrimeOrb.TurnFront.inside
#print axioms PrimeOrb.TurnFront.left_endpoint
#print axioms PrimeOrb.TurnFront.allowance
#print axioms PrimeOrb.TurnFront.front_dip
#print axioms PrimeOrb.TurnFront.no_excess
#print axioms PrimeOrb.TurnFront.aggregate
#print axioms PrimeOrb.TurnFront.subpower
