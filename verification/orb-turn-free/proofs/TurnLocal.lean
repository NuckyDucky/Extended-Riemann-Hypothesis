import TurnMean

/-!
# A signed integral criterion for arbitrary thresholds

The argument at a boundary uses the closed-band observation of
DOTS.Localized.near_weight and the interval construction of
DOTS.Localized.inside_window in DotsLocalReverse29. We apply them to
the exact half-open prime slices in PrimeOrb.TurnMean.signed_identity.
-/

noncomputable section
namespace PrimeOrb.TurnLocal
open Filter Real Finset MeasureTheory FieldTarget AggregateReceiver
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic OrbArithmetic.Peak OrbArithmetic.Points OrbArithmetic.Sharp
open PrimeOrb.TurnMean
open scoped Classical Topology ENNReal
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
variable {q : ℕ} {P : ScaleParams} (s : Scale q P)
local notation "K₀" => Discriminant23GaloisField

/-- A prime absent at the centre stays absent locally. A prime present
there cannot increase its contribution. -/
theorem local_upper (a : ℝ) :
    ∀ᶠ y in 𝓝 a, s.core.weight (exp y/s.X) turn ≤ s.core.weight (exp a/s.X) turn := by
  let l := a - log s.X - 1
  let U := upTo (log s.b-l)
  let I (p : Nat.Primes) := translate (logs s.core) (loc p)
  let f (p : Nat.Primes) (y : ℝ) := (I p).indicator (fun _ => turn p) (y-log s.X)
  have allp : ∀ᶠ y in 𝓝 a, ∀ p ∈ U, f p y ≤ f p a := by
    apply (Filter.eventually_all_finset _).mpr
    intro p _
    by_cases ha : a-log s.X ∈ I p
    · filter_upwards with y
      unfold f
      rw [Set.indicator_of_mem ha]
      by_cases hy : y-log s.X ∈ I p
      · rw [Set.indicator_of_mem hy]
      rw [Set.indicator_of_notMem hy]
      exact positive_turn p
    have hc : IsClosed (I p) :=
      (s.core.isCompact.isClosed.preimage continuous_exp).preimage
        (continuous_id.add continuous_const)
    have mem : ∀ᶠ y in 𝓝 a, y-log s.X ∈ (I p)ᶜ :=
      (continuousAt_id.sub_const (log s.X)).eventually (hc.isOpen_compl.eventually_mem ha)
    filter_upwards [mem] with y hy
    unfold f
    rw [Set.indicator_of_notMem ha,Set.indicator_of_notMem (show y-log s.X ∉ I p from hy)]
  have low : ∀ᶠ y in 𝓝 a, l ≤ y-log s.X := by
    filter_upwards [Ioi_mem_nhds (show a-1 < a by linarith)] with y hy
    change a-1 < y at hy
    dsimp [l]
    linarith
  have eq (z : ℝ) (hz : l ≤ z-log s.X) :
      ∑ p ∈ U, f p z = s.core.weight (exp z/s.X) turn := by
    have h := read_forward (s.regL.core_subset.trans s.regL.subset) turn hz
    rw [exp_sub,exp_log s.X_pos] at h
    exact h
  filter_upwards [allp,low] with y hy hl
  rw [← eq y hl,← eq a (by unfold l; linarith)]
  exact Finset.sum_le_sum hy

lemma transport {y : ℝ} (hy : y ∈ logs s.H) :
    Paper.turnMass s (exp y) = s.core.weight (exp y/s.X) turn := by
  rw [Paper.turn_band s _ hy,Band.weight,Band.weight,Finset.mul_sum]
  rfl

theorem small_interval {a δ : ℝ} (ha : a ∈ logs s.H) (hd : 0 < δ) :
    ∃ l r : ℝ, l < r ∧ r-l < δ ∧ Set.Icc l r ⊆ logs s.H ∧
      ∀ y ∈ Set.Icc l r, Paper.turnMass s (exp y) ≤ Paper.turnMass s (exp a) := by
  obtain ⟨ε,he,close⟩ := Metric.eventually_nhds_iff_ball.mp (local_upper s a)
  obtain ⟨i,hi,lo,up⟩ := s.H.mem_carrier.mp ha
  have ip := s.H.pos i hi
  have jp := ip.trans (s.H.lt i hi)
  have al := (log_le_iff_le_exp ip).mpr lo
  have ar := (le_log_iff_exp_le jp).mpr up
  have lt := log_lt_log ip (s.H.lt i hi)
  let d := min (ε/2) (δ/3)
  have dp : 0 < d := lt_min (by linarith) (by linarith)
  have de : d ≤ ε/2 := min_le_left _ _
  have dd : d ≤ δ/3 := min_le_right _ _
  let l := max (log i.1) (a-d)
  let r := min (log i.2) (a+d)
  have lr : l < r := max_lt (lt_min lt (by linarith)) (lt_min (by linarith) (by linarith))
  have dl : a-d ≤ l := le_max_right _ _
  have dr : r ≤ a+d := min_le_right _ _
  have sub : Set.Icc l r ⊆ logs s.H := by
    intro y hy
    exact s.H.interval_subset hi
      ⟨(log_le_iff_le_exp ip).mp ((le_max_left _ _).trans hy.1),
        (le_log_iff_exp_le jp).mp (hy.2.trans (min_le_left _ _))⟩
  refine ⟨l,r,lr,by linarith,sub,fun y hy => ?_⟩
  rw [transport s (sub hy),transport s ha]
  apply close
  rw [Metric.mem_ball, Real.dist_eq,abs_lt]
  constructor <;> linarith only [hy.1,hy.2,dl,dr,de,he]

def Test (A l r : ℝ) : Prop :=
  l < r ∧ Set.Icc l r ⊆ logs s.H ∧ discrepancy s l r < (r-l)*(A-s.core.logLength)

/-- The width can be bounded above by any prescribed positive number.
There is no uniform lower bound on the width here. -/
theorem signed_iff (A : ℝ) {δ : ℝ} (hd : 0 < δ) :
    (∃ u ∈ s.H.carrier, Paper.turnMass s u < A) ↔
      ∃ l r : ℝ, r-l < δ ∧ Test s A l r := by
  constructor
  · rintro ⟨u,hu,h⟩
    have e := exp_log (s.H.pos_of_mem hu)
    have ha : log u ∈ logs s.H := by
      change exp (log u) ∈ s.H.carrier
      rwa [e]
    obtain ⟨l,r,lr,short,sub,ub⟩ := small_interval s ha hd
    refine ⟨l,r,short,lr,sub,?_⟩
    have sm : Set.Ioc l r ⊆ logs s.H := Set.Ioc_subset_Icc_self.trans sub
    have le := setIntegral_mono_on (area_eq s lr.le sm).1
      (integrableOn_const (C := Paper.turnMass s (exp (log u)))
        (by simp : volume (Set.Ioc l r) ≠ ⊤))
      measurableSet_Ioc (fun y hy => ub y (Set.Ioc_subset_Icc_self hy))
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le lr.le,e] at le
    rw [signed_identity s lr.le sm]
    linarith only [le,mul_lt_mul_of_pos_left h (sub_pos.mpr lr)]
  · rintro ⟨l,r,_,lr,sub,lt⟩
    obtain ⟨y,hy,h⟩ := signed_dip s lr (Set.Ioc_subset_Icc_self.trans sub) lt
    exact ⟨exp y,sub ⟨hy.1.le,hy.2.le⟩,h⟩

theorem aggregate_iff {δ : ℝ} (hd : 0 < δ) :
    AggregateNoExcess K₀ ↔ ∃ q : ℕ, 1 < q ∧ ∀ P : ScaleParams,
      ∀ᶠ s in Scale.large q P, ∃ l r : ℝ,
        r-l < δ ∧ Test s (log q + 6*(s.b:ℝ)/s.m) l r := by
  unfold AggregateNoExcess
  rw [discriminant23_galois_field_finrank]
  refine exists_congr fun q => and_congr_right fun _ => forall_congr' fun P => ?_
  apply Filter.eventually_congr
  filter_upwards with s
  rw [← signed_iff s _ hd]
  unfold BandExcess
  push Not
  refine exists_congr fun u => and_congr_right fun hu => ?_
  rw [show Xval s.b s.m = s.X from rfl,Paper.turn_band _ _ hu,mul_div_assoc]
  norm_num
  constructor <;> intro hi <;> linarith

end PrimeOrb.TurnLocal
end

#print axioms PrimeOrb.TurnLocal.local_upper
#print axioms PrimeOrb.TurnLocal.small_interval
#print axioms PrimeOrb.TurnLocal.signed_iff
#print axioms PrimeOrb.TurnLocal.aggregate_iff
