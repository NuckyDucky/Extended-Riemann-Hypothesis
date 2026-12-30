import TurnClass
import PrimeHornOutsideIn

/-! The signed volume calculation of OrbVolumePrice and its exact core application. -/
noncomputable section
namespace PrimeOrb.Paper
open Filter Real Finset NumberField MeasureTheory FieldTarget FieldTarget.PrimePairs
open AggregateReceiver PrimeHorn SuperZetaResearch.Discriminant23SplitMass
open SuperZetaResearch.LiuComparison DyadicPrimeWindow
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Topology Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 7600
set_option linter.concreteInstances false
local notation "K₀" => Discriminant23GaloisField
variable {q : ℕ} {P : ScaleParams}

def cellEnd (k : ℕ) := log (k : ℝ)
def cellFactor (k : ℕ) :=
  2 * (exp (-(1/2 : ℝ) * cellEnd k) - exp (-(1/2 : ℝ) * cellEnd (k+1)))
def cellNet (k : ℕ) :=
  (posBlock (cellEnd k) (cellEnd (k+1)) - negBlock (cellEnd k) (cellEnd (k+1))) /
    cellFactor k
def shellScore (k : ℕ) :=
  (∑ n ∈ range (k+1), discriminant23PrimeLogWeight n) -
  ∑ n ∈ range (k/2+1), discriminant23PrimeLogWeight n

lemma cellEnd_lt {k : ℕ} (hk : 0 < k) : cellEnd k < cellEnd (k+1) :=
  Real.log_lt_log (by positivity) (by exact_mod_cast Nat.lt_succ_self k)

theorem cellFactor_pos {k : ℕ} (hk : 0 < k) : 0 < cellFactor k := by
  refine mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_exp.mpr ?_))
  exact mul_lt_mul_of_neg_left (cellEnd_lt hk) (by norm_num)

lemma on_cell {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : u ∈ Set.Ioc (cellEnd k) (cellEnd (k+1))) :
    exactTraceReading u = shellScore k * exp (-(1/2 : ℝ)*u) := by
  have lo : (k : ℝ) < exp u := (log_lt_iff_lt_exp (by positivity)).mp hu.1
  have hi : exp u ≤ ((k+1 : ℕ) : ℝ) := (le_log_iff_exp_le (by positivity)).mp hu.2
  have ce : ⌈exp u⌉₊ = k+1 := le_antisymm (Nat.ceil_le.mpr hi)
    (Nat.succ_le_iff.mpr (Nat.lt_ceil.mpr lo))
  rw [exactTraceReading_eq,logWindow,dyadicWindow_eq_prefix_difference _ (exp_pos u)]
  simp only [ce,Nat.add_sub_cancel,shellScore]

private lemma on_cell_volume {k : ℕ} (hk : 0 < k) {g : ℝ → ℝ} (hg : Measurable g)
    (side value : ℝ)
    (he : ∀ u ∈ Set.Ioc (cellEnd k) (cellEnd (k+1)), g u = value * exp (-(1/2 : ℝ)*u)) :
    signedDiskVolume side g (cellEnd k) (cellEnd (k+1)) = max value 0 * cellFactor k := by
  calc
    _ = signedDiskVolume side (fun u => value * exp (-(1/2 : ℝ)*u))
        (cellEnd k) (cellEnd (k+1)) := by
      rw [signed_disk_volume_eq hg,signed_disk_volume_eq (by fun_prop)]
      simp only [integral_Icc_eq_integral_Ioc]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      exact congrArg (fun v : ℝ => max v 0) (he u hu)
    _ = _ := by rw [signed_volume_exp_cell side value (cellEnd_lt hk).le,cellFactor]; ring

theorem cellVolumes {k : ℕ} (hk : 0 < k) :
    posBlock (cellEnd k) (cellEnd (k+1)) = max (shellScore k) 0 * cellFactor k ∧
    negBlock (cellEnd k) (cellEnd (k+1)) = max (-shellScore k) 0 * cellFactor k := by
  constructor
  · exact on_cell_volume hk sextic_reading_measurable 1 _ fun _ hu => on_cell hk hu
  · exact on_cell_volume hk sextic_reading_measurable.neg (-1) _ fun u hu => by
      change -exactTraceReading u = -shellScore k * _
      rw [on_cell hk hu, neg_mul (shellScore k)]

theorem cellNet_eq {k : ℕ} (hk : 0 < k) : cellNet k = shellScore k := by
  obtain ⟨a,b⟩ := cellVolumes hk
  rw [cellNet,a,b,div_eq_iff (cellFactor_pos hk).ne',← sub_mul]
  have hm : max (shellScore k) 0 - max (-shellScore k) 0 = shellScore k := by
    rcases le_total 0 (shellScore k) with h | h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  rw [hm]

theorem cellJump (p : Nat.Primes) :
    cellNet p.val - cellNet (p.val-1) = discriminant23PrimeLogWeight p.val := by
  have h := p.property.two_le
  rw [cellNet_eq p.property.pos,cellNet_eq (by omega),shellScore,shellScore,
    Nat.sub_add_cancel (by omega : 1 ≤ p.val),sum_range_succ]
  rcases p.property.eq_two_or_odd with h2|hodd
  · have one : discriminant23PrimeLogWeight 1 = 0 := by
      rw [← signedPrimeCoefficient_mul_log (fun _ hp => chooseSexticPlaces hp)]
      simp
    rw [h2]
    norm_num [sum_range_succ,one]
  · have hhalf : p.val/2 = (p.val-1)/2 := by omega
    rw [hhalf]
    ring

theorem cellMark (p : Nat.Primes) (hp : p.val ≠ 23) :
    cellNet p.val - cellNet (p.val-1) = ((Swap29.N (label p) : ℝ) - 2) * log p.val := by
  rw [cellJump,← signedPrimeCoefficient_mul_log (fun _ hk => chooseSexticPlaces hk),
    signed_prime _ _ hp,defect_eq]
  ring

attribute [local instance 3000] instDecidableEqFin

theorem turnPositive (t : ClassRows.Tag) :
    3 * max ((Swap29.N (representative t) : ℝ) - 2) 0 =
      (Swap29.N ((representative t)^2) : ℝ) := by
  rw [(Swap29.squareTurn _).1,rep_rows]
  fin_cases t
  · change 3 * max (((0 : ℤ) : ℝ) - 2) 0 = ((0 * (0 - 2) : ℤ) : ℝ)
    norm_num
  · change 3 * max (((2 : ℤ) : ℝ) - 2) 0 = ((2 * (2 - 2) : ℤ) : ℝ)
    norm_num
  · change 3 * max (((3 : ℤ) : ℝ) - 2) 0 = ((3 * (3 - 2) : ℤ) : ℝ)
    norm_num

def volumeWeight (k : ℕ) : ℝ :=
  ((k : ℝ)-1) / k^2 * (3 * max (cellNet k - cellNet (k-1)) 0)

theorem volumeWeight_eq (p : Nat.Primes) (hp : p.val ≠ 23) :
    volumeWeight p.val = dLog p * (Swap29.N ((label p)^2) : ℝ) := by
  have h := log_nonneg (show 1 ≤ (p.val : ℝ) by exact_mod_cast p.property.one_lt.le)
  have e := max_mul_of_nonneg ((Swap29.N (label p) : ℝ) - 2) 0 h
  rw [zero_mul] at e
  rw [volumeWeight,cellMark p hp,← e,← mul_assoc (3:ℝ),label,turnPositive,dLog]
  ring

def volumeMass (s : Scale q P) (u : ℝ) : ℝ :=
  ∑ p ∈ s.core.primes (u/s.X), volumeWeight p.val

theorem volumeMass_eq (s : Scale q P) (u : ℝ) (hu : u ∈ s.H.carrier) :
    volumeMass s u = turnMass s u := by
  exact sum_congr rfl fun p hp => volumeWeight_eq p (not_ramified hu hp)

def volumeSpikes (s : Scale q P) (F : ℝ) : Set ℝ :=
  {y | exp y ∈ s.H.carrier ∧ log q + 6 * F / s.m ≤ volumeMass s (exp y)}

theorem volumeSpikes_eq (s : Scale q P) (F : ℝ) : volumeSpikes s F = badLogs s F := by
  ext y
  change (_ ∧ _ ≤ _) ↔ (_ ∧ _ ≤ _)
  constructor
  · rintro ⟨mem,hi⟩
    exact ⟨mem,by rwa [← volumeMass_eq _ _ mem]⟩
  · rintro ⟨mem,hi⟩
    exact ⟨mem,by rwa [volumeMass_eq _ _ mem]⟩

end PrimeOrb.Paper
end
#print axioms PrimeOrb.Paper.cellFactor_pos
#print axioms PrimeOrb.Paper.cellVolumes
#print axioms PrimeOrb.Paper.cellNet_eq
#print axioms PrimeOrb.Paper.cellJump
#print axioms PrimeOrb.Paper.cellMark
#print axioms PrimeOrb.Paper.turnPositive
#print axioms PrimeOrb.Paper.volumeWeight_eq
#print axioms PrimeOrb.Paper.volumeMass_eq
#print axioms PrimeOrb.Paper.volumeSpikes_eq
