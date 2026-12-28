import OrbWindow

/-! ## Finite three-stage estimate for a short cluster

Here t can be much smaller than the historical square root of log m.
The allowance for pre-existing low signals remains independent of t.
-/
noncomputable section
namespace OrbArithmetic.Windows
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open Filter Real Topology NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High FieldTarget.AxisGrowth
open FieldTarget.OrbitSchedule (tail_charge)
variable {q d : ℕ} {P : ScaleParams} {wa wb : Nat.Primes → ℝ}

def PriceBand (s : Scale q P) (d : ℕ) (wa wb : Nat.Primes → ℝ) (C δ : ℝ) : Prop :=
  ∀ {cost : Hist → ℝ}, Step s wa wb (height s d C) cost →
    ∃ (hist : Hist) (B : Band), B.logLength = (radius P).inner * (s.m:ℝ)^2 ∧
      (∀ t ∈ B.carrier, ∃ b ∈ hist.flatten, t ∈ b.halfCore (radius P)) ∧
      cost hist ≤ cost [] + δ

def firstCount (P : ScaleParams) (d : ℕ) (E : ℝ) := (E+4)*d/(radius P).inner
def secondCount (P : ScaleParams) (d : ℕ) (E : ℝ) := (E+8)*d/(radius P).inner

lemma counts (P : ScaleParams) {E : ℝ} (hd : 0 < d) (he : 0 ≤ E) :
    0 < firstCount P d E ∧ 0 < secondCount P d E := by
  have hr := (radius P).inner_pos
  unfold firstCount secondCount
  constructor <;> positivity

theorem grow_local (s : Scale q P) (hd : 0 < d)
    (ha : Base s d wa) (hb : Density d wb) {C E t W : ℝ}
    (he : 0 ≤ E) (ht : 1 ≤ t) (hu : t ≤ log s.m) (hw : 0 ≤ W)
    (hh : C * √(log s.m) ≤ E*t)
    (hcl : Cluster s d wa ((E+2*(W+1))*t) (W*t) (firstCount P d E*t)) :
    PriceBand s d wa wb C
      (1/(s.b:ℝ)^39 +
       (8*(firstCount P d E+1) + 9*(secondCount P d E+1))*(log s.m * exp (-t)) +
       9/s.m) := by
  intro cost hs
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hl : 1 ≤ log s.m := ht.trans hu
  have ht' := zero_lt_one.trans_le ht
  have hl' := ht'.trans_le hu
  have hr := (radius P).inner_pos
  obtain ⟨hA,hB⟩ := counts P hd he
  let A := firstCount P d E
  let B := secondCount P d E
  obtain ⟨cap,h1,Z1,cap1,p1,count1,c1⟩ := seed_local s hs hcl
    (show 2 ≤ 2*(W+1)*t by nlinarith only [ht,mul_nonneg hw ht'.le])
    (by linarith only [hh])
  have middle : C * √(log s.m) + 2*t + 2 ≤ (radius P).inner * Z1.card / d := by
    calc
      _ ≤ (E+4)*t := by linarith only [hh,ht]
      _ = (radius P).inner * (firstCount P d E * t) / d := by unfold firstCount; field_simp
      _ ≤ _ := by gcongr
  obtain ⟨h2,Z2,p2,count2,c2⟩ := (regular s p1 cap1 ha hb hs Stage.first_canBack
    (by linarith only [ht] : 2 ≤ 2*t) middle).pool (radius P) cap ⌈B*log s.m⌉₊
  have last : C * √(log s.m) + 6*log s.m + 2 ≤ (radius P).inner * Z2.card / d := by
    rw [count2]
    calc
      _ ≤ (E+8)*log s.m := by
        linarith only [hl,hh,mul_le_mul_of_nonneg_left hu he]
      _ = (radius P).inner * (B * log s.m) / d := by unfold B secondCount; field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  obtain ⟨h3,Z3,p3,count3,c3⟩ := (regular s p2 cap1 ha hb hs Stage.second_canBack
    (by linarith only [hl] : 2 ≤ 6*log s.m) last).pool (radius P) cap (s.m^2)
  obtain ⟨B₃,hband,back⟩ := last_band p3
  rw [count3,Nat.cast_pow] at hband
  refine ⟨h3,B₃,hband,back,?_⟩
  have ht3 := tail_charge 1 hm
  norm_num at ht3
  rw [Nat.cast_pow,ht3] at c3
  rw [show W*t - 2*(W+1)*t/2 = -t by ring] at c1
  rw [show -(2*t)/2 = -t by ring] at c2
  have lim1 : (⌈A*t⌉₊:ℝ) ≤ (A+1)*log s.m := by
    change 0 < A at hA
    linarith only [Nat.ceil_lt_add_one (mul_pos hA ht').le,
      mul_le_mul_of_nonneg_left hu hA.le, hl]
  have lim2 : (⌈B*log s.m⌉₊:ℝ) ≤ (B+1)*log s.m := by
    change 0 < B at hB
    linarith only [Nat.ceil_lt_add_one (mul_pos hB hl').le,hl]
  unfold A at lim1
  unfold B at lim2 c2
  linarith only [c1,c2,c3,mul_le_mul_of_nonneg_right lim1 (exp_pos (-t)).le,
    mul_le_mul_of_nonneg_right lim2 (exp_pos (-t)).le]

#print axioms grow_local
end OrbArithmetic.Windows
