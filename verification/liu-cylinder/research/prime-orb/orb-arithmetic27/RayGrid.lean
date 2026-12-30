import RayScale
import RaySandwich

/-! ## The mesh fits the finite exponential moment bound -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField OrbArithmetic.Points Round
namespace Late
variable {h T : ℝ} (s : Late h T)
include s

lemma span_bounds : (span h T:ℝ) * h ≤ 16*log T ∧ 14*log T+h ≤ (span h T:ℝ)*h := by
  have e := s.log0
  have y := s.sh
  let r := 16*log T/h
  have a : (span h T:ℝ) ≤ r := Nat.floor_le (by positivity)
  have b : r < (span h T:ℝ)+1 := Nat.lt_floor_add_one _
  have upper := (le_div_iff₀ y).mp a
  have low := (div_lt_iff₀ y).mp b
  constructor <;> linarith only [upper,low,s.hl]

lemma avail (k : ℤ) (lo : -(radius T+h) ≤ k*h) (hi : k*h ≤ radius T) :
    k ∈ lifts h T := by
  have hl := s.span_bounds.2
  unfold radius at lo hi
  have a : -((span h T):ℝ) ≤ k := le_of_mul_le_mul_right (by linarith only [hl,lo]) s.sh
  have b : (k:ℝ) ≤ span h T := le_of_mul_le_mul_right (by linarith only [hl,hi,s.hh]) s.sh
  apply Finset.mem_Icc.mpr
  exact_mod_cast And.intro a b

lemma pool (k : ℤ) (hk : k ∈ lifts h T) :
    -(18*log T) ≤ k*h ∧ k*h+h ≤ 18*log T := by
  obtain ⟨l,r⟩ := Finset.mem_Icc.mp hk
  have a : -((span h T):ℝ) ≤ k := by exact_mod_cast l
  have b : (k:ℝ) ≤ span h T := by exact_mod_cast r
  have u := mul_le_mul_of_nonneg_right a s.sh.le
  have v := mul_le_mul_of_nonneg_right b s.sh.le
  constructor <;> linarith only [u,v,s.span_bounds.1,s.hl,s.hh]

lemma many : (lifts h T).Nonempty := by
  refine ⟨0,s.avail 0 ?_ ?_⟩ <;> unfold radius <;> push_cast <;> linarith [s.hh,s.log0]

lemma number : ((lifts h T).card:ℝ) ≤ T^2 := by
  have le := le_mul_of_one_le_right (Nat.cast_nonneg (span h T)) s.hh
  have ct : (lifts h T).card = 2*span h T + 1 := by
    rw [lifts,Int.card_Icc]
    omega
  rw [ct]
  push_cast
  nlinarith only [le,s.span_bounds.1,s.wide,s.ht]

lemma cell_counts : exp T*T^24 ≤ (cells T:ℝ) ∧ (cells T:ℝ) ≤ exp T*T^25 := by
  have t := s.st
  have ub : (cells T:ℝ) < exp T*T^24+1 := Nat.ceil_lt_add_one (by positivity)
  have big := one_le_mul_of_one_le_of_one_le s.ter (one_le_pow₀ (n:=24) s.one)
  refine ⟨Nat.le_ceil _,ub.le.trans ?_⟩
  rw [pow_succ,← mul_assoc]
  nlinarith only [s.ht,big]

lemma cell_pos : 0 < cells T := by
  have t := s.st
  exact_mod_cast (lt_of_lt_of_le (by positivity) s.cell_counts.1 : (0:ℝ) < cells T)

lemma narrow : 2*(h/cells T) ≤ step T := by
  have t := s.st
  have p : 0 < (cells T:ℝ) := by exact_mod_cast s.cell_pos
  rw [step,← mul_div_assoc,div_le_div_iff₀ p (by positivity),one_mul]
  refine le_trans ?_ s.cell_counts.1
  have k : 2*h ≤ T^2 := by nlinarith only [s.ht,s.hle]
  exact (mul_le_mul_of_nonneg_right k (show 0 ≤ exp T*T^22 by positivity)).trans_eq (by ring)

omit s in
def spaced (hh : 0 < h) {N : ℕ} (hn : 0 < N) : Mesh h N where
  period_pos := hh
  size_pos := hn
  cut i := i*(h/N)
  zero := by simp
  last := by field_simp
  mono := fun i j le => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by positivity)
  width := by
    intro i
    push_cast
    have hv : 0 < h/N := by positivity
    constructor <;> linarith

lemma tilt : floorScale T * mx T ≤ 1 := by
  have p := scale_pos T
  rw [mx,← mul_div_assoc,div_le_iff₀ (exp_pos T),one_mul,← scale_sq,sq]
  exact mul_le_mul_of_nonneg_left (s.absorb (by norm_num : 22 ≤ 500)) p.le

lemma criterion :
    2*(((strip T).card:ℝ)*((cells T:ℝ)*(lifts h T).card))+1 ≤
      exp (floorScale T * loss 100 T - cells T*(floorScale T * mx T)^2) := by
  have t := s.st
  have p := scale_pos T
  have pen : (cells T:ℝ)*(floorScale T * mx T)^2 ≤ T^69 := by
    refine (mul_le_mul_of_nonneg_right s.cell_counts.2 (sq_nonneg _)).trans_eq ?_
    rw [mx,mul_pow,scale_sq]
    field_simp
  have hi : 4*T ≤ floorScale T * loss 100 T - cells T*(floorScale T * mx T)^2 := by
    rw [loss,mul_div_cancel₀ _ p.ne']
    have m : T^70 ≤ T^100 := pow_le_pow_right₀ s.one (by norm_num)
    have ll : T ≤ T^69 := le_self_pow₀ s.one (by norm_num)
    have big : (100:ℝ)*T^69 ≤ T^70 := by
      rw [show (70:ℕ) = 69+1 from rfl,pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_left s.ht (by positivity)
    linarith only [m,ll,big,pen,t]
  refine le_trans ?_ (exp_le_exp.mpr hi)
  have bound :
      ((strip T).card:ℝ)*((cells T:ℝ)*(lifts h T).card) ≤ (exp T)^2*T^48 := by
    calc
      _ ≤ (exp T*T^21)*((exp T*T^25)*T^2) := by
        exact mul_le_mul s.low_count (mul_le_mul s.cell_counts.2 s.number (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have u : T^48 ≤ exp T := (s.absorb (by norm_num : 48 ≤ 500)).trans
    (exp_le_exp.mpr (show T/2 ≤ T by linarith))
  have tri : ((strip T).card:ℝ)*((cells T:ℝ)*(lifts h T).card) ≤ (exp T)^3 :=
    (bound.trans (mul_le_mul_of_nonneg_left u (by positivity))).trans_eq (by ring)
  rw [show 4*T = ↑(4:ℕ)*T by norm_num,exp_natCast_mul]
  have b : 3 ≤ exp T := by linarith only [s.ht,add_one_le_exp T]
  have b' := one_le_pow₀ (n := 3) s.ter
  linarith only [tri,b',mul_le_mul_of_nonneg_right b (show 0 ≤ exp T ^ 3 by positivity)]

end Late

#print axioms Late.criterion
#print axioms Late.avail
#print axioms Late.narrow
end OrbArithmetic.Sharp
