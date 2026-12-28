import RayWindow

/-! ## Local cost of the pieces at the ends of the interval -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField Points

lemma local_count {x y : ℝ} (xy : x ≤ y) :
    ((segment x y).card:ℝ) ≤ exp y*(y-x)+2 := by
  have h : (segment x y).card ≤ (Finset.Icc ⌊exp x⌋₊ ⌊exp y⌋₊).card := by
    have h' : Set.InjOn (fun p : Prime => p.val) (segment x y : Set Prime) :=
      fun _ _ _ _ e => Subtype.ext e
    rw [← card_image_of_injOn h']
    apply card_le_card
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨a,b⟩ := mem_segment.mp hp
    rw [mem_Icc]
    exact ⟨Nat.floor_le_of_le ((le_log_iff_exp_le (ppos p)).mp a),
      Nat.le_floor ((log_le_iff_le_exp (ppos p)).mp b)⟩
  rw [Nat.card_Icc] at h
  have le := (Nat.floor_mono (exp_le_exp.mpr xy)).trans (Nat.le_succ _)
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sub le,Nat.cast_succ]
  have q := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,sub_add_cancel] at q
  linarith only [q,Nat.floor_le (exp_pos y).le,Nat.lt_floor_add_one (exp x)]

structure Depth (T : ℝ) (n : ℕ) : Prop where
  size : floorScale T ≤ 2^n
  cost : (2:ℝ)^n ≤ 2*floorScale T
  height : n+1 ≤ 2*T

namespace Late
variable {K : Type} [Field K] [NumberField K] {h T R : ℝ} {n : ℕ} (s : Late h T)
include s

lemma get_depth : ∃ n, Depth T n := by
  have top := s.one.trans s.large
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near top (show (1:ℝ) < 2 by norm_num)
  refine ⟨n+1,hi.le,by rw [pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_left lo (by norm_num),?_⟩
  have b := log_le_log (by positivity) lo
  rw [log_pow,floorScale,log_exp] at b
  have ge : (1:ℝ)/2 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  push_cast
  linarith only [s.ht,b,mul_le_mul_of_nonneg_left ge (Nat.cast_nonneg (α := ℝ) n)]

lemma tiny_count {x y : ℝ} (xy : x ≤ y) (hy : y ≤ T+20*log T)
    (len : y-x ≤ T/floorScale T) : ((segment x y).card:ℝ) ≤ floorScale T*T^22 := by
  have t := s.st
  have fs := scale_pos T
  have z := sub_nonneg.mpr xy
  have e := (exp_le_exp.mpr hy).trans_eq s.upper
  have big : 1 ≤ floorScale T*T^21 :=
    one_le_mul_of_one_le_of_one_le (s.one.trans s.large) (one_le_pow₀ s.one)
  refine (local_count xy).trans ?_
  calc
    _ ≤ exp T*T^20*(T/floorScale T)+2 := by gcongr
    _ = floorScale T*T^21+2 := by rw [← scale_sq]; field_simp
    _ ≤ _ := by rw [pow_succ (n := 21),← mul_assoc]; nlinarith only [big,s.ht]

lemma tiny_mass (g : Gal(K/ℚ)) {x y : ℝ} (xy : x ≤ y)
    (hx : T-20*log T ≤ x) (hy : y ≤ T+20*log T)
    (len : y-x ≤ T/floorScale T) :
    cut (ordinary g) y - cut (ordinary g) x ≤ loss 44 T := by
  have sub : Sharp.lower x ⊆ Sharp.lower y := fun _ h => mem_lower.mpr ((mem_lower.mp h).trans_le xy)
  have c : Sharp.lower y \ Sharp.lower x ⊆ segment x y := by
    intro p hp
    rw [Finset.mem_sdiff,mem_lower,mem_lower,not_lt] at hp
    exact mem_segment.mpr ⟨hp.2,hp.1.le⟩
  have cap (p) (hp : p ∈ segment x y) : ordinary g p ≤ mx T := by
    obtain ⟨a,b⟩ := mem_segment.mp hp
    exact s.prime_cap g (mem_segment.mpr ⟨hx.trans a,b.trans hy⟩)
  have fs := scale_pos T
  have st := s.st
  unfold cut
  rw [← sum_sdiff_eq_sub sub]
  refine (sum_le_sum_of_subset_of_nonneg c (fun p _ _ => ordinary_nonneg g p)).trans
    ((sum_le_sum cap).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (s.tiny_count xy hy len) (by unfold mx; positivity)).trans_eq ?_
  rw [mx,loss,← scale_sq]; field_simp

lemma tiny_gap (g : Gal(K/ℚ)) (q : Depth T n) (hr : R ≤ log T)
    {z : ℝ} (hz : z ∈ Set.Icc (T-R) T)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R)
    (xy : x ≤ y) (len : y-x ≤ (R-0)/2^n) :
    |inc (ordinary g) (z+y) h - inc (ordinary g) (z+x) h| ≤ loss 44 T := by
  have b : y-x ≤ T/floorScale T := by
    rw [sub_zero] at len
    exact len.trans (div_le_div₀ s.st.le (hr.trans (log_le_self s.st.le)) (scale_pos T) q.size)
  have low := s.log0
  have sh := s.sh
  have a := s.tiny_mass g (x := z+x) (y := z+y) (by linarith only [xy])
    (by linarith only [hz.1,hx.1,hr,low]) (by linarith only [hz.2,hy.2,hr,low])
    (by linarith only [b])
  have c := s.tiny_mass g (x := z+x+h) (y := z+y+h) (by linarith only [xy])
    (by linarith only [hz.1,hx.1,hr,low,sh]) (by linarith only [hz.2,hy.2,hr,low,s.hl])
    (by linarith only [b])
  have u := cut_mono (ordinary_nonneg g) (show z+x ≤ z+y by linarith only [xy])
  have v := cut_mono (ordinary_nonneg g) (show z+x+h ≤ z+y+h by linarith only [xy])
  unfold inc
  exact abs_le.mpr (by constructor <;> linarith only [a,c,u,v])

end Late

#print axioms local_count
#print axioms Late.get_depth
#print axioms Late.tiny_mass
#print axioms Late.tiny_gap
end OrbArithmetic.Sharp
