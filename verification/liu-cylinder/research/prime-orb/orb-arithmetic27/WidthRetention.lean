import WidthSubset

/-! ## The full prime selection survives the required trim -/
noncomputable section
namespace OrbArithmetic.Sampling
open Filter Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget.AxisInterior
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

namespace Frame

variable (F : Frame)

variable {m : ℕ}

lemma small (hm : 2 ≤ m) (b : F.b ≤ m) (d : F.q*F.D ≤ m^3) :
    2*(2/(m:ℝ)^100) ≤ F.margin ∧
      ((F.q*F.D : ℕ):ℝ)*(2*F.b*(2/(m:ℝ)^100)) ≤ 1/(m:ℝ)^3 := by
  have m2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have m1 : (1:ℝ) ≤ m := by linarith
  have pos : 0 < (m:ℝ) := by linarith
  have b' : (F.b:ℝ) ≤ m := by exact_mod_cast b
  have d' : (F.q:ℝ)*F.D ≤ (m:ℝ)^3 := by exact_mod_cast d
  have d0 : (F.D:ℝ) ≤ (m:ℝ)^3 := (by exact_mod_cast F.span.le : (F.D:ℝ) ≤ (F.q:ℝ)*F.D).trans d'
  have b0 := F.br
  have d1 := F.dr
  have aux : (16:ℝ) ≤ (m:ℝ)^4 := by
    exact (show (16:ℝ) = 2^4 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) m2 _)
  constructor
  · rw [margin,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 16*((F.b:ℝ)*F.D) ≤ (m:ℝ)^4*((m:ℝ)*m^3) := by gcongr
    have h' : (m:ℝ)^8 ≤ (m:ℝ)^100 := pow_le_pow_right₀ m1 (by decide)
    linarith only [h,h']
  · push_cast
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (F.q:ℝ)*F.D*(2*F.b*2)*(m:ℝ)^3 ≤ (m:ℝ)^3*(2*m*2)*(m:ℝ)^3 := by gcongr
    have u := mul_le_mul_of_nonneg_right aux (pow_nonneg pos.le 7)
    have h' : (m:ℝ)^11 ≤ (m:ℝ)^100 := pow_le_pow_right₀ m1 (by decide)
    linarith only [h,u,h',pow_nonneg pos.le 7]

theorem regular_at (hm : 2 ≤ m) (b : F.b ≤ m) (d : F.q*F.D ≤ m^3)
    (S : Nat.Primes → Prop) (a : ℕ → ℕ) (ha : ∀ i, a i ≤ F.r)
    (read : ∀ u, F.Near u → ∀ p : Nat.Primes,
      (F.atPrime u p ∈ (F.band a).carrier → F.Target p ∧ S p) ∧
      (F.Target p ∧ S p → Deep (F.band a) F.margin (F.atPrime u p))) :
    ∃ C : Band, RegularL F.b m F.q (F.band a) C ∧
      ∀ u, F.Near u → ∀ p : Nat.Primes,
      (F.atPrime u p ∈ (F.band a).carrier ↔ F.Target p ∧ S p) ∧
      (F.atPrime u p ∈ C.carrier ↔ F.Target p ∧ S p) := by
  obtain ⟨edge,budget⟩ := F.small hm b d
  have dom := F.region a ha
  have count := F.count a
  have m0 : 0 < m := by omega
  let δ := 2/(m:ℝ)^100
  have thick (t) (ht : t ∈ (F.band a).intervals) : 2*δ < t.2-t.1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    refine edge.trans_lt (lt_of_lt_of_le ?_ (F.room i (a i)))
    have b1 := F.br
    have d1 := F.dr
    rw [margin]
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith only [mul_pos b1 d1]
  obtain ⟨C,sub,deep,len,holds⟩ := trim (F.band a) (show 0 < δ by unfold δ; positivity) F.br
    (fun i hi => (dom ((F.band a).interval_subset hi
      (Set.left_mem_Icc.mpr ((F.band a).lt _ hi).le))).1) thick
  have cap : (F.band a).card ≤ F.q*F.D := count.trans_le (Nat.sub_le ..)
  have reg : RegularL F.b m F.q (F.band a) C := by
    refine ⟨dom,cap.trans (d.trans (Nat.pow_le_pow_right m0 (by decide))),
      F.fundamental a,sub,?_,?_⟩
    · intro x hx y hy
      apply deep x hx y
      rw [show δ/2 = 1/(m:ℝ)^100 by unfold δ;ring]
      exact hy
    · rw [F.length] at len
      exact le_trans (sub_le_sub_left ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap)
        (by unfold δ; positivity : 0 ≤ 2*(F.b:ℝ)*δ)).trans budget) _) len
  refine ⟨C,reg,fun u hu p => ?_⟩
  obtain ⟨left,right⟩ := read u hu p
  have r : F.Target p ∧ S p → F.atPrime u p ∈ C.carrier := by
    intro hp
    exact holds _ (fun y hy => right hp y (hy.trans edge))
  exact ⟨⟨left,fun hp => sub (r hp)⟩,⟨fun hp => left (sub hp),r⟩⟩

theorem regular (hm : 2 ≤ m) (b : F.b ≤ m) (d : F.q*F.D ≤ m^3)
    (S : Nat.Primes → Prop) :
    ∃ T C : Band, RegularL F.b m F.q T C ∧ T.card = F.q*F.D-F.D ∧
      ∀ u, F.Near u → ∀ p : Nat.Primes,
      (F.atPrime u p ∈ T.carrier ↔ F.Target p ∧ S p) ∧
      (F.atPrime u p ∈ C.carrier ↔ F.Target p ∧ S p) := by
  obtain ⟨a,ha,read⟩ := F.exact_read S
  obtain ⟨C,reg,reads⟩ := F.regular_at hm b d S a ha read
  exact ⟨F.band a,C,reg,F.count a,reads⟩

end Frame

#print axioms Frame.small
#print axioms Frame.regular_at
#print axioms Frame.regular
end OrbArithmetic.Sampling
