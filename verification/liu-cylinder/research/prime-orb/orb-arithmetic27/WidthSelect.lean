import WidthTiling
import WidthAddress
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Choose

/-! ## A common displacement works for every selected prime -/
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

/-- One lift per index. The choices depend only on the subset and the arithmetic
of the index. They precede every possible prime weight and displacement. -/
theorem pick (S : Nat.Primes → Prop) :
    ∃ a : ℕ → ℕ, (∀ i, a i ≤ F.r) ∧
      ∀ p i j, F.Address p i j → (a i = j ↔ S p) := by
  have x : ∀ i, ∃ c, c ≤ F.r ∧ ∀ p j, F.Address p i j → (c = j ↔ S p) := by
    intro i
    by_cases h : ∃ p j, F.Address p i j
    · obtain ⟨p,j,hj⟩ := h
      by_cases hp : S p
      · refine ⟨j,hj.level,fun p' j' h' => ?_⟩
        obtain ⟨rfl,rfl⟩ := hj.unique h'
        simp [hp]
      · obtain ⟨c,hc,ne⟩ : ∃ c, c ≤ F.r ∧ c ≠ j := by
          by_cases h0 : j = 0
          · exact ⟨1,F.layers,by omega⟩
          · exact ⟨0,Nat.zero_le _,Ne.symm h0⟩
        refine ⟨c,hc,fun p' j' h' => ?_⟩
        obtain ⟨rfl,rfl⟩ := hj.unique h'
        simp [ne,hp]
    · exact ⟨0,Nat.zero_le _,fun p j h' => (h ⟨p,j,h'⟩).elim⟩
  choose a l ha using x
  exact ⟨a,l,fun p i j => ha i p j⟩

def atPrime (u : ℝ) (p : Nat.Primes) := u / ((F.b:ℝ)*F.Z) * p.val

def Near (u : ℝ) := |u-1| ≤ 1 / (4*((F.q:ℝ)*F.D))

def margin := 1 / (4*((F.b:ℝ)*F.D))

lemma margin_pos : 0 < F.margin :=
  one_div_pos.mpr (mul_pos (by norm_num) (mul_pos F.br F.dr))

variable {F} {p : Nat.Primes} {i a : ℕ} {u : ℝ}

lemma Address.place (h : F.Address p i a) (u : ℝ) :
    F.atPrime u p = F.stretch a * (u * i) := by
  have b := F.br
  have d := F.dr
  have z := F.zr
  have P : (F.q:ℝ)^a*i = (F.q:ℝ)^F.r*p.val := by exact_mod_cast h.val
  have D : (F.D:ℝ) = (F.q:ℝ)^F.r*F.Z := by exact_mod_cast F.tiles
  rw [atPrime,stretch]
  field_simp
  linear_combination u * p.val * D - u * F.Z * P

lemma Address.dist (h : F.Address p i a) (hu : F.Near u) :
    |u*i-(i:ℝ)| < 1/4 := by
  have big : (i:ℝ) < (F.q:ℝ)*F.D := by exact_mod_cast h.stop
  have pos := mul_pos (zero_lt_one.trans F.qreal) F.dr
  rw [← sub_one_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  refine (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_left big (by positivity : 0 < 1 / (4*((F.q:ℝ)*F.D)))).trans_eq ?_)
  field_simp
  exact div_self pos.ne'

theorem Address.inside (h : F.Address p i a) (hu : F.Near u) :
    (F.cell i a).1 + F.margin < F.atPrime u p ∧
    F.atPrime u p + F.margin < (F.cell i a).2 := by
  have lo : F.cut i = (i:ℝ)-1/2 := by simp [cut,h.start.ne',h.stop.ne]
  have hi := (F.bounds (i+1)).1
  push_cast at hi
  obtain ⟨l,r⟩ := abs_lt.mp (h.dist hu)
  have m : F.margin ≤ F.stretch a*(1/4) := by
    rw [margin,show 1/(4*((F.b:ℝ)*F.D)) = 1/((F.b:ℝ)*F.D)*(1/4) by ring]
    exact mul_le_mul_of_nonneg_right (F.stretch_le a) (by norm_num)
  rw [h.place u,cell]
  dsimp only
  constructor
  · refine (add_le_add le_rfl m).trans_lt ?_
    rw [← mul_add]
    exact mul_lt_mul_of_pos_left (by linarith only [lo,l]) (F.sp a)
  · refine (add_le_add le_rfl m).trans_lt ?_
    rw [← mul_add]
    exact mul_lt_mul_of_pos_left (by linarith only [hi,r]) (F.sp a)

end Frame

#print axioms Frame.pick
#print axioms Frame.Address.place
#print axioms Frame.Address.inside
end OrbArithmetic.Sampling
