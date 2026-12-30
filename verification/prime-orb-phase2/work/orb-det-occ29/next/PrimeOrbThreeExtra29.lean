import PrimeOrbOrdered29
import PrimeOrbPencilInteger29

/-! # One copy of every width and an extra copy of each endpoint

The full ordered row estimate alone cannot extend to these w+3 entries,
even with both orientations available. Every interior pivot at distance
at least two from the endpoints and on the upper side is funded instead.
-/
noncomputable section
namespace PrimeOrb.ThreeExtra
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
variable {w T i m : ℕ}

def shape (w : ℕ) : Fin (w+3) → ℕ :=
  Fin.cases 0 (Fin.cases w (fun j => j.val))

theorem within (w : ℕ) (j : Fin (w+3)) : shape w j ≤ w := by
  cases j using Fin.cases with
  | zero => exact Nat.zero_le _
  | succ j =>
    cases j using Fin.cases with
    | zero => exact le_rfl
    | succ j =>
      change j.val ≤ w
      omega

def Full (t : Fin (w+3) → Term w) : Prop :=
  ∀ j, (t j).v = shape w j ∧ (t j).u = w-shape w j

theorem realized (w : ℕ) : ∃ t : Fin (w+3) → Term w, Full t ∧ ∀ j, Binary (t j) := by
  let t : Fin (w+3) → Term w := fun j =>
    ⟨w-shape w j,shape w j,(Nat.sub_add_cancel (within w j)).le,
      fun _ _ _ => 1,fun _ _ _ => 1,fun _ _ _ => 1,fun _ _ _ => 1,0⟩
  exact ⟨t,fun _ => ⟨rfl,rfl⟩,fun _ => by simp [Binary,t]⟩

def cost (w T j : ℕ) := min (4^j) (T*4^(w-j))

theorem geom (n : ℕ) : 3*(∑ j ∈ range n, (4:ℕ)^j) + 1 = 4^n := by
  induction n with
  | zero => simp
  | succ n h => rw [sum_range_succ,pow_succ]; omega

theorem split_cost (hi : i ≤ w) (low : 4^i ≤ T*4^(w-i))
    (high : ∀ j, i < j → j ≤ w → T*4^(w-j) ≤ 4^j)
    (hT : T ≤ 4^w) :
    3*(∑ j, cost w T (shape w j)) = 4^(i+1) + T*4^(w-i) + 2*(1+T) := by
  have first (j : ℕ) (hj : j ∈ range (i+1)) : cost w T j = 4^j := by
    have l := mem_range.mp hj
    exact min_eq_left ((Nat.pow_le_pow_right (by decide) (by omega : j ≤ i)).trans
      (low.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))))
  have other (j : ℕ) (hj : j ∈ range (w-i)) :
      cost w T (i+1+j) = T*4^(w-i-1-j) := by
    have l := mem_range.mp hj
    unfold cost
    rw [min_eq_right (high _ (by omega) (by omega)),show w-(i+1+j)=w-i-1-j by omega]
  have s₁ := sum_congr (s₁ := range (i+1)) rfl first
  have s₂ := sum_congr (s₁ := range (w-i)) rfl other
  rw [← mul_sum,sum_range_reflect (fun j => (4:ℕ)^j)] at s₂
  have s : (∑ j ∈ range (w+1), cost w T j) =
      (∑ j ∈ range (i+1), (4:ℕ)^j) + T*(∑ j ∈ range (w-i), (4:ℕ)^j) := by
    rw [show w+1=i+1+(w-i) by omega,sum_range_add,s₁,s₂]
  have z : cost w T 0 = 1 := by
    unfold cost
    rw [pow_zero,min_eq_left]
    have p : 0 < T := by
      by_contra h
      rw [show T = 0 by omega,zero_mul] at low
      exact (by positivity : 0 < (4:ℕ)^i).not_ge low
    exact Nat.succ_le_of_lt (by positivity)
  have e : cost w T w = T := by simp [cost,min_eq_right hT]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [shape,Fin.cases_zero,Fin.cases_succ,z,e,Fin.sum_univ_eq_sum_range (cost w T),s]
  linarith only [geom (i+1),congrArg (fun n => T*n) (geom (w-i))]

theorem all_cost (hw : 0 < T) (ht : T ≤ 4^w) :
    16*T*4^w ≤ (3*(∑ j, cost w T (shape w j)))^2 := by
  let s := (range (w+1)).filter (fun j => 4^j ≤ T*4^(w-j))
  have ne : s.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by
    rw [pow_zero]
    exact Nat.succ_le_of_lt (by positivity)⟩⟩
  let i := s.max' ne
  obtain ⟨hi,low⟩ := mem_filter.mp (show i ∈ s from max'_mem s ne)
  have iw : i ≤ w := Nat.le_of_lt_succ (mem_range.mp hi)
  have high (j : ℕ) (h : i < j) (u : j ≤ w) : T*4^(w-j) ≤ 4^j := by
    by_contra hp
    have mem : j ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
    exact h.not_ge (le_max' s j mem)
  rw [split_cost iw low high ht]
  have e : 16*T*4^w = 4*(4^(i+1))*(T*4^(w-i)) := by
    rw [pow_succ,show (4:ℕ)^w = 4^i*4^(w-i) by rw [← pow_add,Nat.add_sub_of_le iw]]
    ring
  rw [e]
  apply le_trans _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2)
  have am (a b : ℕ) : 4*a*b ≤ (a+b)^2 := by
    rcases le_total a b with h|h
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  exact am _ _

theorem ordered_floor (hm : 0 < m) (hu : m ≤ 2^w) :
    11*(2^w*m) < 12*(∑ j, cost w (Ordered.tri m) (shape w j)) := by
  have h := Ordered.twice_tri m
  have p : 0 < Ordered.tri m := by nlinarith
  have u : Ordered.tri m ≤ 4^w := by
    rw [show (4:ℕ) = 2^2 by decide,← pow_mul,mul_comm,pow_mul]
    nlinarith
  have g := all_cost p u
  have q : (2:ℕ)^w * 2^w = 4^w := by rw [← pow_add,← two_mul,pow_mul]; rfl
  have h₁ : 121*(m*m) < 256*Ordered.tri m := by nlinarith
  have h₂ := Nat.mul_lt_mul_of_pos_left h₁ (show 0 < (4:ℕ)^w by positivity)
  have h₃ : (11*(2^w*m))^2 < (12*(∑ j, cost w (Ordered.tri m) (shape w j)))^2 := by
    rw [mul_pow,mul_pow,pow_two (2^w),q]
    linarith only [g,h₂]
  by_contra hb
  exact h₃.not_ge (Nat.pow_le_pow_left (by omega) 2)

theorem both (t : Fin (w+3) → Term w) (full : Full t) (hm : 0 < m) (hu : m ≤ 2^w) :
    11*(2^w*m) < 12*(∑ j, Ordered.rows (t j) m) ∧
    11*(2^w*m) < 12*(∑ j, Ordered.rows (CylinderShop.flip (t j)) m) := by
  let f := cost w (Ordered.tri m)
  have a (j : Fin (w+3)) : Ordered.rows (t j) m = f (shape w j) := by
    simp only [Ordered.rows,f,cost,(full j).1,(full j).2,pow_mul]
    rfl
  have b (j : Fin (w+3)) : Ordered.rows (CylinderShop.flip (t j)) m = f (w-shape w j) := by
    simp only [Ordered.rows,CylinderShop.flip,f,cost,(full j).1,(full j).2,pow_mul,
      Nat.sub_sub_self (within w j)]
    rfl
  have rev : (∑ j, f (w-shape w j)) = ∑ j, f (shape w j) := by
    have exp (g : ℕ → ℕ) : (∑ j, g (shape w j)) =
        g 0 + (g w + ∑ j ∈ range (w+1), g j) := by
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
      simp only [shape,Fin.cases_zero,Fin.cases_succ,Fin.sum_univ_eq_sum_range g]
    have z := sum_range_reflect f (w+1)
    rw [Nat.add_sub_cancel] at z
    rw [exp (fun j => f (w-j)),exp f,Nat.sub_zero,Nat.sub_self,z]
    omega
  simp only [a,b,rev]
  exact ⟨ordered_floor hm hu,ordered_floor hm hu⟩

theorem funded (t : Fin (w+3) → Term w) (full : Full t)
    (hi : 2 ≤ i) (ih : i+2 ≤ w) (mid : w ≤ 2*i)
    (p : Fin (w+3)) (atp : shape w p = i) :
    Pencil.Funded t p (2*i-w) := by
  let k := 2*i-w
  have hk : k+(w-i) = i := by unfold k; omega
  have eq : 4^k*(4:ℕ)^(w-i) = 4^i := by rw [← pow_add,hk]
  have high (j : ℕ) (hj : i < j) (u : j ≤ w) : 4^k*(4:ℕ)^(w-j) ≤ 4^j := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have mass := split_cost (w := w) (T := 4^k) (i := i) (by omega) eq.ge high
    (Nat.pow_le_pow_right (by decide) (by omega))
  have pivot : cost w (4^k) (shape w p) = 4^i := by simp [cost,atp,eq]
  have row (j : Fin (w+3)) : Rectangle.rows (t j) k = cost w (4^k) (shape w j) := by
    simp only [Rectangle.rows,cost,(full j).1,(full j).2,pow_mul,pow_add]
    rw [mul_comm ((2^2)^(w-shape w j))]
    rfl
  have a : 16*(4:ℕ)^k ≤ 4^i := by
    rw [show 16=4^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b : 16 ≤ (4:ℕ)^i := Nat.pow_le_pow_right (by decide : 0 < 4) hi
  rw [Fin.sum_univ_succAbove _ p,pivot,eq,pow_succ] at mass
  have area : (2:ℕ)^(w+k) = 4^i := by rw [show w+k=2*i by omega,pow_mul]; rfl
  unfold Pencil.Funded Pencil.bill
  change (14*w+(2*w+k))*(∑ j, Rectangle.rows (t (p.succAbove j)) k) ≤ (14*w)*2^(w+k)
  simp only [row,area]
  have room : 17*(∑ j, cost w (4^k) (shape w (p.succAbove j))) ≤ 14*4^i := by omega
  calc
    _ ≤ 17*w * (∑ j, cost w (4^k) (shape w (p.succAbove j))) :=
      Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [mul_comm 17 w,mul_assoc,mul_comm 14 w,mul_assoc]; exact Nat.mul_le_mul_left w room

theorem at_each (t : Fin (w+3) → Term w) (full : Full t)
    (hi : 2 ≤ i) (ih : i+2 ≤ w) (mid : w ≤ 2*i) :
    ∃ p, (t p).v = i ∧ Pencil.Funded t p (2*i-w) := by
  let j : Fin (w+1) := ⟨i,by omega⟩
  let p := j.succ.succ
  have hp : shape w p = i := rfl
  exact ⟨p,(full p).1.trans hp,funded t full hi ih mid p hp⟩

end PrimeOrb.ThreeExtra
end
#print axioms PrimeOrb.ThreeExtra.realized
#print axioms PrimeOrb.ThreeExtra.both
#print axioms PrimeOrb.ThreeExtra.funded
#print axioms PrimeOrb.ThreeExtra.at_each
