import PrimeOrbThreeExtra29
import PrimeOrbFlags29

/-! # Two simultaneous flags for the profile with repeated endpoints

The cut is a fixed distance below the top. Its upper port count stays
constant. Its lower port count grows at most quadratically in the alphabet
size. A single numeric room check therefore extends to all larger widths.
-/
noncomputable section
namespace PrimeOrb.ThreeExtra
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {w d k i b h m P Q : ℕ}

private theorem split_sum (f : ℕ → ℕ) (hi : i < w) :
    (∑ j, f (shape w j)) =
      f 0 + (f w + ((∑ n ∈ range (i+1), f n) +
        ∑ n ∈ range (w-i), f (i+1+n))) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [shape,Fin.cases_zero,Fin.cases_succ,Fin.sum_univ_eq_sum_range f]
  rw [show w+1=i+1+(w-i) by omega,sum_range_add]

theorem ports (hi : i < w) :
    3*Flags.p (shape w) w i = 4^(w-i)+2 ∧
    3*Flags.q (shape w) i = 4^(i+1)+2 := by
  let f (x : ℕ) := if i < x then 4^(w-x) else 0
  let g (x : ℕ) := if x ≤ i then 4^x else 0
  have f0 : (∑ n ∈ range (i+1), f n) = 0 := by
    exact sum_eq_zero fun n hn => ite_eq_right (by have := mem_range.mp hn; omega)
  have g0 : (∑ n ∈ range (w-i), g (i+1+n)) = 0 :=
    sum_eq_zero fun _ _ => ite_eq_right (by omega)
  have f1 : (∑ n ∈ range (w-i), f (i+1+n)) = ∑ n ∈ range (w-i), (4:ℕ)^n := by
    rw [← sum_range_reflect (fun n => (4:ℕ)^n) (w-i)]
    refine sum_congr rfl fun n _ => ?_
    unfold f
    rw [ite_eq_left (by omega),show w-(i+1+n)=w-i-1-n by omega]
  have g1 : (∑ n ∈ range (i+1), g n) = ∑ n ∈ range (i+1), (4:ℕ)^n :=
    sum_congr rfl fun n hn => ite_eq_left (by have := mem_range.mp hn; omega)
  unfold Flags.p Flags.q
  rw [sum_filter,sum_filter]
  change 3*(∑ j, f (shape w j)) = _ ∧ 3*(∑ j, g (shape w j)) = _
  rw [split_sum f hi,split_sum g hi,f0,g0,f1,g1]
  have hf : f w = 1 := by simp [f,hi]
  have hg : g w = 0 := by simp [g,hi.not_ge]
  rw [hf,hg,show f 0=0 by simp [f],show g 0=1 by simp [g]]
  have a := geom (w-i)
  have c := geom (i+1)
  omega

def Plan (d k b h m P Q : ℕ) : Prop :=
  0 < k ∧ k ≤ d ∧ 0 < m ∧ m ≤ 2^d ∧ 0 < b ∧ 0 < h ∧
  3*P = 4^k+2 ∧ 3*Q = 4^(d-k+1)+2 ∧ Flags.Room d m b h P Q

private theorem scale_room {q x : ℕ} (hx : 0 < x) (hn : 2^w = 2^d*x)
    (hq : q ≤ Q*(x*x)) (room : Flags.Room d m b h P Q) :
    Flags.Room w (m*x) b h P q := by
  constructor
  · rw [hn]
    linarith only [Nat.mul_le_mul_right x room.1]
  · have extra : P*m*x ≤ P*m*(x*x) := by
      apply Nat.mul_le_mul_left
      exact Nat.le_mul_of_pos_right _ hx
    have top : q+P*(m*x)*(m*x+1)+(m*x)*(m*x) ≤ (Q+P*m*(m+1)+m*m)*(x*x) := by
      linarith only [hq,extra]
    rw [hn]
    linarith only [Nat.mul_le_mul_left (h+b+5) top,Nat.mul_le_mul_right (x*x) room.2]

theorem scale (hw : d ≤ w) (plan : Plan d k b h m P Q) :
    Flags.Feasible (shape w) w b h := by
  obtain ⟨hk,kd,hm,md,_,_,hp,hq,room⟩ := plan
  let x := 2^(w-d)
  have hx : 0 < x := by unfold x; positivity
  have hn : 2^w = 2^d*x := by unfold x; rw [← pow_add,Nat.add_sub_of_le hw]
  have e : (4:ℕ)^(w-k+1) = 4^(d-k+1) * (x*x) := by
    have a : x*x = 4^(w-d) := by unfold x; rw [← pow_add,← two_mul,pow_mul]; rfl
    rw [a,← pow_add,show d-k+1+(w-d) = w-k+1 by omega]
  obtain ⟨up,lo⟩ := ports (show w-k < w by omega)
  rw [Nat.sub_sub_self (by omega : k ≤ w)] at up
  rw [e] at lo
  have bound : Flags.q (shape w) (w-k) ≤ Q*(x*x) := by
    have le : 1 ≤ x*x := Nat.mul_pos hx hx
    linarith only [lo,congrArg (fun z => z*(x*x)) hq,le]
  refine ⟨w-k,m*x,Nat.mul_pos hm hx,(Nat.mul_le_mul_right x md).trans_eq hn.symm,?_⟩
  rw [show Flags.p (shape w) w (w-k) = P by omega]
  exact scale_room hx hn bound room

theorem apply_plan (hw : d ≤ w) (plan : Plan d k b h m P Q)
    (t : Fin (w+3) → Term w) (ht : ∀ j, Binary (t j))
    (hv : ∀ j, (t j).v ≤ shape w j) (hu : ∀ j, (t j).u+shape w j ≤ w) :
    Separates (h+b+2) t := by
  have hr := scale hw plan
  obtain ⟨hk,kd,_,_,hb,hh,_⟩ := plan
  exact Flags.padded t ht (shape w) hv hu (by omega) hb hh hr

theorem full_plan (hw : d ≤ w) (plan : Plan d k b h m P Q)
    (t : Fin (w+3) → Term w) (full : Full t) (ht : ∀ j, Binary (t j)) :
    Separates (h+b+2) t :=
  apply_plan hw plan t ht (fun j => (full j).1.le)
    (fun j => by rw [(full j).2,Nat.sub_add_cancel (within w j)])

theorem cut_three (hw : 9 ≤ w) : Flags.Feasible (shape w) w 5 26 :=
  scale hw (show Plan 9 3 5 26 15 22 5462 by unfold Plan Flags.Room; decide)

theorem cut_four (hw : 10 ≤ w) : Flags.Feasible (shape w) w 5 26 :=
  scale hw (show Plan 10 4 5 26 8 86 5462 by unfold Plan Flags.Room; decide)

theorem height33 (hw : 8 ≤ w) (t : Fin (w+3) → Term w)
    (full : Full t) (ht : ∀ j, Binary (t j)) : Separates 33 t :=
  full_plan hw (show Plan 8 3 3 28 6 22 1366 by unfold Plan Flags.Room; decide) t full ht

theorem height30 (hw : 8 ≤ w) (t : Fin (w+3) → Term w)
    (full : Full t) (ht : ∀ j, Binary (t j)) : Separates 30 t :=
  full_plan hw (show Plan 8 3 3 25 6 22 1366 by unfold Plan Flags.Room; decide) t full ht

theorem height26 (hw : 9 ≤ w) (t : Fin (w+3) → Term w)
    (full : Full t) (ht : ∀ j, Binary (t j)) : Separates 26 t :=
  full_plan hw (show Plan 9 3 2 22 11 22 5462 by unfold Plan Flags.Room; decide) t full ht

theorem height25 (hw : 10 ≤ w) (t : Fin (w+3) → Term w)
    (full : Full t) (ht : ∀ j, Binary (t j)) : Separates 25 t :=
  full_plan hw (show Plan 10 3 2 21 22 22 21846 by unfold Plan Flags.Room; decide) t full ht

theorem height24 (hw : 11 ≤ w) (t : Fin (w+3) → Term w)
    (full : Full t) (ht : ∀ j, Binary (t j)) : Separates 24 t :=
  full_plan hw (show Plan 11 3 2 20 44 22 87382 by unfold Plan Flags.Room; decide) t full ht

theorem height22 (hw : 12 ≤ w) (t : Fin (w+3) → Term w)
    (full : Full t) (ht : ∀ j, Binary (t j)) : Separates 22 t :=
  full_plan hw (show Plan 12 4 2 18 23 86 87382 by unfold Plan Flags.Room; decide) t full ht

theorem height21 (hw : 14 ≤ w) (t : Fin (w+3) → Term w)
    (full : Full t) (ht : ∀ j, Binary (t j)) : Separates 21 t :=
  full_plan hw (show Plan 14 4 2 17 94 86 1398102 by unfold Plan Flags.Room; decide) t full ht

theorem height20 (hw : 21 ≤ w) (t : Fin (w+3) → Term w)
    (full : Full t) (ht : ∀ j, Binary (t j)) : Separates 20 t :=
  full_plan hw (show Plan 21 6 2 16 767 1366 1431655766 by unfold Plan Flags.Room; decide) t full ht

end PrimeOrb.ThreeExtra
end
#print axioms PrimeOrb.ThreeExtra.ports
#print axioms PrimeOrb.ThreeExtra.scale
#print axioms PrimeOrb.ThreeExtra.apply_plan
#print axioms PrimeOrb.ThreeExtra.cut_three
#print axioms PrimeOrb.ThreeExtra.cut_four
#print axioms PrimeOrb.ThreeExtra.height33
#print axioms PrimeOrb.ThreeExtra.height30
#print axioms PrimeOrb.ThreeExtra.height26
#print axioms PrimeOrb.ThreeExtra.height25
#print axioms PrimeOrb.ThreeExtra.height24
#print axioms PrimeOrb.ThreeExtra.height22
#print axioms PrimeOrb.ThreeExtra.height21
#print axioms PrimeOrb.ThreeExtra.height20
