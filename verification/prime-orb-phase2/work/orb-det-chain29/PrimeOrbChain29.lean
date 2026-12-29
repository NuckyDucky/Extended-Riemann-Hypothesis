import PrimeOrbMinorVisible29

/-!
# A legal chain with an exact visibility threshold

The first column reads the origin. Every subsequent column reads one
new point with coefficient one and its predecessor with coefficient
minus 2^(2*(w-1)). The large coefficient comes entirely from counting
internal assignments with signed binary faces.
-/
noncomputable section
namespace PrimeOrb.Chain
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {w : ℕ}

def A (w : ℕ) : ℤ := 2^(2*(w-1))

private def start (j : Fin (w+2)) (a : Label w) (i : Label (w-1)) (q : Label 1) : ℤ :=
  if q=0 then (if a.val+1=j.val then 1 else 0)
  else if a.val=j.val ∧ i=0 then 1 else 0

private def stop (d : Label w) (l : Label (w-1)) (q : Label 1) : ℤ :=
  if q=0 then (if d=0 then -1 else 0)
  else if d=0 ∧ l=0 then 1 else 0

def family (w : ℕ) (j : Fin (w+2)) : Term w :=
  if h : 0 < w then
    ⟨w-1,1,by omega,start j,
      fun b _ s => if b=0 ∧ s=0 then 1 else 0,
      fun c _ _ => if c=0 then 1 else 0, stop,0⟩
  else
    ⟨0,0,by omega,fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0,0⟩

theorem legal (hw : 3 ≤ w) (j : Fin (w+2)) : Binary (family w j) := by
  rw [family,dite_eq_left (by omega : 0<w)]
  refine ⟨?_,?_,?_,?_⟩ <;> intro x i q <;>
    dsimp only [start,stop] <;> split_ifs <;> simp

def P (hw : 3 ≤ w) (j : Fin (w+2)) : Quad w :=
  ((⟨j.val,by have := Minor.card_le hw; omega⟩,0),(0,0))

private theorem at_point (hw : 3 ≤ w) (x : Quad w) (j : Fin (w+2)) :
    x = P hw j ↔ x.1.1.val = j.val ∧ x.1.2 = 0 ∧ x.2.1 = 0 ∧ x.2.2 = 0 := by
  simp only [P,Prod.ext_iff,Fin.ext_iff]
  tauto

private theorem contract (hw : 3 ≤ w) (j : Fin (w+2)) (x : Quad w) :
    read (family w j) x =
      (if x.1.1.val=j.val ∧ x.1.2=0 ∧ x.2.1=0 ∧ x.2.2=0 then (1:ℤ) else 0) -
      (if x.1.1.val+1=j.val ∧ x.1.2=0 ∧ x.2.1=0 ∧ x.2.2=0 then A w else 0) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := x
  rw [family,dite_eq_left (by omega : 0<w)]
  change (∑ i : Label (w-1), ∑ l : Label (w-1), ∑ s : Fin 2, ∑ q : Fin 2,
    start j a i q * (if b=0 ∧ s=0 then 1 else 0) *
    (if c=0 then 1 else 0) * stop d l q) = _
  by_cases hb : b=0
  swap
  · simp [hb]
  subst b
  by_cases hc : c=0
  swap
  · simp [hc]
  subst c
  by_cases hd : d=0
  swap
  · simp [hd,stop]
  subst d
  simp only [Fin.sum_univ_two]
  by_cases ha : a.val=j.val
  · simp [start,stop,ha]
  by_cases hp : a.val+1=j.val
  · simp [start,stop,ha,hp,A,two_mul,pow_add]
  · simp [start,stop,ha,hp]

theorem origin (hw : 3 ≤ w) (f : Quad w → ℤ) :
    pairing f (read (family w 0)) = f (P hw 0) := by
  have eq (x : Quad w) : read (family w 0) x = if x=P hw 0 then 1 else 0 := by
    rw [contract hw]
    simp [at_point]
  simp [pairing,eq]

theorem successor (hw : 3 ≤ w) (f : Quad w → ℤ) (j : Fin (w+1)) :
    pairing f (read (family w j.succ)) = f (P hw j.succ) - A w * f (P hw j.castSucc) := by
  have eq (x : Quad w) : read (family w j.succ) x =
      (if x=P hw j.succ then (1:ℤ) else 0) -
      (if x=P hw j.castSucc then A w else 0) := by
    rw [contract hw]
    simp [at_point]
  simp only [pairing,eq,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
    sum_ite_eq',mem_univ,ite_true]
  rw [mul_comm (A w)]

theorem forced (hw : 3 ≤ w) {C : ℕ} {f : Quad w → ℤ}
    (hf : masks C (family w) 0 f) (j : Fin (w+2)) :
    f (P hw j) = A w ^ j.val * f (P hw 0) := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    have h := hf.2 i.succ (Fin.succ_ne_zero i)
    rw [successor hw,sub_eq_zero] at h
    rw [h,ih,Fin.val_succ,Fin.val_castSucc,pow_succ',mul_assoc]

theorem threshold (hw : 3 ≤ w) (C : ℕ) :
    (∃ f, masks C (family w) 0 f ∧ pairing f (read (family w 0)) ≠ 0) ↔
      2*(w-1)*(w+1) ≤ C*w := by
  constructor
  · rintro ⟨f,hf,ne⟩
    rw [origin hw] at ne
    have h := hf.1 (P hw (Fin.last (w+1)))
    rw [forced hw hf,Fin.val_last,abs_mul,A,← pow_mul,abs_of_nonneg (by positivity)] at h
    apply (pow_le_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp
    exact (le_mul_of_one_le_right (by positivity) (show 1 ≤ |f (P hw 0)| by have := abs_pos.mpr ne; omega)).trans h
  · intro size
    let f : Quad w → ℤ := fun x =>
      if x.1.1.val ≤ w+1 ∧ x.1.2=0 ∧ x.2.1=0 ∧ x.2.2=0 then A w ^ x.1.1.val else 0
    have eval (j : Fin (w+2)) : f (P hw j) = A w ^ j.val := by
      simp [f,P,show j.val ≤ w+1 by omega]
    refine ⟨f,⟨?_,?_⟩,?_⟩
    · intro x
      unfold f
      split
      · next h =>
          rw [A,← pow_mul,abs_of_nonneg (by positivity)]
          exact pow_le_pow_right₀ (by decide) ((Nat.mul_le_mul_left _ h.1).trans size)
      · rw [abs_zero]; positivity
    · intro j ne
      obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ne
      rw [successor hw,eval,eval,Fin.val_succ,Fin.val_castSucc,pow_succ',sub_self]
    · rw [origin hw,eval]
      simp

end PrimeOrb.Chain
end
#print axioms PrimeOrb.Chain.legal
#print axioms PrimeOrb.Chain.origin
#print axioms PrimeOrb.Chain.successor
#print axioms PrimeOrb.Chain.forced
#print axioms PrimeOrb.Chain.threshold
