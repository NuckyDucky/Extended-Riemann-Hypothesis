import PrimeOrbChain29

/-!
# A legal cycle with the same exact visibility threshold at every pivot

Each column reads one point with coefficient one and its predecessor with coefficient
minus 2^(2*(w-1)). The large coefficient comes entirely from counting
internal assignments with signed binary faces.
-/
noncomputable section
namespace PrimeOrb.Cycle
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {w : ℕ}

abbrev A := Chain.A

private def start (j : Fin (w+2)) (a : Label w) (i : Label (w-1)) (q : Label 1) : ℤ :=
  if q=0 then (if a.val=(j-1).val then 1 else 0)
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

abbrev P (hw : 3 ≤ w) := Chain.P hw
private theorem at_point (hw : 3 ≤ w) (x : Quad w) (j : Fin (w+2)) :
    x = P hw j ↔ x.1.1.val = j.val ∧ x.1.2 = 0 ∧ x.2.1 = 0 ∧ x.2.2 = 0 := by
  simp only [P,Chain.P,Prod.ext_iff,Fin.ext_iff]
  tauto

private theorem contract (hw : 3 ≤ w) (j : Fin (w+2)) (x : Quad w) :
    read (family w j) x =
      (if x.1.1.val=j.val ∧ x.1.2=0 ∧ x.2.1=0 ∧ x.2.2=0 then (1:ℤ) else 0) -
      (if x.1.1.val=(j-1).val ∧ x.1.2=0 ∧ x.2.1=0 ∧ x.2.2=0 then A w else 0) := by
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
  have diff : (j-1).val ≠ j.val := by

      intro e
      have h : j-1 = j := Fin.ext e
      have bad : (1 : Fin (w+2)) = 0 := sub_eq_self.mp h
      have eq := congrArg Fin.val bad
      simp at eq
  by_cases ha : a.val=j.val
  · simp [start,stop,diff.symm,ha]
  by_cases hp : a.val=(j-1).val
  · simp [start,stop,diff,hp,A,Chain.A,two_mul,pow_add]
  · simp [start,stop,hp,ha]

theorem paired (hw : 3 ≤ w) (f : Quad w → ℤ) (j : Fin (w+2)) :
    pairing f (read (family w j)) = f (P hw j) - A w * f (P hw (j-1)) := by
  have eq (x : Quad w) : read (family w j) x =
      (if x=P hw j then (1:ℤ) else 0) -
      (if x=P hw (j-1) then A w else 0) := by
    rw [contract hw]
    simp [at_point]
  simp only [pairing,eq,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
    sum_ite_eq',mem_univ,ite_true]
  rw [mul_comm (A w)]

private theorem back (p : Fin (w+2)) (i : Fin (w+1)) :
    p + i.succ - 1 = p + i.castSucc := by
  rw [← Fin.coeSucc_eq_succ, ← add_assoc, add_sub_cancel_right]

theorem forced (hw : 3 ≤ w) {C : ℕ} {p : Fin (w+2)} {f : Quad w → ℤ}
    (hf : masks C (family w) p f) (n : Fin (w+2)) :
    f (P hw (p+n)) = A w ^ n.val * f (P hw p) := by
  induction n using Fin.induction with
  | zero => simp
  | succ i ih =>
    have h := hf.2 (p + i.succ) (by simp)
    rw [paired hw,back,sub_eq_zero] at h
    rw [h,ih,Fin.val_succ,Fin.val_castSucc,pow_succ',mul_assoc]

theorem response (hw : 3 ≤ w) {C : ℕ} {p : Fin (w+2)} {f : Quad w → ℤ}
    (hf : masks C (family w) p f) :
    pairing f (read (family w p)) = (1 - A w ^ (w+2)) * f (P hw p) := by
  have wrap : p - 1 = p + Fin.last (w+1) := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_assoc,Fin.last_add_one,add_zero]
  rw [paired hw,wrap,forced hw hf,Fin.val_last,sub_mul,one_mul,
    pow_succ' (A w) (w+1),mul_assoc]

theorem threshold (hw : 3 ≤ w) (p : Fin (w+2)) (C : ℕ) :
    (∃ f, masks C (family w) p f ∧ pairing f (read (family w p)) ≠ 0) ↔
      2*(w-1)*(w+1) ≤ C*w := by
  constructor
  · rintro ⟨f,hf,ne⟩
    rw [response hw hf] at ne
    have hn : f (P hw p) ≠ 0 := right_ne_zero_of_mul ne
    have h := hf.1 (P hw (p+Fin.last (w+1)))
    rw [forced hw hf,Fin.val_last,abs_mul,A,Chain.A,← pow_mul,abs_of_nonneg (by positivity)] at h
    apply (pow_le_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp
    exact (le_mul_of_one_le_right (by positivity)
      (show 1 ≤ |f (P hw p)| by have := abs_pos.mpr hn; omega)).trans h
  · intro size
    let f : Quad w → ℤ := fun x =>
      if h : x.1.1.val < w+2 ∧ x.1.2=0 ∧ x.2.1=0 ∧ x.2.2=0
      then A w ^ ((⟨x.1.1.val,h.1⟩ : Fin (w+2)) - p).val else 0
    have eval (n : Fin (w+2)) : f (P hw (p+n)) = A w ^ n.val := by
      simp [f,P,Chain.P]
    have hf : masks C (family w) p f := by
      constructor
      · intro x
        unfold f
        split
        · next h =>
            rw [A,Chain.A,← pow_mul,abs_of_nonneg (by positivity)]
            apply pow_le_pow_right₀ (by decide)
            exact (Nat.mul_le_mul_left _ (show ((⟨x.1.1.val,h.1⟩ : Fin (w+2)) - p).val ≤ w+1
              by omega)).trans size
        · rw [abs_zero]; positivity
      · intro j ne
        obtain ⟨i,hi⟩ := Fin.exists_succ_eq_of_ne_zero (sub_ne_zero.mpr ne)
        have he : j = p + i.succ := by rw [hi, add_sub_cancel]
        rw [he,paired hw,back,eval,eval,Fin.val_succ,Fin.val_castSucc,pow_succ',sub_self]
    refine ⟨f,hf,?_⟩
    have base : f (P hw p) = 1 := by simpa using eval 0
    have high : 1 < A w := one_lt_pow₀ (by decide : (1:ℤ)<2) (by omega : 2*(w-1) ≠ 0)
    rw [response hw hf,base,mul_one]
    exact sub_ne_zero.mpr (one_lt_pow₀ high (by omega : w+2 ≠ 0)).ne

end PrimeOrb.Cycle
end
#print axioms PrimeOrb.Cycle.legal
#print axioms PrimeOrb.Cycle.paired
#print axioms PrimeOrb.Cycle.forced
#print axioms PrimeOrb.Cycle.response
#print axioms PrimeOrb.Cycle.threshold

