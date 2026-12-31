import PrimeOrbCycleArea29

/- §7. Strengthen PrimeOrb.Cycle.threshold to every integer height.
The attaining function is adapted from PrimeOrbCycle29.lean:132–156,
and the lower bound uses the checked recurrence. -/
noncomputable section
namespace PrimeOrb.Cycle
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle
open scoped Classical
set_option maxHeartbeats 1600000
variable {w : ℕ}

theorem arbitrary_height (hw : 3 ≤ w) (p : Fin (w+2)) (H : ℕ) :
    (∃ f : Quad w → ℤ, (∀ x, |f x| ≤ (H:ℤ)) ∧
      (∀ i, i ≠ p → pairing f (read (family w i)) = 0) ∧
      pairing f (read (family w p)) ≠ 0) ↔
      (2:ℕ)^(2*(w-1)*(w+1)) ≤ H := by
  constructor
  · rintro ⟨f,hb,hkill,ne⟩
    have hf : masks H (family w) p f := by
      refine ⟨fun i => (hb i).trans ?_,hkill⟩
      have h : H ≤ (2:ℕ)^(H*w) := (Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right H (by omega)))
      exact_mod_cast h
    rw [response hw hf] at ne
    have hn : f (P hw p) ≠ 0 := right_ne_zero_of_mul ne
    have h := hb (P hw (p+Fin.last (w+1)))
    rw [forced hw hf,Fin.val_last,abs_mul,A,Chain.A,← pow_mul,abs_of_nonneg (by positivity)] at h
    have lb : 1 ≤ |f (P hw p)| := Int.one_le_abs hn
    have hh := (le_mul_of_one_le_right (by positivity) lb).trans h
    exact_mod_cast hh
  · intro size
    let f : Quad w → ℤ := fun x =>
      if h : x.1.1.val < w+2 ∧ x.1.2=0 ∧ x.2.1=0 ∧ x.2.2=0
      then A w ^ ((⟨x.1.1.val,h.1⟩ : Fin (w+2)) - p).val else 0
    have ev (n : Fin (w+2)) : f (P hw (p+n)) = A w ^ n.val := by
      simp [f,P,Chain.P]
    have back (i : Fin (w+1)) : p + i.succ - 1 = p + i.castSucc := by
      rw [← Fin.coeSucc_eq_succ, ← add_assoc, add_sub_cancel_right]
    refine ⟨f,?_,?_,?_⟩
    · intro x
      unfold f
      split
      · next h =>
          rw [A,Chain.A,← pow_mul,abs_of_nonneg (by positivity)]
          have le : ((⟨x.1.1.val,h.1⟩ : Fin (w+2)) - p).val ≤ w+1 := by omega
          exact (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (Nat.mul_le_mul_left _ le)).trans
            (by exact_mod_cast size)
      · rw [abs_zero]; positivity
    · intro j ne
      obtain ⟨i,hi⟩ := Fin.exists_succ_eq_of_ne_zero (sub_ne_zero.mpr ne)
      have he : j = p + i.succ := by rw [hi, add_sub_cancel]
      rw [he,paired hw,back,ev,ev,Fin.val_succ,Fin.val_castSucc,pow_succ',sub_self]
    · have wrap : p - 1 = p + Fin.last (w+1) := by
        apply sub_eq_iff_eq_add.mpr
        rw [add_assoc,Fin.last_add_one,add_zero]
      have base : f (P hw p) = 1 := by simpa using ev 0
      have high : 1 < A w := one_lt_pow₀ (by decide : (1:ℤ)<2) (by omega : 2*(w-1) ≠ 0)
      rw [paired hw,base,wrap,ev,Fin.val_last,← pow_succ']
      exact sub_ne_zero.mpr (one_lt_pow₀ high (by omega : w+1+1 ≠ 0)).ne

theorem pivotcost (hw : 3 ≤ w) :
    ∃ t : Fin (w+2) → Term w, (∀ j, Binary (t j)) ∧ Separates 0 t ∧
      ∀ (p : Fin (w+2)) (H : ℕ),
      (∃ f : Quad w → ℤ, (∀ x, |f x| ≤ (H:ℤ)) ∧
        (∀ i, i ≠ p → pairing f (read (t i)) = 0) ∧
        pairing f (read (t p)) ≠ 0) ↔
        (2:ℕ)^(2*(w-1)*(w+1)) ≤ H :=
  ⟨family w, legal hw, unit_separator hw, arbitrary_height hw⟩

#print axioms legal
#print axioms unit_separator
#print axioms arbitrary_height
#print axioms pivotcost
end PrimeOrb.Cycle
end

