import Orbit31
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

noncomputable section
namespace E31.Orbit
open Finset FieldTarget.CylinderThesis.Ellipse

theorem paired_lift (k a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 23^k) (j : ℕ) :
    missing (M (11*23^j*a)) ∨ missing (M (11*23^j*b)) := by
  induction k generalizing a b j with
  | zero => rw [pow_zero] at hab; omega
  | succ k ih =>
    rw [pow_succ'] at hab
    by_cases h : 23 ∣ a
    · obtain ⟨u,rfl⟩ := h
      obtain ⟨v,rfl⟩ := (show 23 ∣ b by omega)
      have he : u + v = 23^k := by omega
      have H := ih u v (by omega) (by omega) he (j+1)
      rw [show 11*23^j*(23*u) = 11*23^(j+1)*u by ring,
        show 11*23^j*(23*v) = 11*23^(j+1)*v by ring]
      exact H
    · apply ramified_pair
      · exact (ZMod.natCast_eq_zero_iff _ _).not.mpr h
      · rw [← add_eq_zero_iff_eq_neg,← Nat.cast_add,add_comm b a,hab,ZMod.natCast_eq_zero_iff]
        exact dvd_mul_right _ _

theorem paired_cycle (k n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (h : n+m = 11*23^k) : missing (M n) ∨ missing (M m) := by
  by_cases hd : 11 ∣ n
  · obtain ⟨a,rfl⟩ := hd
    obtain ⟨b,rfl⟩ := (show 11 ∣ m by omega)
    simpa using paired_lift k a b (by omega) (by omega) (by omega) 0
  · exact (paired_residue n m (by omega) (by omega)).2

private theorem split_blocks (d : ℕ) (hd : 0 < d) (f g p : ℕ → ℕ)
    (hp : ∀ q i : ℕ, i < d-1 → p i ≤ f (q*d+i))
    (hg : ∀ q : ℕ, g q ≤ f (q*d+(d-1))) (n : ℕ) :
    (n/d)*(∑ i ∈ range (d-1), p i) + (∑ i ∈ range (n/d), g i) +
      (∑ i ∈ range (n%d), p i) ≤ ∑ i ∈ range n, f i := by
  have aux (q : ℕ) : q*(∑ i ∈ range (d-1), p i) + (∑ i ∈ range q, g i) ≤
      ∑ i ∈ range (q*d), f i := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul,Nat.succ_mul,sum_range_succ,sum_range_add]
      have hlast : (∑ i ∈ range d, f (q*d+i)) =
          (∑ i ∈ range (d-1), f (q*d+i)) + f (q*d+(d-1)) := by
        simpa only [Nat.sub_add_cancel hd] using
          sum_range_succ (fun i => f (q*d+i)) (d-1)
      rw [hlast]
      have hi : (∑ i ∈ range (d-1), p i) ≤ ∑ i ∈ range (d-1), f (q*d+i) :=
        sum_le_sum fun i hi => hp q i (mem_range.mp hi)
      have hq := hg q
      omega
  conv_rhs => rw [show n = n/d*d+n%d by rw [Nat.div_add_mod' n d]]
  rw [sum_range_add]
  exact Nat.add_le_add (aux _) (sum_le_sum fun i hi => hp _ i
    (by have := Nat.mod_lt n hd; have := mem_range.mp hi; omega))

private def hit (n : ℕ) : ℕ := by
  classical
  exact if missing (M n) then 1 else 0

private def layer (k i : ℕ) := hit (11*23^k*(i+1))
private def pos23 (i : ℕ) : ℕ :=
  if i+1 ∈ ([1,2,3,4,6,8,9,12,13,16,18] : List ℕ) then 1 else 0
private def pos11 (i : ℕ) : ℕ :=
  if i+1 ∈ ([3,4,6,9,10] : List ℕ) then 1 else 0

private theorem pos23_ok : ∀ i : Fin 22, pos23 i.val = 1 →
    ((i.val+1:ℕ) : ZMod 23) ≠ 0 ∧ (∃ u : ZMod 23, u^2 = ((i.val+1:ℕ):ZMod 23)) := by
  decide +kernel

private theorem prefix23 : ∀ r : Fin 23, r.val ≤ 2 * ∑ i ∈ range r.val, pos23 i := by
  decide +kernel

private theorem prefix11 : ∀ r : Fin 11, r.val ≤ 2 * (∑ i ∈ range r.val, pos11 i) + 2 := by
  decide +kernel

private theorem layer_hits (k q i : ℕ) (hi : i < 22) :
    pos23 i ≤ layer k (q*23+i) := by
  have hx : pos23 i = 0 ∨ pos23 i = 1 := by unfold pos23; split <;> simp
  rcases hx with h|h
  · rw [h]; omega
  obtain ⟨hn,hs⟩ := pos23_ok ⟨i,hi⟩ h
  have he : ((q*23+i+1 : ℕ):ZMod 23) = ((i+1:ℕ):ZMod 23) := by
    push_cast
    rw [show (23:ZMod 23)=0 by decide]
    ring
  have hm := ramified_missing k (q*23+i+1) (by rw [he]; exact hn) (by rw [he]; exact hs)
  simp [h,layer,hit,hm]

theorem layer_half (n k : ℕ) : n ≤ 2*(∑ i ∈ range n, layer k i) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases h : n = 0
    · simp [h]
    have hq := ih (n/23) (by omega) (k+1)
    have hg (q : ℕ) : layer (k+1) q ≤ layer k (q*23+(23-1)) := by
      unfold layer
      rw [show 11*23^k*(q*23+(23-1)+1) = 11*23^(k+1)*(q+1) by norm_num; ring]
    have hfull := split_blocks 23 (by decide) (layer k) (layer (k+1)) pos23 (layer_hits k) hg n
    rw [show (∑ i ∈ range (23-1), pos23 i) = 11 by decide +kernel] at hfull
    have hr : n%23 ≤ 2 * ∑ i ∈ range (n%23), pos23 i := prefix23 ⟨n%23, by omega⟩
    omega

private theorem first_hits (q i : ℕ) (hi : i < 10) :
    pos11 i ≤ hit (q*11+i+1) := by
  by_cases h : i+1 ∈ ([3,4,6,9,10] : List ℕ)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    have hm := blocked_missing (q*11+i+1) (by unfold blocked; omega)
    simp [hit,hm,pos11]
    split <;> omega
  · simp [pos11,h]

theorem prefix_half (n : ℕ) : n ≤ 2*(∑ i ∈ range n, hit (i+1)) + 2 := by
  have hg (q : ℕ) : layer 0 q ≤ hit (q*11+(11-1)+1) := by
    unfold layer
    rw [show 11*23^0*(q+1) = q*11+(11-1)+1 by norm_num; ring]
  have hfull := split_blocks 11 (by decide) (fun i => hit (i+1)) (layer 0) pos11 first_hits hg n
  rw [show (∑ i ∈ range (11-1), pos11 i) = 5 by decide +kernel] at hfull
  have hr : n%11 ≤ 2 * (∑ i ∈ range (n%11), pos11 i) + 2 := prefix11 ⟨n%11, by omega⟩
  have hq := layer_half (n/11) 0
  omega

open scoped Classical in
theorem missing_count (X : ℕ) :
    X ≤ 2*((Icc 1 X).filter fun n => missing (M n)).card + 2 := by
  have he : ((Icc 1 X).filter fun n => missing (M n)).card = ∑ i ∈ range X, hit (i+1) := by
    rw [card_filter, ← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
    simp [hit,add_comm]
  rw [he]
  exact prefix_half X

#print axioms paired_cycle
#print axioms layer_half
#print axioms missing_count
end E31.Orbit
