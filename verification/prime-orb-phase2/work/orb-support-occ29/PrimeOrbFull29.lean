import PrimeOrbOccupancy29

/-!
# The occupancy threshold

At exactly w + 1 columns the two rightmost scores coincide. A maximum
at w controls a one-sided tent, with an extra saving if w is unoccupied.
-/
namespace PrimeOrb.Occupancy
open Finset
variable {w r : ℕ}
set_option maxHeartbeats 1000000

theorem plateau (v : Fin (w+1) → ℕ) (hv : ∀ j, v j ≤ w) (h : ℕ) :
    score v ((w:ℤ)+h) = score v w + h - (h:ℤ)^2 := by
  have eq (j : Fin (w+1)) :
      max ((w:ℤ)+h-v j) 0 = max ((w:ℤ)-v j) 0 + h := by
    have := hv j
    omega
  simp only [score,eq,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_succ]
  ring

theorem full_tents (v : Fin (w+1) → ℕ) (hv : ∀ j, v j ≤ w) :
    (∃ i ≤ w, ∀ h : ℕ, 0 < h →
      (∑ j, tent h (dist i (v j))) ≤ (h : ℤ)^2 - 1) ∨
    (∀ h : ℕ, 2*(∑ j, tent h (w-v j)) ≤ (h:ℤ)*(h+1)) := by
  obtain ⟨i,hi,all,higher⟩ :=
    last (w := w+1) v (fun j => Nat.le_succ_of_le (hv j)) le_rfl
  by_cases small : i ≤ w
  · left
    refine ⟨i,small,fun h hh => ?_⟩
    have p := higher ((i:ℤ)+h) (by omega)
    have q := all ((i:ℤ)-h)
    have e := difference v i h
    omega
  right
  have ie : (i:ℤ) = w + (1:ℕ) := by omega
  have high : score v i = score v w := by
    rw [ie,plateau v hv 1]
    norm_num
  intro h
  have q := all ((w:ℤ)-h)
  rw [high] at q
  have ed (j : Fin (w+1)) : dist w (v j) = w-v j := by
    have := hv j
    unfold dist
    omega
  have e := difference v w h
  simp only [ed,plateau v hv h] at e
  linarith

/-- The initial radius determines the coefficient of the geometric term.
The same induction applies from radius one and radius two. -/
theorem half_comparison (d : Fin r → ℕ)
    (ht : ∀ h : ℕ, 2*(∑ j, tent h (d j)) ≤ (h:ℤ)*(h+1))
    (a : ℕ) (C : ℤ)
    (ha : 12*balance d a ≤ C*4^a - 18*(a:ℤ)^2 - 30*a - 16)
    (h : ℕ) (hh : a ≤ h) :
    12*balance d h ≤ C*4^h - 18*(h:ℤ)^2 - 30*h - 16 := by
  induction h,hh using Nat.le_induction with
  | base => exact ha
  | succ h hh ih =>
    rw [step,pow_succ,Nat.cast_succ]
    linarith [ht h]

theorem half_kernel (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w)
    (ht : ∀ h : ℕ, 2*(∑ j, tent h (w-v j)) ≤ (h:ℤ)*(h+1))
    (a : ℕ) (C : ℕ)
    (ha : 12*balance (fun j => w-v j) a ≤ (C:ℤ)*4^a - 18*(a:ℤ)^2 - 30*a - 16)
    (hw : a ≤ w) :
    12*(∑ j, (4:ℕ)^(v j)) + 4 ≤ C*4^w := by
  let d (j : Fin r) := w-v j
  have p := half_comparison d ht a C ha w hw
  have q : 12*(∑ j, hit w (d j)) + 4 ≤ (C:ℤ)*4^w := by
    have b := ht w
    have c := ht (w+1)
    rw [Nat.cast_succ] at c
    unfold balance d at p
    unfold d
    linarith
  have eq (j : Fin r) : hit w (d j) = (4:ℤ)^v j := by
    unfold hit d
    rw [ite_eq_left (Nat.sub_le _ _),Nat.sub_sub_self (hv j)]
  simp only [eq] at q
  exact_mod_cast q

theorem half_total (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w)
    (ht : ∀ h : ℕ, 2*(∑ j, tent h (w-v j)) ≤ (h:ℤ)*(h+1))
    (hw : 0 < w) : 3*(∑ j, (4:ℕ)^(v j)) + 1 ≤ 4*4^w := by
  have p := half_kernel v hv ht 1 16 (by rw [initial]; norm_num) hw
  omega

theorem half_empty (v : Fin (w+1) → ℕ) (hv : ∀ j, v j ≤ w)
    (ht : ∀ h : ℕ, 2*(∑ j, tent h (w-v j)) ≤ (h:ℤ)*(h+1))
    (hw : 0 < w) (hn : ¬∃ j, v j = w) :
    12*(∑ j, (4:ℕ)^(v j)) + 8 ≤ 11*4^w := by
  have lt (j : Fin (w+1)) : v j < w :=
    lt_of_le_of_ne (hv j) (fun e => hn ⟨j,e⟩)
  by_cases hw' : w = 1
  · subst w
    have zero (j : Fin (1+1)) : v j = 0 := by have := lt j; omega
    simp [zero]
  have empty (j : Fin (w+1)) : tent 1 (w-v j) = 0 := by
    have := lt j
    unfold tent
    omega
  have p := half_kernel v hv ht 2 10 (by
    rw [show 2 = 1+1 by rfl,step,initial]
    norm_num [empty]) (by omega)
  have pw : (4:ℕ)^1 ≤ 4^w := Nat.pow_le_pow_right (by decide) hw
  norm_num at pw
  omega

theorem full (v : Fin (w+1) → ℕ) (hv : ∀ j, v j ≤ w) (hw : 0 < w) :
    (∃ i ≤ w, 12*(∑ j, (4:ℕ)^(w - dist i (v j))) + 8 ≤ 11*4^w) ∨
    ((∃ j, v j = w) ∧ 3*(∑ j, (4:ℕ)^(v j)) ≤ 4*4^w) := by
  rcases full_tents v hv with ⟨i,hi,ht⟩ | ht
  · left
    let d (j : Fin (w+1)) := dist i (v j)
    have a := comparison d ht w hw
    have q : 12*(∑ j, hit w (d j)) + 8 ≤ 11*(4:ℤ)^w := by
      have b := ht w hw
      have c := ht (w+1) (by omega)
      unfold balance d at a
      unfold d
      rw [Nat.cast_succ] at c
      linarith
    have bound (j : Fin (w+1)) : d j ≤ w := by
      have := hv j
      unfold d dist
      omega
    simp only [hit,ite_eq_left (bound _)] at q
    exact ⟨i,hi,by exact_mod_cast q⟩
  by_cases hitw : ∃ j, v j = w
  · exact Or.inr ⟨hitw,by have := half_total v hv ht hw; omega⟩
  have ed (j : Fin (w+1)) : w - dist w (v j) = v j := by
    have := hv j
    unfold dist
    omega
  refine Or.inl ⟨w,le_rfl,?_⟩
  simp only [ed]
  exact half_empty v hv ht hw hitw

end PrimeOrb.Occupancy
#print axioms PrimeOrb.Occupancy.full_tents
#print axioms PrimeOrb.Occupancy.half_total
#print axioms PrimeOrb.Occupancy.half_empty
#print axioms PrimeOrb.Occupancy.full
