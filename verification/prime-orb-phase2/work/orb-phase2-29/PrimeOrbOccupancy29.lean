import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Integer occupancies and the geometric kernel

A last maximum of a twice summed discrepancy chooses a single center.
Every integer tent around it has a deficit. A finite recurrence combines
the tents into the geometric kernel without rounding or infinite series.
-/
namespace PrimeOrb.Occupancy
open Finset
variable {w r : ℕ}
set_option maxHeartbeats 1000000

/-- Twice the integrated excess, extended to all integer positions. -/
def score (v : Fin r → ℕ) (t : ℤ) :=
  2 * (∑ j, max (t - (v j : ℤ)) 0) - t*(t+1)

theorem right (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : r ≤ w)
    {t : ℤ} (ht : (w : ℤ) < t) : score v t < score v w := by
  have after (z : ℤ) (hz : (w : ℤ) ≤ z) :
      score v z = 2*((r : ℤ)*z - ∑ j, (v j : ℤ)) - z*(z+1) := by
    have eq (j : Fin r) : max (z - (v j : ℤ)) 0 = z - (v j : ℤ) :=
      max_eq_left (by have := hv j; omega)
    simp only [score,eq,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
  rw [after t ht.le,after w le_rfl]
  have := mul_pos (sub_pos.mpr ht) (show 0 < t+w+1-2*(r : ℤ) by omega)
  linarith

theorem last (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : r ≤ w) :
    ∃ i ≤ w, (∀ z : ℤ, score v z ≤ score v i) ∧
      ∀ z : ℤ, (i : ℤ) < z → score v z < score v i := by
  let S := range (w+1)
  have hz : 0 ∈ S := mem_range.mpr (Nat.succ_pos _)
  obtain ⟨a,ha,high⟩ := exists_max_image S (fun k => score v k) ⟨0,hz⟩
  let T := S.filter (fun k : ℕ => score v k = score v a)
  have nt : T.Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  let i := T.max' nt
  obtain ⟨hi,eq⟩ := mem_filter.mp (show i ∈ T from max'_mem T nt)
  have mid (z : ℤ) (hl : 0 ≤ z) (hu : z ≤ w) : z.toNat ∈ S := mem_range.mpr (by omega)
  have all (z : ℤ) : score v z ≤ score v i := by
    rw [eq]
    by_cases hn : z < 0
    · refine le_trans ?_ (high 0 hz)
      have e (j : Fin r) : max (z - (v j : ℤ)) 0 = 0 := max_eq_right (by omega)
      have f (j : Fin r) : max (0 - (v j : ℤ)) 0 = 0 := max_eq_right (by omega)
      simp only [score, Nat.cast_zero,e,f,sum_const_zero]
      have := mul_nonneg_of_nonpos_of_nonpos hn.le (show z+1 ≤ 0 by omega)
      linarith
    by_cases hb : (w : ℤ) < z
    · exact (right v hv hr hb).le.trans (high w (mem_range.mpr (by omega)))
    simpa only [Int.toNat_of_nonneg (le_of_not_gt hn)] using
      high z.toNat (mid z (by omega) (by omega))
  refine ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), all, fun z h => ?_⟩
  by_cases hb : (w : ℤ) < z
  · exact (right v hv hr hb).trans_le (all w)
  refine lt_of_le_of_ne (all z) (fun e => ?_)
  have hm : z.toNat ∈ T := mem_filter.mpr ⟨mid z (by omega) (by omega),
    by rw [Int.toNat_of_nonneg (by omega), e, eq]⟩
  have : z.toNat ≤ i := le_max' T _ hm
  omega

def dist (i j : ℕ) := i-j+(j-i)
def tent (h d : ℕ) : ℤ := max ((h:ℤ)-d) 0

theorem difference (v : Fin r → ℕ) (i h : ℕ) :
    score v ((i:ℤ)+h) + score v ((i:ℤ)-h) - 2*score v i =
      2*(∑ j, tent h (dist i (v j))) - 2*(h:ℤ)^2 := by
  have ht (j : Fin r) : tent h (dist i (v j)) =
      max ((i:ℤ)+h-v j) 0 + max ((i:ℤ)-h-v j) 0 - 2*max ((i:ℤ)-v j) 0 := by
    unfold tent dist
    omega
  simp only [score,ht,sum_sub_distrib,sum_add_distrib,← mul_sum]
  ring

theorem tents (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : r ≤ w) :
    ∃ i ≤ w, ∀ h : ℕ, 0 < h →
      (∑ j, tent h (dist i (v j))) ≤ (h : ℤ)^2 - 1 := by
  obtain ⟨i,hi,all,higher⟩ := last v hv hr
  refine ⟨i,hi,fun h hh => ?_⟩
  have p := higher ((i:ℤ)+h) (by omega)
  have q := all ((i:ℤ)-h)
  have e := difference v i h
  omega

/-- The geometrically weighted hit count truncated at radius h. -/
def hit (h d : ℕ) : ℤ := if d ≤ h then 4^(h-d) else 0

theorem recurrence (h d : ℕ) :
    hit (h+1) d - 4*hit h d = tent (h+2) d - 2*tent (h+1) d + tent h d := by
  unfold hit tent
  by_cases hd : d ≤ h
  · rw [ite_eq_left (by omega),ite_eq_left hd,
      show h+1-d = h-d+1 by omega,pow_succ]
    omega
  by_cases hd' : d = h+1
  · subst d
    rw [ite_eq_left le_rfl, Nat.sub_self,pow_zero,ite_eq_right (by omega)]
    omega
  rw [ite_eq_right (by omega),ite_eq_right hd]
  omega

def balance (d : Fin r → ℕ) (h : ℕ) :=
  (∑ j, hit h (d j)) - (∑ j, tent (h+1) (d j)) - 2*(∑ j, tent h (d j))

theorem step (d : Fin r → ℕ) (h : ℕ) :
    balance d (h+1) = 4*balance d h + 9*∑ j, tent h (d j) := by
  have eq := sum_congr (s₁ := univ) rfl (fun j _ => recurrence h (d j))
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at eq
  unfold balance
  linarith

theorem initial (d : Fin r → ℕ) : balance d 1 = 0 := by
  have e (j : Fin r) : hit 1 (d j) = tent 2 (d j) + 2 * tent 1 (d j) := by
    unfold hit tent
    by_cases h : d j ≤ 1
    · rw [ite_eq_left h]
      interval_cases e : d j <;> norm_num
    rw [ite_eq_right h]
    omega
  simp only [balance,e,sum_add_distrib,← mul_sum]
  ring

theorem comparison (d : Fin r → ℕ)
    (ht : ∀ h : ℕ, 0 < h → (∑ j, tent h (d j)) ≤ (h : ℤ)^2 - 1)
    (h : ℕ) (hh : 0 < h) :
    12*balance d h ≤ 11*(4:ℤ)^h - 36*(h:ℤ)^2 - 24*h + 16 := by
  induction h,hh using Nat.le_induction with
  | base => rw [initial]; norm_num
  | succ h hh ih =>
    rw [step,pow_succ,Nat.cast_succ]
    linarith [ht h hh]

theorem geometric (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : r ≤ w) (hw : 0 < w) :
    ∃ i ≤ w, 12*(∑ j, (4:ℕ)^(w - dist i (v j))) + 8 ≤ 11*4^w := by
  obtain ⟨i,hi,ht⟩ := tents v hv hr
  let d (j : Fin r) := dist i (v j)
  have a := comparison d ht w hw
  have q : 12*(∑ j, hit w (d j)) + 8 ≤ 11*(4:ℤ)^w := by
    have b := ht w hw
    have c := ht (w+1) (by omega)
    unfold balance d at a
    unfold d
    rw [Nat.cast_succ] at c
    linarith
  have bound (j : Fin r) : d j ≤ w := by
    have := hv j
    unfold d dist
    omega
  simp only [hit,ite_eq_left (bound _)] at q
  exact ⟨i,hi,by exact_mod_cast q⟩

end PrimeOrb.Occupancy
#print axioms PrimeOrb.Occupancy.last
#print axioms PrimeOrb.Occupancy.tents
#print axioms PrimeOrb.Occupancy.geometric
