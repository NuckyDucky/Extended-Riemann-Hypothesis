import EllipseCRT30
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

noncomputable section
namespace E31
open Finset EllipseCRT30

def normRow (s k : ℤ) : ℤ := if s % 2 = 0 then (s/2+1+2*k)^2+(s/2+1+2*k)*(s/2)+6*(s/2)^2 else 2*(s+k)^2+(s+k)*(-k)+3*(-k)^2
def row (h : ℤ → ℂ) (s k : ℤ) : ℂ := if s % 2 = 0 then h (normRow s k) else -h (normRow s k)
def mean (c : ℕ) (w : ℤ → ℂ) : ℂ := (∑ k ∈ range c, w k) / c

variable {c : ℕ} {h : ℤ → ℂ}

theorem periodic_eq_cast (hp : Function.Periodic h (c : ℤ)) {a b : ℤ}
    (he : (a : ZMod c) = (b : ZMod c)) : h a = h b := by
  obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b c).mp he
  rw [show b = a + n * (c : ℤ) by rw [mul_comm, ← hn]; ring]
  exact (hp.int_mul n a).symm

theorem row_periodic (hp : Function.Periodic h (c : ℤ)) (s : ℤ) :
    Function.Periodic (row h s) (c : ℤ) := by
  intro k
  have e : h (normRow s (k+c)) = h (normRow s k) := by
    apply periodic_eq_cast hp
    unfold normRow
    split <;> simp
  simp only [row, e]

theorem row_periodic_s (hp : Function.Periodic h (c : ℤ)) (s : ℤ) :
    row h (s+2*c) = row h s := by
  funext k
  have e₁ : (s+2*c)%2 = s%2 := by omega
  have e₂ : (s+2*c)/2 = s/2+c := by omega
  have e : h (normRow (s+2*c) k) = h (normRow s k) := by
    apply periodic_eq_cast hp
    simp only [normRow, e₁, e₂]
    split <;> simp
  simp only [row, e₁, e]

theorem mean_periodic (hp : Function.Periodic h (c : ℤ)) :
    Function.Periodic (fun s => mean c (row h s)) (2 * (c : ℤ)) := by
  intro s
  exact congrArg (mean c) (row_periodic_s hp s)

theorem row_norm (hb : ∀ n, ‖h n‖ ≤ 1) (s k : ℤ) : ‖row h s k‖ ≤ 1 := by
  unfold row
  split <;> simpa using hb (normRow s k)

theorem mean_norm (hc : 0 < c) (hb : ∀ n, ‖h n‖ ≤ 1) (s : ℤ) :
    ‖mean c (row h s)‖ ≤ 1 := by
  rw [mean, Complex.norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr hc), one_mul]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (s := range c) (fun k _ => row_norm hb s k)).trans ?_
  simp

private theorem pair_sum (f : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range (2*n), f i) = ∑ i ∈ range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

variable [NeZero c]

private theorem sum_mod (f : ZMod c → ℂ) :
    (∑ i ∈ range c, f i) = ∑ i : ZMod c, f i := by
  refine sum_bij' (fun i _ => (i : ZMod c)) (fun j _ => j.val) (by simp)
    (fun j _ => mem_range.mpr j.val_lt) ?_ (fun j _ => ZMod.natCast_zmod_val j) (by simp)
  exact fun i hi => ZMod.val_natCast_of_lt (mem_range.mp hi)

private theorem double_mod (f : ZMod c → ℂ) :
    (∑ i : ZMod c, (f (2*i) + f (2*i+1))) = 2 * ∑ i : ZMod c, f i := by
  rw [← sum_mod (fun i : ZMod c => f (2*i) + f (2*i+1)), ← sum_mod f, two_mul]
  have e := pair_sum (fun i => f i) c
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at e
  rw [← e, two_mul, sum_range_add]
  simp

private theorem pos_grid (f : ZMod c × ZMod c → ℂ) :
    (∑ j : ZMod c, ∑ k : ZMod c, (f (j+2*k,j) + f (j+(2*k+1),j))) =
    2 * ∑ p, f p := by
  rw [Fintype.sum_prod_type, sum_comm (f := fun i j => f (i,j)), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [double_mod (fun x => f (j+x,j))]
  exact congrArg (fun z : ℂ => 2*z) (Equiv.sum_comp (Equiv.addLeft j) (fun x => f (x,j)))

private theorem neg_grid (f : ZMod c × ZMod c → ℂ) :
    (∑ j : ZMod c, ∑ k : ZMod c, (f (2*j+k,-k) + f (2*j+1+k,-k))) =
    2 * ∑ p, f p := by
  rw [sum_comm, Fintype.sum_prod_type, sum_comm (f := fun i j => f (i,j)),
    ← Equiv.sum_comp (Equiv.neg (ZMod c)) (fun y => ∑ x : ZMod c, f (x,y)), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [double_mod (fun x => f (x+k,-k))]
  exact congrArg (fun z : ℂ => 2*z) (Equiv.sum_comp (Equiv.addRight k) (fun x => f (x,-k)))

private theorem grid_cancel (F : ZMod c → ℂ) :
    (∑ j : ZMod c, ∑ k : ZMod c,
      (F (Q0 (j+1+2*k,j)) + -F (Q1 (2*j+1+k,-k)))) = 0 := by
  obtain ⟨e, he⟩ := residue_equiv c (Nat.pos_of_ne_zero (NeZero.ne _))
  have eq : (∑ p : ZMod c × ZMod c, F (Q0 p)) = ∑ p : ZMod c × ZMod c, F (Q1 p) :=
    Fintype.sum_equiv e.symm _ _ fun p => by rw [← he, e.apply_symm_apply]
  have E := (pos_grid (fun p => F (Q0 p))).trans ((congrArg (fun z : ℂ => 2*z) eq).trans
    (neg_grid (fun p => F (Q1 p))).symm)
  have iden (j k : ZMod c) : Q0 (j+2*k,j) = Q1 (2*j+k,-k) := by
    unfold Q0 Q1
    ring
  have sh (j k : ZMod c) : j+(2*k+1) = j+1+2*k := by ring
  simp only [iden, sh, sum_add_distrib] at E
  simp only [sum_add_distrib, sum_neg_distrib, add_neg_cancel, add_left_cancel E]

omit [NeZero c] in
theorem mean_sum_zero (hc : 0 < c) (hp : Function.Periodic h (c : ℤ)) :
    (∑ s ∈ range (2*c), mean c (row h s)) = 0 := by
  let : NeZero c := ⟨hc.ne'⟩
  let F : ZMod c → ℂ := fun x => h x.val
  have hf (a : ℤ) : h a = F (a : ZMod c) := by
    unfold F
    apply periodic_eq_cast hp
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  let G : ZMod c → ZMod c → ℂ := fun j k =>
    F (Q0 (j+1+2*k,j)) + -F (Q1 (2*j+1+k,-k))
  have P (j k : ℕ) : row h (↑(2*j : ℕ)) k + row h (↑(2*j+1 : ℕ)) k = G j k := by
    have he : (↑(2*j : ℕ) : ℤ) % 2 = 0 := by omega
    have ho : (↑(2*j+1 : ℕ) : ℤ) % 2 ≠ 0 := by omega
    have hd : (↑(2*j : ℕ) : ℤ) / 2 = j := by omega
    simp only [row, normRow, he, ho, ite_true, ite_false, hd, hf, G, Q0, Q1]
    push_cast
    rfl
  unfold mean
  rw [← sum_div, pair_sum]
  simp_rw [← sum_add_distrib, P]
  have R (j : ℕ) := sum_mod (G j)
  simp_rw [R]
  rw [sum_mod (fun j => ∑ k : ZMod c, G j k), show (∑ j, ∑ k, G j k) = 0 from grid_cancel F,
    zero_div]

#print axioms periodic_eq_cast
#print axioms row_periodic
#print axioms row_periodic_s
#print axioms mean_periodic
#print axioms row_norm
#print axioms mean_norm
#print axioms mean_sum_zero
end E31


