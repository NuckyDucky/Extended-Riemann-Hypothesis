import EllipseCycle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import EllipseCRT30
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

/- From rows/Rows31.lean -/
noncomputable section
namespace E31
open Finset FieldTarget.CylinderThesis.Ellipse

def normRow (s k : ℤ) : ℤ := if s % 2 = 0 then (s/2+1+2*k)^2+(s/2+1+2*k)*(s/2)+6*(s/2)^2 else 2*(s+k)^2+(s+k)*(-k)+3*(-k)^2
def row (h : ℤ → ℂ) (s k : ℤ) : ℂ := if s % 2 = 0 then h (normRow s k) else -h (normRow s k)
def len (X : ℝ) (s : ℤ) : ℝ := Real.sqrt (X - 23*(s:ℝ)^2/16)

theorem row_identity (s k : ℤ) :
    16 * normRow s k = (3*s + (if s%2 = 0 then 4 else 0) + 8*k)^2 + 23*s^2 := by
  by_cases hs : s % 2 = 0
  · simp only [normRow, ite_eq_left hs]
    generalize he : s / 2 = u
    rw [show s = 2*u by omega]
    ring
  · simp only [normRow, ite_eq_right hs]
    ring

theorem normRow_pos (s k : ℤ) : 0 < normRow s k := by
  have h := row_identity s k
  by_cases hs : s = 0
  · subst s
    norm_num at h
    have hk : 4 + 8*k ≠ 0 := by omega
    nlinarith [sq_pos_of_ne_zero hk]
  · nlinarith [sq_pos_of_ne_zero hs, sq_nonneg (3*s + (if s%2 = 0 then 4 else 0) + 8*k)]



private theorem shared (n : ℤ) :
    ((finB n).toFinset.filter fun p => (p.1+p.2)%2 = 0).card =
    ((finA n).toFinset.filter fun p => (p.1+p.2)%2 = 0).card := by
  refine card_bij (fun p _ => ((p.1-3*p.2)/2,(p.1+p.2)/2)) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    simp only [mem_filter,Set.Finite.mem_toFinset,shell,Set.mem_ofPred_eq,A,B] at h ⊢
    obtain ⟨rfl,h⟩ := h
    refine ⟨?_, by omega⟩
    generalize hu : (x-3*y)/2 = u
    generalize hv : (x+y)/2 = v
    rw [show u = 2*x-3*v by omega, show y = 2*v-x by omega]
    ring
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
    simp only [mem_filter, Prod.mk.injEq] at hx hu he ⊢
    omega
  · rintro ⟨u,v⟩ h
    simp only [mem_filter,Set.Finite.mem_toFinset,shell,Set.mem_ofPred_eq,A] at h
    obtain ⟨rfl,h⟩ := h
    refine ⟨((u+3*v)/2,(v-u)/2), ?_, Prod.ext (by change ((u+3*v)/2-3*((v-u)/2))/2 = u; omega)
      (by change ((u+3*v)/2+(v-u)/2)/2 = v; omega)⟩
    simp only [mem_filter,Set.Finite.mem_toFinset,shell,Set.mem_ofPred_eq,B]
    refine ⟨?_, by omega⟩
    generalize hx : (u+3*v)/2 = x
    generalize hy : (v-u)/2 = y
    rw [show u = 2*x-3*v by omega, show y = 2*v-x by omega]
    ring

private theorem plus (T : Finset Grid) (n : ℤ)
    (cover : ∀ s k, normRow s k = n → (s,k) ∈ T) :
    (T.filter fun p => normRow p.1 p.2 = n ∧ p.1%2 = 0).card =
    ((finA n).toFinset.filter fun p => ¬ (p.1+p.2)%2 = 0).card := by
  refine card_bij (fun p _ => (p.1/2 + 1 + 2*p.2, p.1/2)) ?_ ?_ ?_
  · rintro ⟨s,k⟩ h
    simp only [mem_filter] at h
    simp only [mem_filter,Set.Finite.mem_toFinset,shell,Set.mem_ofPred_eq,A]
    exact ⟨by simpa only [normRow,ite_eq_left h.2.2] using h.2.1, by omega⟩
  · rintro ⟨s,k⟩ hs ⟨t,l⟩ ht he
    simp only [mem_filter, Prod.mk.injEq] at hs ht he ⊢
    omega
  · rintro ⟨x,y⟩ h
    simp only [mem_filter,Set.Finite.mem_toFinset,shell,Set.mem_ofPred_eq,A] at h
    have he : normRow (2*y) ((x-y-1)/2) = n := by
      rw [normRow, ite_eq_left (show (2*y)%2 = 0 by omega), show 2*y/2 = y by omega,
        show y+1+2*((x-y-1)/2) = x by omega]
      exact h.1
    refine ⟨(2*y,(x-y-1)/2),mem_filter.mpr ⟨cover _ _ he, he, ?_⟩,?_⟩
    · change (2*y)%2 = 0
      omega
    · simp only [Prod.mk.injEq]
      omega

private theorem minus (T : Finset Grid) (n : ℤ)
    (cover : ∀ s k, normRow s k = n → (s,k) ∈ T) :
    (T.filter fun p => normRow p.1 p.2 = n ∧ ¬ p.1%2 = 0).card =
    ((finB n).toFinset.filter fun p => ¬ (p.1+p.2)%2 = 0).card := by
  refine card_bij (fun p _ => (p.1+p.2,-p.2)) ?_ ?_ ?_
  · rintro ⟨s,k⟩ h
    simp only [mem_filter] at h
    simp only [mem_filter,Set.Finite.mem_toFinset,shell,Set.mem_ofPred_eq,B]
    exact ⟨by simpa only [normRow,ite_eq_right h.2.2] using h.2.1, by omega⟩
  · rintro ⟨s,k⟩ hs ⟨t,l⟩ ht he
    simp only [Prod.mk.injEq] at he ⊢
    omega
  · rintro ⟨x,y⟩ h
    simp only [mem_filter,Set.Finite.mem_toFinset,shell,Set.mem_ofPred_eq,B] at h
    have he : normRow (x+y) (-y) = n := by
      rw [normRow, ite_eq_right h.2, show x+y + -y = x by omega, neg_neg]
      exact h.1
    refine ⟨(x+y,-y),mem_filter.mpr ⟨cover _ _ he, he, h.2⟩,?_⟩
    simp only [Prod.mk.injEq]
    omega

theorem row_shell (h : ℤ → ℂ) (T : Finset Grid) (n : ℤ)
    (cover : ∀ s k, normRow s k = n → (s,k) ∈ T) :
    ((reps A n : ℂ) - (reps B n : ℂ)) * h n =
      ∑ p ∈ T, if normRow p.1 p.2 = n then row h p.1 p.2 else 0 := by
  have hA := (finA n).toFinset.card_filter_add_card_filter_not (fun p => (p.1+p.2)%2 = 0)
  have hB := (finB n).toFinset.card_filter_add_card_filter_not (fun p => (p.1+p.2)%2 = 0)
  rw [shared n] at hB
  rw [reps, reps, Set.ncard_eq_toFinset_card _ (finA n),
    Set.ncard_eq_toFinset_card _ (finB n), ← hA, ← hB]
  calc
    _ = ((T.filter fun p => normRow p.1 p.2 = n ∧ p.1%2 = 0).card : ℂ)*h n -
        ((T.filter fun p => normRow p.1 p.2 = n ∧ ¬ p.1%2 = 0).card : ℂ)*h n := by
          rw [plus T n cover, minus T n cover]
          push_cast
          ring
    _ = _ := by
          simp only [← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_sub_distrib]
          refine sum_congr rfl fun p _ => ?_
          by_cases hn : normRow p.1 p.2 = n <;> by_cases hp : p.1%2 = 0 <;>
            simp [hn,hp,row]

theorem rows_exact (h : ℤ → ℂ) (D : ℕ) (S : Finset ℤ) (K : ℤ → Finset ℤ)
    (cover : ∀ s k : ℤ, normRow s k ≤ D ↔ s ∈ S ∧ k ∈ K s) :
    (∑ n ∈ Icc (1 : ℕ) D, ((reps A n : ℂ) - (reps B n : ℂ)) * h n) =
      ∑ s ∈ S, ∑ k ∈ K s, row h s k := by
  let T := S.biUnion fun s => (K s).image (Prod.mk s)
  have hT (s k : ℤ) : (s,k) ∈ T ↔ normRow s k ≤ D := by
    rw [cover]
    simp [T]
  have hcov (n : ℕ) (hn : n ∈ Icc 1 D) : ∀ s k, normRow s k = n → (s,k) ∈ T := by
    intro s k he
    rw [hT,he]
    exact_mod_cast (mem_Icc.mp hn).2
  calc
    _ = ∑ n ∈ Icc (1 : ℕ) D, ∑ p ∈ T,
          if normRow p.1 p.2 = n then row h p.1 p.2 else 0 :=
      sum_congr rfl fun n hn => row_shell h T n (hcov n hn)
    _ = ∑ p ∈ T, row h p.1 p.2 := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      rintro ⟨s,k⟩ hp
      have hl := normRow_pos s k
      have hu := (hT s k).mp hp
      have hm : (normRow s k).toNat ∈ Icc 1 D := mem_Icc.mpr (by omega)
      have he (n : ℕ) : normRow s k = n ↔ (normRow s k).toNat = n := by omega
      simp only [he]
      exact sum_ite_eq_of_mem _ _ (fun _ => row h s k) hm
    _ = _ := by
      unfold T
      rw [sum_biUnion]
      · refine sum_congr rfl fun s _ => ?_
        rw [sum_image]
        exact fun _ _ _ _ he => (Prod.mk.inj he).2
      · intro i _ j _ hij
        apply disjoint_left.mpr
        intro x hx hy
        obtain ⟨a,_,rfl⟩ := mem_image.mp hx
        obtain ⟨b,_,he⟩ := mem_image.mp hy
        exact hij (Prod.mk.inj he).1.symm

theorem rows_generic (h : ℤ → ℂ) (D : ℕ) (S K : Finset ℤ)
    (cover : ∀ s k : ℤ, normRow s k ≤ D → s ∈ S ∧ k ∈ K) :
    (∑ n ∈ Icc (1 : ℕ) D, ((reps A n : ℂ) - (reps B n : ℂ)) * h n) =
      ∑ s ∈ S, ∑ k ∈ K, if normRow s k ≤ D then row h s k else 0 := by
  rw [rows_exact h D S (fun s => K.filter fun k => normRow s k ≤ D)]
  · simp only [sum_filter]
  · intro s k
    rw [mem_filter]
    exact ⟨fun h => ⟨(cover s k h).1,(cover s k h).2,h⟩, fun h => h.2.2⟩

def shift (s : ℤ) : ℝ := ((3*s + (if s%2 = 0 then 4 else 0) : ℤ) : ℝ)
def lo (X : ℝ) (s : ℤ) : ℝ := -shift s / 8 - len X s / 2
def hi (X : ℝ) (s : ℤ) : ℝ := -shift s / 8 + len X s / 2

theorem lo_le_hi (X : ℝ) (s : ℤ) : lo X s ≤ hi X s := by
  unfold lo hi len
  linarith [Real.sqrt_nonneg (X - 23*(s:ℝ)^2/16)]

theorem hi_sub_lo (X : ℝ) (s : ℤ) : hi X s - lo X s = len X s := by
  unfold hi lo
  ring

theorem row_cover (X : ℝ) (N : ℕ) (hN : 23*(N:ℝ)^2 ≤ 16*X)
    (hU : 16*X < 23*((N:ℝ)+1)^2) (s k : ℤ) :
    normRow s k ≤ (⌊X⌋₊ : ℕ) ↔
      s ∈ Icc (-(N:ℤ)) N ∧ k ∈ Icc ⌈lo X s⌉ ⌊hi X s⌋ := by
  have hX : 0 ≤ X := by nlinarith [sq_nonneg (N:ℝ)]
  have hpos := normRow_pos s k
  have hf : normRow s k ≤ (⌊X⌋₊ : ℕ) ↔ (normRow s k : ℝ) ≤ X := by
    rw [show normRow s k ≤ (⌊X⌋₊ : ℕ) ↔ (normRow s k).toNat ≤ ⌊X⌋₊ by omega,
      Nat.le_floor_iff hX, ← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]
  have hid : 16 * (normRow s k : ℝ) = (shift s + 8*(k:ℝ))^2 + 23*(s:ℝ)^2 := by
    unfold shift
    exact_mod_cast row_identity s k
  have hb (hs : -(N:ℤ) ≤ s ∧ s ≤ N) : 0 ≤ X - 23*(s:ℝ)^2/16 := by
    have h1 : -(N:ℝ) ≤ s := by exact_mod_cast hs.1
    have h2 : (s:ℝ) ≤ N := by exact_mod_cast hs.2
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  rw [hf,mem_Icc,mem_Icc,Int.ceil_le,Int.le_floor]
  unfold lo hi
  constructor
  · intro hn
    have hs : -(N:ℤ) ≤ s ∧ s ≤ N := by
      have ht : (s:ℝ)^2 < ((N:ℝ)+1)^2 := by nlinarith [sq_nonneg (shift s + 8*(k:ℝ))]
      constructor
      · by_contra! h
        have he : (N:ℝ)+1 ≤ -(s:ℝ) := by exact_mod_cast (show (N:ℤ)+1 ≤ -s by omega)
        nlinarith
      · by_contra! h
        have he : (N:ℝ)+1 ≤ (s:ℝ) := by exact_mod_cast (show (N:ℤ)+1 ≤ s by omega)
        nlinarith
    refine ⟨hs,?_⟩
    have hsq : len X s ^ 2 = X - 23*(s:ℝ)^2/16 := Real.sq_sqrt (hb hs)
    have hl : 0 ≤ len X s := Real.sqrt_nonneg _
    have he : (shift s + 8*(k:ℝ))^2 ≤ (4*len X s)^2 := by nlinarith
    have h := abs_le.mp ((sq_le_sq.mp he).trans_eq (abs_of_nonneg (by positivity)))
    constructor <;> linarith [h.1,h.2]
  · rintro ⟨hs, h1, h2⟩
    have hsq : len X s ^ 2 = X - 23*(s:ℝ)^2/16 := Real.sq_sqrt (hb hs)
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem rows_eq (h : ℤ → ℂ) (X : ℝ) (N : ℕ) (hN : 23*(N:ℝ)^2 ≤ 16*X)
    (hU : 16*X < 23*((N:ℝ)+1)^2) :
    (∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, ((reps A n : ℂ) - (reps B n : ℂ)) * h n) =
      ∑ s ∈ Icc (-(N:ℤ)) N, ∑ k ∈ Icc ⌈lo X s⌉ ⌊hi X s⌋, row h s k :=
  rows_exact h ⌊X⌋₊ _ _ (row_cover X N hN hU)

#print axioms row_identity
#print axioms normRow_pos
#print axioms row_shell
#print axioms rows_exact
#print axioms rows_generic
#print axioms row_cover
#print axioms rows_eq

end E31
end

/- From crt/Means31.lean -/
noncomputable section
namespace E31
open Finset EllipseCRT30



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
end

/- From interval/Round31.lean -/
open Finset
noncomputable section
namespace E31


def block (w : ℤ → ℂ) (i : ℤ) (n : ℕ) : ℂ := ∑ k ∈ range n, w (i + k)

variable {c : ℕ} {w : ℤ → ℂ}

theorem block_add (i : ℤ) (m n : ℕ) :
    block w i (m+n) = block w i m + block w (i+m) n := by
  simp [block, sum_range_add, add_assoc]

theorem block_period (hp : Function.Periodic w (c : ℤ)) (i : ℤ) :
    block w i c = ∑ k ∈ range c, w k := by
  have step (j : ℤ) : block w (j+1) c = block w j c := by
    have e := block_add (w := w) j 1 c
    rw [add_comm 1 c, block_add j c 1] at e
    have he : block w (j+c) 1 = block w j 1 := by simp [block, hp j]
    rw [he, add_comm (block w j c)] at e
    exact (add_left_cancel e).symm
  induction i using Int.induction_on with
  | zero => simp [block]
  | succ n ih => exact (step _).trans ih
  | pred n ih =>
    rw [← step, sub_add_cancel]
    exact ih

theorem block_reduce (hp : Function.Periodic w (c : ℤ)) (i : ℤ) (t q : ℕ) :
    block w i (t+c*q) = block w i t + (q : ℂ) * (∑ k ∈ range c, w k) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, block_add, ih, block_period hp, Nat.cast_succ]
    ring

theorem block_norm (hw : ∀ n, ‖w n‖ ≤ 1) (i : ℤ) (t : ℕ) :
    ‖block w i t‖ ≤ (t : ℝ) := by
  refine (norm_sum_le_of_le (range t) (f := fun j => w (i+j)) (n := fun _ => (1 : ℝ)) (fun j _ => hw (i+j))).trans ?_
  simp

theorem closed_block (a b : ℝ) :
    (∑ k ∈ Icc ⌈a⌉ ⌊b⌋, w k) = block w ⌈a⌉ (⌊b⌋+1-⌈a⌉).toNat := by
  symm
  unfold block
  refine sum_bij (fun j _ => ⌈a⌉ + (j : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    rw [mem_range] at hj
    rw [mem_Icc]
    omega
  · intro j _ k _ h
    omega
  · intro k hk
    rw [mem_Icc] at hk
    exact ⟨(k-⌈a⌉).toNat, mem_range.mpr (by omega), by omega⟩

theorem closed_delta {a b : ℝ} (hab : a ≤ b) :
    |b-a-((⌊b⌋+1-⌈a⌉).toNat : ℝ)| ≤ 1 := by
  have h : ⌈a⌉ ≤ ⌊b⌋ + 1 := by
    apply Int.ceil_le.mpr
    push_cast
    exact hab.trans (Int.lt_floor_add_one b).le
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  rw [abs_le]
  constructor <;> linarith [Int.ceil_lt_add_one a, Int.le_ceil a,
    Int.lt_floor_add_one b, Int.floor_le b]

theorem rounding_scalar {t : ℕ} (ht : t < c) {d : ℝ} (hd : |d| ≤ 1) :
    |(c : ℝ)-t-d| * t + |(t : ℝ)+d| * ((c : ℝ)-t) ≤
      2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t| := by
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  by_cases hz : t = 0
  · subst t
    simpa [abs_of_nonneg (Nat.cast_nonneg c : 0 ≤ (c : ℝ))] using
      mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg c : 0 ≤ (c : ℝ))
  have h1 : 1 ≤ (t : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have h2 : (t : ℝ)+1 ≤ c := by exact_mod_cast ht
  rw [abs_of_nonneg (show 0 ≤ (c : ℝ)-t-d by linarith),
      abs_of_nonneg (show 0 ≤ (t : ℝ)+d by linarith)]
  have h : ((c : ℝ)-2*t)*d ≤ |(c : ℝ)-2*t| := (le_abs_self _).trans (by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hd (abs_nonneg ((c : ℝ)-2*t)))
  linarith

theorem rounding_parity (c t : ℕ) :
    2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t| ≤
    ((c : ℝ)^2 + (if Even c then 0 else 1)) / 2 := by
  have hs := sq_nonneg (|(c : ℝ)-2*t|-1)
  rw [sub_sq, sq_abs] at hs
  split
  · rename_i h
    obtain ⟨k,hk⟩ := h
    have gap : |(c : ℝ)-2*t| = 0 ∨ 2 ≤ |(c : ℝ)-2*t| := by
      rcases lt_trichotomy t k with hlt | he | hgt
      · right
        apply le_trans _ (le_abs_self _)
        have h : (2 : ℝ) + 2*t ≤ c := by exact_mod_cast (show 2+2*t ≤ c by omega)
        linarith
      · left
        rw [hk, he, Nat.cast_add]
        ring_nf
        simp
      · right
        apply le_trans _ (neg_le_abs _)
        have h : (2 : ℝ) + c ≤ 2*t := by exact_mod_cast (show 2+c ≤ 2*t by omega)
        linarith
    have hq : 0 ≤ |(c : ℝ)-2*t| * (|(c : ℝ)-2*t|-2) := by
      rcases gap with h | h
      · rw [h, zero_mul]
      exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr h)
    rw [mul_sub, ← sq, sq_abs] at hq
    linarith
  · linarith

theorem rounding_cap {t : ℕ} (ht : t < c) :
    2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t| ≤
    (if c = 1 then (1 : ℝ) else 5 * (c : ℝ) / 9) * c := by
  by_cases h : c = 1
  · subst c
    have : t = 0 := by omega
    norm_num [this]
  rw [ite_eq_right h]
  by_cases h2 : c = 2
  · subst c
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl <;> norm_num
  have hc : 3 ≤ (c : ℝ) := by exact_mod_cast (show 3 ≤ c by omega)
  have hs := sq_nonneg (|(c : ℝ)-2*t|-1)
  rw [sub_sq, sq_abs] at hs
  nlinarith [sq_nonneg ((c : ℝ)-3)]

theorem round_discrepancy (hc : 0 < c) (hp : Function.Periodic w (c : ℤ))
    (hw : ∀ n, ‖w n‖ ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    let t := (⌊b⌋+1-⌈a⌉).toNat % c
    ‖(∑ k ∈ Icc ⌈a⌉ ⌊b⌋, w k) - ((b-a : ℝ) : ℂ) * mean c w‖ * c ≤
      2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t| := by
  let m := (⌊b⌋+1-⌈a⌉).toNat
  let t := m % c
  let d := b-a-(m : ℝ)
  let A := block w ⌈a⌉ t
  let B := block w (⌈a⌉+t) (c-t)
  have ht : t < c := Nat.mod_lt m hc
  have hAB : A+B = ∑ k ∈ range c, w k := by
    unfold A B
    rw [← block_add, Nat.add_sub_of_le ht.le, block_period hp]
  have hm : (m : ℂ) = (t : ℂ) + c * (↑(m/c) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div m c).symm
  have hS := block_reduce hp ⌈a⌉ t (m/c)
  rw [show t+c*(m/c) = m from Nat.mod_add_div m c, ← hAB] at hS
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have ident : ((∑ k ∈ Icc ⌈a⌉ ⌊b⌋, w k) - ((b-a : ℝ) : ℂ) * mean c w) * c =
      (((c : ℝ)-t-d : ℝ) : ℂ)*A - (((t : ℝ)+d : ℝ) : ℂ)*B := by
    rw [closed_block, hS, mean, ← hAB]
    change (A + _ - _) * _ = _
    unfold d
    push_cast
    rw [hm]
    field_simp
    ring
  have ha : ‖A‖ ≤ (t : ℝ) := block_norm hw _ _
  have hb : ‖B‖ ≤ (c : ℝ)-t := by
    rw [← Nat.cast_sub ht.le]
    exact block_norm hw _ _
  dsimp only
  rw [← Complex.norm_natCast c, ← norm_mul, ident, Complex.norm_natCast]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))).trans
      (rounding_scalar ht (closed_delta hab))

theorem round_closed (hc : 0 < c) (hp : Function.Periodic w (c : ℤ))
    (hw : ∀ n, ‖w n‖ ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    ‖(∑ k ∈ Icc ⌈a⌉ ⌊b⌋, w k) - ((b-a : ℝ) : ℂ) * mean c w‖ ≤
      if c = 1 then (1 : ℝ) else 5 * (c : ℝ) / 9 := by
  apply le_of_mul_le_mul_right _ (show 0 < (c : ℝ) by exact_mod_cast hc)
  exact (round_discrepancy hc hp hw hab).trans
    (rounding_cap (Nat.mod_lt _ hc))

/-- The worst small row count below N=7 is thirteen. -/
theorem rounding_threshold {X : ℝ} {N : ℕ} (hX : 4225 / 81 ≤ X)
    (hN : 23*(N : ℝ)^2 ≤ 16*X) :
    (2*(N : ℝ)+1) * (5/9) ≤ Real.sqrt X := by
  rw [Real.le_sqrt (by positivity) (by linarith)]
  by_cases h : N ≤ 6
  · have hn : (N : ℝ) ≤ 6 := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hn : 7 ≤ (N : ℝ) := by exact_mod_cast (show 7 ≤ N by omega)
  nlinarith [sq_nonneg ((N : ℝ)-7)]

#print axioms rounding_threshold
#print axioms block_period
#print axioms closed_delta
#print axioms rounding_scalar
#print axioms rounding_parity
#print axioms round_discrepancy
#print axioms round_closed

end E31
end

/- From layers/Layers31.lean -/
open Finset
noncomputable section
namespace E31



private def seg (μ : ℤ → ℂ) (a : ℤ) (n : ℕ) := ∑ j ∈ range n, μ (a + j)

private theorem seg_add (μ : ℤ → ℂ) (a : ℤ) (n m : ℕ) :
    seg μ a (n+m) = seg μ a n + seg μ (a+n) m := by
  unfold seg
  rw [sum_range_add]
  simp only [Nat.cast_add, add_assoc]

theorem period_sum_shift {μ : ℤ → ℂ} {p : ℕ}
    (hp : Function.Periodic μ (p : ℤ))
    (hz : ∑ j ∈ range p, μ j = 0) (a : ℤ) :
    ∑ j ∈ range p, μ (a+j) = 0 := by
  have hs (b : ℤ) : seg μ (b+1) p = seg μ b p := by
    have h := (seg_add μ b 1 p).symm.trans
        ((congrArg (seg μ b) (Nat.add_comm 1 p)).trans (seg_add μ b p 1))
    have h1 (x : ℤ) : seg μ x 1 = μ x := by simp [seg]
    rw [h1, h1, hp b, Nat.cast_one, add_comm (μ b)] at h
    exact add_right_cancel h
  change seg μ a p = 0
  induction a using Int.induction_on with
  | zero => simpa [seg] using hz
  | succ n ih => exact (hs _).trans ih
  | pred n ih =>
    have h := hs (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

/-- Every interval costs at most half a period, even if it crosses zero. -/
theorem consecutive_bound {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) (a : ℤ) (n : ℕ) :
    ‖∑ j ∈ range n, μ (a+j)‖ ≤ (c : ℝ) := by
  have h0 (x : ℤ) : seg μ x (2*c) = 0 :=
    period_sum_shift (by push_cast; exact hp) hz x
  have short (x : ℤ) (m : ℕ) (hm : m ≤ c) : ‖seg μ x m‖ ≤ (c : ℝ) := by
    unfold seg
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun (i : ℕ) _ => hu (x+i))).trans ?_)
    simpa using (Nat.cast_le.mpr hm : (m : ℝ) ≤ (c : ℝ))
  change ‖seg μ a n‖ ≤ (c : ℝ)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2*c ≤ n
    · rw [← Nat.sub_add_cancel hn, seg_add, h0, add_zero]
      exact ih _ (by omega)
    by_cases h : n ≤ c
    · exact short _ _ h
    have he := seg_add μ a n (2*c-n)
    rw [Nat.add_sub_of_le (by omega), h0] at he
    rw [eq_neg_of_add_eq_zero_left he.symm, norm_neg]
    exact short _ _ (by omega)

theorem centered_bound {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) (N : ℕ) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, μ s‖ ≤ (c : ℝ) := by
  have he : (∑ j ∈ range (2*N+1), μ (-(N:ℤ)+j)) =
      ∑ s ∈ Icc (-(N:ℤ)) N, μ s := by
    refine sum_bij (fun j _ => -(N:ℤ)+j) ?_ ?_ ?_ (fun _ _ => rfl)
    · simp only [mem_range, mem_Icc]; intros; omega
    · intros; omega
    · intro s hs
      rw [mem_Icc] at hs
      refine ⟨(s+N).toNat, mem_range.mpr (by omega), by omega⟩
  rw [← he]
  exact consecutive_bound hc hp hz hu _ _

/-- Peel off the bottom level. Only centered partial sums are necessary. -/
theorem radial_bound {μ : ℤ → ℂ} {C : ℝ}
    (hb : ∀ n : ℕ, ‖∑ s ∈ Icc (-(n:ℤ)) n, μ s‖ ≤ C)
    {f : ℕ → ℝ} (hf : Antitone f)
    (N : ℕ) (b : ℝ) (h : b ≤ f N) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, ((f s.natAbs - b : ℝ) : ℂ) * μ s‖ ≤
      (f 0 - b) * C := by
  induction N generalizing b with
  | zero =>
    have hμ : ‖μ 0‖ ≤ C := by simpa using hb 0
    simpa [-Complex.ofReal_sub, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]
      using mul_le_mul_of_nonneg_left hμ (sub_nonneg.mpr h)
  | succ N ih =>
    let v (s : ℤ) := ((f s.natAbs - f (N+1) : ℝ) : ℂ) * μ s
    have hs : (∑ s ∈ Icc (-(N:ℤ)) N, v s) =
        ∑ s ∈ Icc (-((N+1:ℕ):ℤ)) ((N+1:ℕ):ℤ), v s := by
      apply sum_subset
      · intro i hi
        simp only [mem_Icc] at hi ⊢
        omega
      · intro i hi hi'
        simp only [mem_Icc] at hi hi'
        have he : i.natAbs = N+1 := by omega
        simp [v, he]
    have hd (s : ℤ) : ((f s.natAbs - b : ℝ) : ℂ) * μ s =
        v s + ((f (N+1) - b : ℝ) : ℂ) * μ s := by
      unfold v
      push_cast
      ring
    simp_rw [hd]
    rw [sum_add_distrib, ← hs, ← mul_sum]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]
    refine (add_le_add (ih (f (N+1)) (hf (Nat.le_succ N)))
        (mul_le_mul_of_nonneg_left (hb (N+1)) (sub_nonneg.mpr h))).trans ?_
    exact le_of_eq (by ring)

theorem weighted_layers {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) (X : ℝ) (N : ℕ) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, (len X s : ℂ) * μ s‖ ≤ (c : ℝ) * Real.sqrt X := by
  let f (n : ℕ) := len X n
  have hf : Antitone f := by
    intro i j hij
    unfold f len
    apply Real.sqrt_le_sqrt
    push_cast
    have h : (i : ℝ) ≤ j := by exact_mod_cast hij
    have h2 := pow_le_pow_left₀ (show 0 ≤ (i : ℝ) by positivity) h 2
    linarith
  have he (s : ℤ) : f s.natAbs = len X s := by
    unfold f len
    rw [Int.natCast_natAbs]
    simp
  have ht := radial_bound (centered_bound hc hp hz hu) hf N 0 (Real.sqrt_nonneg _)
  have hzero : f 0 = Real.sqrt X := by simp [f, len]
  simp only [hzero, he, sub_zero] at ht
  rw [mul_comm]
  exact ht

/-- The largest cutoff needed here is (65/9)^2, at N = 6. -/
theorem sharp_row_cutoff {X : ℝ} (hX : (65/9:ℝ)^2 ≤ X) {N : ℕ}
    (hn : 23*(N:ℝ)^2 ≤ 16*X) (c : ℕ) :
    ((c : ℝ) * Real.sqrt X + (2*(N:ℝ)+1) * (5*c/9)) / 2 ≤
      (c : ℝ) * Real.sqrt X := by
  have hs := Real.sq_sqrt (show 0 ≤ X by nlinarith)
  have h : (2*(N:ℝ)+1)*(5/9) ≤ Real.sqrt X := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg X)
    rw [hs]
    rcases le_or_gt N 6 with h | h
    · have h6 : (N:ℝ) ≤ 6 := by exact_mod_cast h
      have hh : (2*(N:ℝ)+1)*(5/9) ≤ 65/9 := by linarith
      exact (pow_le_pow_left₀ (by positivity) hh 2).trans hX
    · have h7 : (7:ℝ) ≤ N := by exact_mod_cast (show 7 ≤ N by omega)
      nlinarith [sq_nonneg ((N:ℝ)-7)]
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (c:ℝ) by positivity)]

theorem large_cutoff {X : ℝ} (hX : 64 ≤ X) {N : ℕ}
    (hn : 23*(N:ℝ)^2 ≤ 16*X) (c : ℕ) :
    ((c : ℝ) * Real.sqrt X + (2*(N:ℝ)+1) * (5*c/9)) / 2 ≤
      (c : ℝ) * Real.sqrt X :=
  sharp_row_cutoff (by linarith) hn c

/-- Pass from pointwise rounding to the sharp bound for a half-sum. -/
theorem rounded_layers {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) {X : ℝ} (hX : (65/9:ℝ)^2 ≤ X)
    {N : ℕ} (hn : 23*(N:ℝ)^2 ≤ 16*X)
    (W : ℤ → ℂ)
    (hr : ∀ s ∈ Icc (-(N:ℤ)) N, ‖W s - (len X s : ℂ) * μ s‖ ≤ 5*(c:ℝ)/9) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, W s‖ / 2 ≤ (c:ℝ) * Real.sqrt X := by
  let I := Icc (-(N:ℤ)) N
  let M (s : ℤ) := (len X s : ℂ) * μ s
  have hcard : #I = 2*N+1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  have herr : ‖(∑ s ∈ I, W s) - ∑ s ∈ I, M s‖ ≤ (2*(N:ℝ)+1)*(5*c/9) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum hr).trans ?_)
    rw [sum_const, nsmul_eq_mul, hcard]
    push_cast
    exact le_rfl
  have ht := norm_add_le (∑ s ∈ I, M s) ((∑ s ∈ I, W s) - ∑ s ∈ I, M s)
  rw [add_comm (∑ s ∈ I, M s), sub_add_cancel] at ht
  exact (div_le_div_of_nonneg_right
    (ht.trans (add_le_add (weighted_layers hc hp hz hu X N) herr))
    (by norm_num : (0:ℝ) ≤ 2)).trans (sharp_row_cutoff hX hn c)

#print axioms rounded_layers
#print axioms sharp_row_cutoff
#print axioms period_sum_shift
#print axioms consecutive_bound
#print axioms centered_bound
#print axioms radial_bound
#print axioms weighted_layers
#print axioms large_cutoff

end E31
end

/- From concave/Alt31.lean -/
noncomputable section
namespace E31

open Finset






private def parity31 (s : ℤ) : ℝ := if s % 2 = 0 then 1 else -1

def altLength (X : ℝ) (N : ℕ) : ℝ :=
  ∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), len X s * parity31 s

private def oriented (X : ℝ) (N : ℕ) : ℝ := parity31 N * altLength X N

private theorem orient_step (X : ℝ) (n : ℕ) :
    oriented X (n+1) = 2 * len X (↑(n+1 : ℕ)) - oriented X n := by
  let k : ℤ := ↑(n+1 : ℕ)
  have hset : Icc (-k) k = insert (-k) (insert k (Icc (-(n:ℤ)) (n:ℤ))) := by
    ext i
    simp only [mem_Icc, mem_insert]
    dsimp only [k]
    omega
  have hl : -k ∉ insert k (Icc (-(n:ℤ)) (n:ℤ)) := by
    simp only [mem_Icc, mem_insert]
    dsimp only [k]
    omega
  have hr : k ∉ Icc (-(n:ℤ)) (n:ℤ) := by
    simp only [mem_Icc]
    dsimp only [k]
    omega
  have hs : len X (-k) = len X k := by simp [len]
  have he : parity31 (-k) = parity31 k := by
    unfold parity31
    split_ifs <;> first | rfl | omega
  have ht : parity31 (n:ℤ) = -parity31 k := by
    unfold parity31
    dsimp only [k]
    split_ifs <;> first | norm_num; done | omega
  unfold oriented altLength
  change parity31 k * (∑ s ∈ Icc (-k) k, len X s * parity31 s) =
    2 * len X k - parity31 (n:ℤ) * _
  rw [hset, sum_insert hl, sum_insert hr, he, hs, ht]
  by_cases hk : k % 2 = 0 <;> simp only [parity31, hk, ite_true, ite_false] <;> ring

private theorem square31 {a b : ℝ} (hb : 0 ≤ b) (hs : a^2 ≤ b^2) : a ≤ b := by
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < a+b by linarith)]

private theorem len_nat_sq (X : ℝ) (n : ℕ) (hn : 23*(n:ℝ)^2 ≤ 16*X) :
    (len X n)^2 = X - 23*(n:ℝ)^2/16 := by
  unfold len
  rw [Int.cast_natCast, Real.sq_sqrt (by linarith)]

private theorem len_nn31 (X : ℝ) (n : ℕ) : 0 ≤ len X n := Real.sqrt_nonneg _

/-- The oriented symmetric sum lies below the last length. Its deficit costs
at most B. When there is another real row, that length is a lower bound. -/
private theorem orient_sandwich (X B : ℝ) (hB : 0 ≤ B) (n : ℕ)
    (hn : 23*(n:ℝ)^2 ≤ 16*X) (hcap : 23*(2*(n:ℝ)+1) ≤ 16*B^2) :
    oriented X n ≤ len X n ∧
    len X n - oriented X n ≤ B ∧
    (23*((n:ℝ)+1)^2 ≤ 16*X → len X (↑(n+1 : ℕ)) ≤ oriented X n) := by
  induction n with
  | zero =>
    have he : oriented X 0 = len X 0 := by simp [oriented, altLength, parity31]
    rw [he]
    refine ⟨by simp, by simpa using hB, fun h => ?_⟩
    apply square31 (len_nn31 X 0)
    have h1 := len_nat_sq X 1 (by simpa using h)
    have h0 := len_nat_sq X 0 hn
    norm_num at h0 h1 ⊢
    linarith
  | succ n ih =>
    rw [Nat.cast_succ] at hn hcap
    have hn' : 23*(n:ℝ)^2 ≤ 16*X := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨hupper, _, hnext⟩ := ih hn' (by linarith)
    specialize hnext hn
    have hs := len_nat_sq X n hn'
    have ht := len_nat_sq X (n+1) (by simpa using hn)
    rw [show ((n+1 : ℕ) : ℝ) = (n:ℝ)+1 by simp] at ht
    have hp := len_nn31 X n
    have hq := len_nn31 X (n+1)
    rw [orient_step]
    refine ⟨by linarith, ?_, fun h => ?_⟩
    · have hgap : len X n ≤ len X (↑(n+1 : ℕ)) + B := by
        apply square31 (add_nonneg hq hB)
        nlinarith [mul_nonneg hq hB]
      linarith
    · have hu := len_nat_sq X (n+1+1) (by simpa using h)
      rw [show ((n+1+1 : ℕ) : ℝ) = (n:ℝ)+1+1 by simp] at hu
      have hmid : len X n + len X (↑(n+1+1 : ℕ)) ≤ 2*len X (↑(n+1 : ℕ)) := by
        apply square31 (by linarith)
        nlinarith [sq_nonneg (len X n - len X (↑(n+1+1 : ℕ)))]
      linarith

theorem altLength_le (X : ℝ) (N : ℕ) (hlo : 23*(N:ℝ)^2 ≤ 16*X)
    (hhi : 16*X < 23*((N:ℝ)+1)^2) :
    |altLength X N| ≤ Real.sqrt (23*(2*(N:ℝ)+1)/16) := by
  let B := Real.sqrt (23*(2*(N:ℝ)+1)/16)
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have hs : B^2 = 23*(2*(N:ℝ)+1)/16 := Real.sq_sqrt (by positivity)
  obtain ⟨h1,h2,_⟩ := orient_sandwich X B hb N hlo (by linarith)
  have hl : len X N ≤ B := by
    apply square31 hb
    nlinarith [len_nat_sq X N hlo]
  have ha : |oriented X N| ≤ B := abs_le.mpr ⟨by linarith [len_nn31 X N], by linarith⟩
  have he : |parity31 N| = 1 := by unfold parity31; split <;> simp
  rwa [oriented, abs_mul, he, one_mul] at ha

theorem cutoff24 (X : ℝ) (N : ℕ) (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hN : 24 ≤ N) :
    Real.sqrt (23*(2*(N:ℝ)+1)/16) + (2*(N:ℝ)+1) ≤ 2*Real.sqrt X := by
  have h : (24:ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 ≤ X := by nlinarith [sq_nonneg (N:ℝ)]
  have hl : Real.sqrt (23*(2*(N:ℝ)+1)/16) ≤ 17*(N:ℝ)/48 := by
    apply square31 (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg ((N:ℝ)-24)]
  have hr : 115*(N:ℝ)/48 ≤ 2*Real.sqrt X := by
    apply square31 (by positivity)
    nlinarith [Real.sq_sqrt hx, sq_nonneg (N:ℝ)]
  linarith

theorem one_weighted (X : ℝ) (N : ℕ) (h : ℤ → ℂ)
    (hp : Function.Periodic h (1 : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hhi : 16*X < 23*((N:ℝ)+1)^2) (hN : 24 ≤ N) :
    ‖∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), (len X s : ℂ) * mean 1 (row h s)‖ +
      (2*(N:ℝ)+1) ≤ 2*Real.sqrt X := by
  have hc (n : ℤ) : h n = h 0 := by simpa using hp.int_mul_eq n
  have he : (∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), (len X s : ℂ) * mean 1 (row h s)) =
      (altLength X N : ℂ) * h 0 := by
    rw [altLength, Complex.ofReal_sum, sum_mul]
    apply sum_congr rfl
    intro s _
    by_cases hs : s % 2 = 0 <;>
      simp [mean, row, parity31, hs, hc (normRow s 0)]
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hb 0)).trans
    (altLength_le X N hlo hhi)) le_rfl).trans (cutoff24 X N hlo hN)

#print axioms altLength_le
#print axioms cutoff24
#print axioms one_weighted






def rowCost (s : ℤ) : ℝ := if s%4 = 0 then 1 else if s%2 = 0 then 1/2 else 3/4

private theorem shift_gap (s t : ℤ) :
    4*(1-rowCost s) ≤ 4*(t:ℝ) + shift s ∨ 4*(t:ℝ) + shift s ≤ -4*(1-rowCost s) := by
  let q := 4*t + (3*s + (if s%2 = 0 then 4 else 0))
  have he : 4*(t:ℝ) + shift s = (q:ℝ) := by simp [q, shift]
  rw [he]
  unfold rowCost
  split_ifs with ha hb
  · norm_num
    exact le_total _ _
  · have hq : 2 ≤ q ∨ q ≤ -2 := by dsimp [q]; split_ifs; omega
    norm_num
    exact_mod_cast hq
  · have hq : 1 ≤ q ∨ q ≤ -1 := by dsimp [q]; split_ifs; omega
    norm_num
    exact_mod_cast hq

/-- Both endpoint errors cannot be large with the same sign away from half-integral centers. -/
theorem closed_row_cost (X : ℝ) (s : ℤ) :
    |((Icc ⌈lo X s⌉ ⌊hi X s⌋).card : ℝ) - len X s| ≤ rowCost s := by
  let a := lo X s
  let b := hi X s
  have hh : 0 ≤ len X s := Real.sqrt_nonneg _
  have hab : a ≤ b := by dsimp [a,b,lo,hi]; linarith
  have hL : b-a = len X s := by dsimp [a,b,lo,hi]; ring
  have hS : 4*(a+b) = -shift s := by dsimp [a,b,lo,hi]; ring
  have h1 := Int.le_ceil a
  have h2 := Int.ceil_lt_add_one a
  have h3 := Int.floor_le b
  have h4 := Int.lt_floor_add_one b
  have hc : ⌈a⌉ ≤ ⌊b⌋+1 := by
    exact_mod_cast (show (⌈a⌉:ℝ) ≤ (⌊b⌋:ℝ)+1 by
      by_contra! h
      have he : ⌊b⌋+1 < ⌈a⌉ := by exact_mod_cast h
      have hf : (⌊b⌋:ℝ)+2 ≤ (⌈a⌉:ℝ) := by
        exact_mod_cast (show ⌊b⌋+2 ≤ ⌈a⌉ by omega)
      linarith)
  have he : ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) = (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) := by
    exact_mod_cast Int.card_Icc_of_le ⌈a⌉ ⌊b⌋ hc
  change |((Icc ⌈a⌉ ⌊b⌋).card : ℝ) - len X s| ≤ rowCost s
  rw [he, abs_le]
  have hg := shift_gap s (⌊b⌋ + ⌈a⌉)
  rw [Int.cast_add] at hg
  rcases hg with hg|hg <;> constructor <;> linarith

private def debit (N : ℕ) : ℝ := if N%4 < 2 then 0 else 1/2

private theorem cost_step (N : ℕ) :
    debit N + 3/2 = rowCost (-(↑(N+1 : ℕ):ℤ)) + rowCost (↑(N+1 : ℕ)) + debit (N+1) := by
  unfold debit rowCost
  have : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  rcases this with h|h|h|h <;> simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> norm_num

theorem cost_total (N : ℕ) :
    (∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), rowCost s) ≤ 3*(N:ℝ)/2+1 := by
  suffices (∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), rowCost s) + debit N = 3*(N:ℝ)/2+1 by
    have hd : 0 ≤ debit N := by unfold debit; split <;> norm_num
    linarith
  induction N with
  | zero => norm_num [debit, rowCost]
  | succ n ih =>
    let k : ℤ := ↑(n+1 : ℕ)
    have hset : Icc (-k) k = insert (-k) (insert k (Icc (-(n:ℤ)) (n:ℤ))) := by
      ext i
      simp only [mem_Icc, mem_insert]
      dsimp only [k]
      omega
    have hl : -k ∉ insert k (Icc (-(n:ℤ)) (n:ℤ)) := by
      simp only [mem_Icc, mem_insert]
      dsimp only [k]
      omega
    have hr : k ∉ Icc (-(n:ℤ)) (n:ℤ) := by
      simp only [mem_Icc]
      dsimp only [k]
      omega
    rw [hset, sum_insert hl, sum_insert hr, Nat.cast_succ]
    dsimp only [k]
    linarith [cost_step n]

theorem cutoff6 (X : ℝ) (N : ℕ) (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hN : 6 ≤ N) :
    Real.sqrt (23*(2*(N:ℝ)+1)/16) + (3*(N:ℝ)/2+1) ≤ 2*Real.sqrt X := by
  have h : (6:ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 ≤ X := by nlinarith [sq_nonneg (N:ℝ)]
  have hl : Real.sqrt (23*(2*(N:ℝ)+1)/16) ≤ 35*(N:ℝ)/48 := by
    apply square31 (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg ((N:ℝ)-6)]
  have hr : 115*(N:ℝ)/48 ≤ 2*Real.sqrt X := by
    apply square31 (by positivity)
    nlinarith [Real.sq_sqrt hx, sq_nonneg (N:ℝ)]
  linarith

theorem one_closed (X : ℝ) (N : ℕ) (h : ℤ → ℂ)
    (hp : Function.Periodic h (1 : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hhi : 16*X < 23*((N:ℝ)+1)^2) (hN : 6 ≤ N) :
    ‖∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), ∑ k ∈ Icc ⌈lo X s⌉ ⌊hi X s⌋, row h s k‖ ≤ 2*Real.sqrt X := by
  have hc (n : ℤ) : h n = h 0 := by simpa using hp.int_mul_eq n
  let w := fun s : ℤ => ∑ k ∈ Icc ⌈lo X s⌉ ⌊hi X s⌋, row h s k
  let v := fun s : ℤ => ((len X s * parity31 s : ℝ) : ℂ) * h 0
  let S := Icc (-(N:ℤ)) (N:ℤ)
  have he (s : ℤ) : ‖w s - v s‖ ≤ rowCost s := by
    let J := Icc ⌈lo X s⌉ ⌊hi X s⌋
    have hr (k : ℤ) : row h s k = (parity31 s : ℂ) * h 0 := by
      by_cases hs : s % 2 = 0 <;> simp [row, parity31, hs, hc (normRow s k)]
    have hw : w s - v s = (((J.card:ℝ)-len X s : ℝ) : ℂ) * ((parity31 s : ℂ) * h 0) := by
      dsimp [w,v,J]
      simp only [hr, sum_const, nsmul_eq_mul, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_mul]
      ring
    have ha : |parity31 s| = 1 := by unfold parity31; split <;> simp
    rw [hw, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, ha, one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb 0)).trans (closed_row_cost X s)
  have hf : ‖(∑ s ∈ S, w s) - ∑ s ∈ S, v s‖ ≤ 3*(N:ℝ)/2+1 := by
    rw [← sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun s _ => he s).trans (cost_total N))
  have hg : ‖∑ s ∈ S, v s‖ ≤ Real.sqrt (23*(2*(N:ℝ)+1)/16) := by
    have hh : (∑ s ∈ S, v s) = (altLength X N : ℂ) * h 0 := by
      rw [altLength, Complex.ofReal_sum, sum_mul]
    rw [hh, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb 0)).trans (altLength_le X N hlo hhi)
  change ‖∑ s ∈ S, w s‖ ≤ _
  have hh := norm_add_le ((∑ s ∈ S, w s) - ∑ s ∈ S, v s) (∑ s ∈ S, v s)
  rw [sub_add_cancel] at hh
  linarith [cutoff6 X N hlo hN]

#print axioms closed_row_cost
#print axioms cost_total
#print axioms cutoff6
#print axioms one_closed
end E31
end

/- From finite/Finite31.lean -/
/-!
# Exact short-range estimates for the common ellipse
The kernel computes a histogram as an integer in radix 4096. Reduction modulo
4096^(D+1) retains norms at most D. Modulo 4095 then adds their counts without
carry, since there are at most 2679 points in the whole rectangle.
-/
noncomputable section
namespace E31
open Finset




namespace Short

def rectangle (a b : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(a:ℤ)) a ×ˢ Icc (-(b:ℤ)) b

def height (c : ℕ) : ℕ := if c = 1 then 23 else 6
def width (c : ℕ) : ℕ := if c = 1 then 28 else 6
def limit (c : ℕ) : ℕ := if c = 1 then 827 else 63
def box (c : ℕ) := rectangle (height c) (width c)

theorem size (c : ℕ) : (box c).card < 4095 := by
  by_cases hc : c = 1 <;>
    norm_num [box, height, width, rectangle, hc, Int.card_Icc]

theorem cover {s k : ℤ} {D c : ℕ} (hd : D ≤ limit c)
    (hn : normRow s k ≤ (D:ℤ)) : (s,k) ∈ box c := by
  let v := 3*s + (if s%2 = 0 then 4 else 0) + 8*k
  have he : v^2 + 23*s^2 ≤ 16*(D:ℤ) := by unfold v; rw [← row_identity]; omega
  have hv : v = 3*s + (if s%2 = 0 then 4 else 0) + 8*k := rfl
  by_cases hc : c = 1
  · simp only [limit, ite_eq_left hc] at hd
    have hs : -23 ≤ s ∧ s ≤ 23 := by
      constructor <;> by_contra! h
      · have hs' : s ≤ -24 := by omega
        nlinarith [sq_nonneg v, show (D:ℤ) ≤ 827 by omega]
      · have hs' : 24 ≤ s := by omega
        nlinarith [sq_nonneg v, show (D:ℤ) ≤ 827 by omega]
    have hb : -115 ≤ v ∧ v ≤ 115 := by
      constructor <;> by_contra! h
      · have hv' : v ≤ -116 := by omega
        nlinarith [sq_nonneg s, show (D:ℤ) ≤ 827 by omega]
      · have hv' : 116 ≤ v := by omega
        nlinarith [sq_nonneg s, show (D:ℤ) ≤ 827 by omega]
    simp only [box, rectangle, height, width, ite_eq_left hc, mem_product, mem_Icc]
    split at hv <;> omega
  · simp only [limit, ite_eq_right hc] at hd
    have hs : -6 ≤ s ∧ s ≤ 6 := by
      constructor <;> by_contra! h
      · have hs' : s ≤ -7 := by omega
        nlinarith [sq_nonneg v, show (D:ℤ) ≤ 63 by omega]
      · have hs' : 7 ≤ s := by omega
        nlinarith [sq_nonneg v, show (D:ℤ) ≤ 63 by omega]
    have hb : -31 ≤ v ∧ v ≤ 31 := by
      constructor <;> by_contra! h
      · have hv' : v ≤ -32 := by omega
        nlinarith [sq_nonneg s, show (D:ℤ) ≤ 63 by omega]
      · have hv' : 32 ≤ v := by omega
        nlinarith [sq_nonneg s, show (D:ℤ) ≤ 63 by omega]
    simp only [box, rectangle, height, width, ite_eq_right hc, mem_product, mem_Icc]
    split at hv <;> omega

def prefixCount (z D : ℕ) : ℕ := z % 4096^(D+1) % 4095

/-- Sparse integer histogram with certified decoding at every cutoff. -/
theorem decode {α : Type*} (S : Finset α) (hS : S.card < 4095)
    (f : α → ℕ) (D : ℕ) :
    prefixCount (∑ x ∈ S, 4096^f x) D =
      ∑ x ∈ S, if f x ≤ D then 1 else 0 := by
  let g (x : α) := if f x ≤ D then 4096^f x else (0:ℕ)
  let j (x : α) := if f x ≤ D then 1 else (0:ℕ)
  have low : (∑ x ∈ S, 4096^f x) ≡ (∑ x ∈ S, g x) [MOD 4096^(D+1)] := by
    refine Nat.ModEq.sum fun x _ => ?_
    unfold g
    split
    · exact Nat.ModEq.refl _
    · exact Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow _ (by omega))
  have count : (∑ x ∈ S, g x) ≡ (∑ x ∈ S, j x) [MOD 4095] := by
    refine Nat.ModEq.sum fun x _ => ?_
    by_cases h : f x ≤ D
    · simp only [g, j, ite_eq_left h]
      simpa only [one_pow] using (show 4096 ≡ 1 [MOD 4095] by decide).pow (f x)
    · simp only [g, j, ite_eq_right h, Nat.ModEq.refl]
  have gb : (∑ x ∈ S, g x) < 4096^(D+1) := by
    calc
      _ ≤ S.card • (4096^D : ℕ) := by
        refine S.sum_le_card_nsmul g _ fun x _ => ?_
        unfold g
        split
        · exact Nat.pow_le_pow_right (by decide) (by assumption)
        · exact Nat.zero_le _
      _ < 4096^(D+1) := by
        rw [smul_eq_mul, pow_succ', Nat.mul_lt_mul_right (show (0:ℕ) < 4096^D by positivity)]
        omega
  have jb : (∑ x ∈ S, j x) < 4095 := by
    have h : (∑ x ∈ S, j x) ≤ S.card • (1:ℕ) :=
      S.sum_le_card_nsmul j _ fun x _ => by unfold j; split <;> omega
    simpa using lt_of_le_of_lt h (by simpa using hS : S.card • (1:ℕ) < 4095)
  unfold prefixCount
  unfold Nat.ModEq at low count
  rw [low, Nat.mod_eq_of_lt gb, count, Nat.mod_eq_of_lt jb]

def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accum f n + f n

theorem accum_eq (f : ℕ → ℕ) (n : ℕ) : accum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum, ih, sum_range_succ]

def symmSum (a : ℕ) (f : ℤ → ℕ) : ℕ :=
  accum (fun i => f ((i:ℤ) - a)) (2*a+1)

theorem symm_eq (a : ℕ) (f : ℤ → ℕ) :
    symmSum a f = ∑ i ∈ Icc (-(a:ℤ)) a, f i := by
  rw [symmSum, accum_eq]
  refine sum_bij (fun i _ => (i:ℤ) - a) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_Icc, mem_range] at *
    omega
  · intro i hi j hj h
    omega
  · intro j hj
    simp only [mem_Icc] at hj
    exact ⟨(j+a).toNat, mem_range.mpr (by omega), by omega⟩
  · intros; rfl

def index (c r : ℕ) (t : ℤ) (x : ℤ × ℤ) : ℕ :=
  if x.1 % 2 = t ∧ (normRow x.1 x.2).toNat % c = r
    then (normRow x.1 x.2).toNat else limit c + 1

def packed (c r : ℕ) (t : ℤ) : ℕ :=
  symmSum (height c) fun s => symmSum (width c) fun k => 4096 ^ index c r t (s,k)

def count (c D r : ℕ) (t : ℤ) : ℕ := prefixCount (packed c r t) D

theorem count_eq (c D r : ℕ) (t : ℤ) :
    count c D r t = ∑ x ∈ box c, if index c r t x ≤ D then 1 else 0 := by
  rw [count, ← decode (box c) (size c)]
  simp only [packed, box, rectangle, sum_product, symm_eq]

def variation (c D : ℕ) : ℕ :=
  accum (fun r => (count c D r 0 - count c D r 1) + (count c D r 1 - count c D r 0)) c

private theorem point (c D : ℕ) (h : ℤ → ℂ) (hc : 0 < c) (hd : D ≤ limit c)
    (hp : ∀ i : ℕ, i ≤ D → h i = h (i % c : ℕ)) (x : ℤ × ℤ) :
    (if normRow x.1 x.2 ≤ (D:ℤ) then row h x.1 x.2 else 0) =
      ∑ r ∈ range c,
        (((if index c r 0 x ≤ D then 1 else 0 : ℕ) : ℂ) -
         ((if index c r 1 x ≤ D then 1 else 0 : ℕ) : ℂ)) * h r := by
  obtain ⟨s,k⟩ := x
  let n := normRow s k
  have h0 : 0 ≤ n := by
    have a := row_identity s k
    unfold n
    nlinarith [sq_nonneg s, sq_nonneg (3*s + (if s%2 = 0 then 4 else 0) + 8*k)]
  by_cases hn : n ≤ (D:ℤ)
  · have he : h (normRow s k) = h (n.toNat % c : ℕ) := by
      have hh := hp n.toNat (by omega)
      rwa [Int.toNat_of_nonneg h0] at hh
    rw [sum_eq_single_of_mem (n.toNat % c) (mem_range.mpr (Nat.mod_lt _ hc))]
    · have hn' : n.toNat ≤ D := by omega
      have hD' : ¬limit c + 1 ≤ D := by omega
      by_cases hs : s%2 = 0
      · simp [row, index, hs, ← show n = normRow s k from rfl, hn, hn', hD']
        simpa [n] using he
      · have hs' : s%2 = 1 := by omega
        simp [row, index, hs', ← show n = normRow s k from rfl, hn, hn', hD']
        simpa [n] using he
    · intro r hr hne
      have hn' : n.toNat % c ≠ r := Ne.symm hne
      have hD' : ¬limit c + 1 ≤ D := by omega
      simp [index, ← show n = normRow s k from rfl, hn', hD']
  · have hi (t : ℤ) (r : ℕ) : ¬index c r t (s,k) ≤ D := by
      unfold index
      dsimp
      split <;> unfold n at hn <;> omega
    simp [hi, ← show n = normRow s k from rfl, hn]

def total (D : ℕ) (h : ℤ → ℂ) : ℂ :=
  ∑ s ∈ Icc (-23:ℤ) 23, ∑ k ∈ Icc (-28:ℤ) 28,
    if normRow s k ≤ (D : ℤ) then row h s k else 0

theorem total_eq (c D : ℕ) (h : ℤ → ℂ) (hc : 0 < c) (hd : D ≤ limit c)
    (hp : ∀ i : ℕ, i ≤ D → h i = h (i % c : ℕ)) :
    total D h = ∑ r ∈ range c, ((count c D r 0 : ℂ) - count c D r 1) * h r := by
  have hbox : box c ⊆ rectangle 23 28 := by
    intro x hx
    by_cases h1 : c = 1
    · simpa [box, height, width, h1] using hx
    · simp only [box, height, width, h1, ite_false, rectangle, mem_product, mem_Icc] at *
      omega
  have he : total D h =
      ∑ r ∈ range c, ((count c D r 0 : ℂ) - count c D r 1) * h r := by
    let f (x : ℤ × ℤ) := if normRow x.1 x.2 ≤ (D:ℤ) then row h x.1 x.2 else 0
    have ht : total D h = ∑ x ∈ rectangle 23 28, f x := by
      simp only [total, rectangle, sum_product, f]
      norm_num
    rw [ht, ← sum_subset hbox (f := f) (by
      intro x hx hnot
      exact ite_eq_right (fun H => hnot (cover hd H)))]
    simp only [f, point c D h hc hd hp]
    rw [sum_comm]
    simp only [count_eq, Nat.cast_sum, ← sum_sub_distrib, sum_mul]
  exact he

theorem estimate (c D : ℕ) (h : ℤ → ℂ) (hc : 0 < c) (hd : D ≤ limit c)
    (hp : ∀ i : ℕ, i ≤ D → h i = h (i % c : ℕ)) (hw : ∀ n, ‖h n‖ ≤ 1) :
    ‖total D h‖ ≤ variation c D := by
  rw [total_eq c D h hc hd hp, variation, accum_eq, Nat.cast_sum]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun r _ => ?_)
  rw [norm_mul]
  apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (hw _))
  generalize count c D r 0 = x
  generalize count c D r 1 = y
  rcases le_total x y with hxy | hyx
  · rw [norm_sub_rev, ← Nat.cast_sub hxy, Complex.norm_natCast, Nat.sub_eq_zero_of_le hxy, zero_add]
  · rw [← Nat.cast_sub hyx, Complex.norm_natCast, Nat.sub_eq_zero_of_le hyx, add_zero]

def check (c u : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => check c u i && decide (variation c (i+1)^2 ≤ 4*u^2*(i+1))

theorem check_spec {c u n : ℕ} (h : check c u n = true)
    {d : ℕ} (hd : 1 ≤ d) (hle : d ≤ n) : variation c d ^ 2 ≤ 4*u^2*d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : d = n+1
    · exact he.symm ▸ h.2
    · exact ih h.1 (by omega)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem one_ok : check 1 1 827 = true := by decide +kernel
theorem two_ok : check 2 2 63 = true := by decide +kernel
theorem three_ok : check 3 3 63 = true := by decide +kernel
theorem many_ok : check 64 4 63 = true := by decide +kernel

theorem periodic_mod {c : ℕ} {h : ℤ → ℂ} (hp : Function.Periodic h (c:ℤ)) (i : ℕ) :
    h i = h (i % c : ℕ) := by
  rw [Int.natCast_emod, Int.emod_def, mul_comm]
  exact (hp.sub_int_mul_eq _).symm

theorem twenty_three (n : ℕ) (hn : n ∈ Icc 1 23) :
    ((count 64 23 n 0 : ℤ) - count 64 23 n 1) =
      2 * (if n ∈ ({1,6,8,23} : Finset ℕ) then 1 else
        if n ∈ ({2,3,13,16} : Finset ℕ) then -1 else 0) := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  interval_cases n <;> decide +kernel

end Short
open Short

theorem finite_table (a : ℕ → ℝ)
    (hrec : ∀ h : ℤ → ℂ, (∑ n ∈ Icc 1 23, (2 * (a n : ℂ)) * h n) = total 23 h)
    (n : ℕ) (hn : n ∈ Icc 1 23) :
    a n = if n ∈ ({1,6,8,23} : Finset ℕ) then 1 else
        if n ∈ ({2,3,13,16} : Finset ℕ) then -1 else 0 := by
  let h : ℤ → ℂ := fun i => if i = n then 1 else 0
  have hp (i : ℕ) (hi : i ≤ 23) : h i = h (i % 64 : ℕ) := by
    rw [Nat.mod_eq_of_lt (by omega : i < 64)]
  have h64 : n ∈ range 64 := mem_range.mpr (by have := mem_Icc.mp hn; omega)
  have he := hrec h
  rw [Short.total_eq 64 23 h (by decide) (by decide) hp,
    sum_eq_single_of_mem n hn (by intro i _ hi; rw [show h i = 0 by simp [h, hi], mul_zero]),
    sum_eq_single_of_mem n h64 (by intro i _ hi; rw [show h i = 0 by simp [h, hi], mul_zero])] at he
  simp only [h, ite_true, mul_one] at he
  have ht := Short.twenty_three n hn
  have ht' := congrArg (fun x : ℤ => (x : ℂ)) ht
  push_cast at ht'
  apply Complex.ofReal_injective
  simp only [apply_ite Complex.ofReal, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero]
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (he.trans ht')

theorem finite_cover (s k : ℤ) (D : ℕ) (hd : D ≤ 827) (hn : normRow s k ≤ (D:ℤ)) :
    s ∈ Icc (-23:ℤ) 23 ∧ k ∈ Icc (-28:ℤ) 28 := by
  have ha := cover (c := 1) (D := D) (by simpa [limit] using hd) hn
  simpa [box, height, width, rectangle] using ha

theorem finite_rows (D c : ℕ) (h : ℤ → ℂ) (hD : 1 ≤ D) (hc : 0 < c)
    (hp : Function.Periodic h (c : ℤ)) (hw : ∀ n, ‖h n‖ ≤ 1)
    (hs : D ≤ 63 ∨ c = 1 ∧ D ≤ 827) :
    ‖∑ s ∈ Icc (-23:ℤ) 23, ∑ k ∈ Icc (-28:ℤ) 28,
      if normRow s k ≤ (D : ℤ) then row h s k else 0‖ ≤ 2 * c * Real.sqrt D := by
  suffices ∃ v : ℕ, ‖total D h‖ ≤ v ∧ v^2 ≤ 4*c^2*D by
    obtain ⟨v,hv,he⟩ := this
    refine le_trans hv ?_
    have hb : (v:ℝ)^2 ≤ 4*(c:ℝ)^2*D := by exact_mod_cast he
    have hsqrt : (2 * (c:ℝ) * Real.sqrt D)^2 = 4*(c:ℝ)^2*D := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
      ring
    exact le_of_sq_le_sq (hsqrt.symm ▸ hb) (by positivity)
  by_cases hl : c ≤ 3
  · have hd : D ≤ limit c := by unfold limit; split <;> omega
    refine ⟨_, estimate c D h hc hd (fun i _ => periodic_mod hp i) hw, ?_⟩
    interval_cases c
    · exact check_spec one_ok hD (by omega)
    · exact check_spec two_ok hD (by omega)
    · exact check_spec three_ok hD (by omega)
  · have hd : D ≤ 63 := by omega
    have hper (i : ℕ) (hi : i ≤ D) : h i = h (i % 64 : ℕ) := by
      rw [Nat.mod_eq_of_lt (by omega : i < 64)]
    refine ⟨_, estimate 64 D h (by decide) (by simpa [limit] using hd) hper hw, ?_⟩
    apply le_trans (check_spec many_ok hD hd)
    gcongr
    omega

#print axioms Short.decode
#print axioms Short.one_ok
#print axioms Short.two_ok
#print axioms Short.three_ok
#print axioms Short.many_ok
#print axioms Short.twenty_three
#print axioms finite_table
#print axioms finite_cover
#print axioms finite_rows

end E31
end

/- From signed/Signed31.lean -/
open Finset
noncomputable section
namespace E31.Signed

def S (a : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Icc 1 n, a j
def H (a : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Icc 1 n, a j / j
def energy (a : ℕ → ℝ) (n : ℕ) := H a n - S a n / n + 2 / Real.sqrt n

theorem scalar {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hs : s ≤ Real.sqrt x) :
    s / x - s / y ≤ 2 / Real.sqrt x - 2 / Real.sqrt y := by
  have hy := lt_of_lt_of_le hx hxy
  have ha := Real.sqrt_pos.mpr hx
  have hb := Real.sqrt_pos.mpr hy
  have hmon : 0 ≤ 1/x - 1/y := sub_nonneg.mpr (one_div_le_one_div_of_le hx hxy)
  calc
    _ = s * (1/x - 1/y) := by ring
    _ ≤ Real.sqrt x * (1/x - 1/y) := mul_le_mul_of_nonneg_right hs hmon
    _ = Real.sqrt x / x - Real.sqrt x / y := by ring
    _ ≤ _ := by
      rw [Real.sqrt_div_self', ← Real.sq_sqrt hy.le]
      rw [Real.sqrt_sq hb.le]
      field_simp
      nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y)]

theorem step {a : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (hs : S a n ≤ Real.sqrt n) :
    energy a (n+1) ≤ energy a n := by
  have e := scalar (show 0 < (n : ℝ) by positivity)
    (show (n : ℝ) ≤ ((n+1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ n) hs
  have h1 : H a (n+1) = H a n + a (n+1) / ((n+1 : ℕ) : ℝ) :=
    sum_Icc_succ_top (by omega : 1 ≤ n+1) (fun j => a j / (j : ℝ))
  have h2 : S a (n+1) = S a n + a (n+1) := sum_Icc_succ_top (by omega) a
  unfold energy
  rw [h1, h2, add_div]
  linarith

theorem tail {a : ℕ → ℝ} {m N : ℕ} (hm : 0 < m) (h : m ≤ N)
    (hs : ∀ n, m ≤ n → S a n ≤ Real.sqrt n) :
    H a N ≤ H a m - S a m / m + 2 / Real.sqrt m - 1 / Real.sqrt N := by
  have he : energy a N ≤ energy a m := by
    induction N, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (step (hm.trans_le hk) (hs k hk)).trans ih
  have e := div_le_div_of_nonneg_right (hs N h) (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
  rw [Real.sqrt_div_self'] at e
  unfold energy at he
  linarith [show 2 / Real.sqrt N = 1 / Real.sqrt N + 1 / Real.sqrt N by ring]

def Initial (a : ℕ → ℝ) : Prop :=
  ∀ n ∈ Icc 1 23, a n = if n ∈ ({1,6,8,23} : Finset ℕ) then 1
    else if n ∈ ({2,3,13,16} : Finset ℕ) then -1 else 0

theorem eval23 {a : ℕ → ℝ} (hi : Initial a) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 23, a n * f n) =
      (f 1 + (f 6 + (f 8 + f 23))) - (f 2 + (f 3 + (f 13 + f 16))) := by
  let P : Finset ℕ := {1,6,8,23}
  let M : Finset ℕ := {2,3,13,16}
  have hp : (Icc 1 23).filter (· ∈ P) = P := by
    ext n
    simp [P]
    omega
  have hm : (Icc 1 23).filter (· ∈ M) = M := by
    ext n
    simp [M]
    omega
  calc
    _ = ∑ n ∈ Icc 1 23, ((if n ∈ P then f n else 0) - (if n ∈ M then f n else 0)) := by
      refine sum_congr rfl fun n hn => ?_
      rw [hi n hn]
      by_cases h : n ∈ P
      · have e : n ∉ M := by simp [P] at h; simp [M]; omega
        change (if n ∈ P then (1 : ℝ) else if n ∈ M then -1 else 0) * _ = _
        simp [h,e]
      · change (if n ∈ P then (1 : ℝ) else if n ∈ M then -1 else 0) * _ = _
        by_cases e : n ∈ M <;> simp [h,e]
    _ = _ := by
      rw [sum_sub_distrib, ← sum_filter, ← sum_filter, hp, hm]
      norm_num [P,M]

theorem values {a : ℕ → ℝ} (hi : Initial a) :
    S a 23 = 0 ∧ H a 23 = 5201/14352 := by
  constructor
  · simpa [S] using eval23 hi (fun _ => 1)
  · unfold H
    simp_rw [div_eq_mul_inv]
    rw [eval23 hi (fun n => (n : ℝ)⁻¹)]
    norm_num

theorem small {a : ℕ → ℝ} (hi : Initial a) {N : ℕ} (hn : N ≤ 23) :
    H a N ≤ 1 := by
  have h : (Icc 1 23).filter (· ≤ N) = Icc 1 N := by
    ext n
    simp only [mem_filter, mem_Icc]
    omega
  have he : H a N = ∑ n ∈ Icc 1 23, a n * (if n ≤ N then (n : ℝ)⁻¹ else 0) := by
    unfold H
    rw [← h, sum_filter]
    simp [mul_ite, div_eq_mul_inv]
  rw [he, eval23 hi (fun n => if n ≤ N then (n : ℝ)⁻¹ else 0)]
  interval_cases N <;> norm_num

theorem signed_tail {a : ℕ → ℝ} (hi : Initial a)
    (hs : ∀ n, 23 ≤ n → (∑ j ∈ Icc 1 n, a j) ≤ Real.sqrt n)
    {N : ℕ} (hn : 23 ≤ N) :
    (∑ j ∈ Icc 1 N, a j / j) ≤ 5201/14352 + 2 / Real.sqrt 23 - 1 / Real.sqrt N := by
  obtain ⟨hS,hH⟩ := values hi
  change H a N ≤ _
  simpa only [hS,hH,zero_div,sub_zero,Nat.cast_ofNat] using
    tail (a := a) (by decide : 0 < 23) hn hs

theorem signed_bound {a : ℕ → ℝ} (hi : Initial a)
    (hs : ∀ n, 23 ≤ n → (∑ j ∈ Icc 1 n, a j) ≤ Real.sqrt n)
    (N : ℕ) : (∑ j ∈ Icc 1 N, a j / j) ≤ 1 := by
  rcases le_total N 23 with hn | hn
  · exact small hi hn
  have h : 4 ≤ Real.sqrt 23 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have ht : 2 / Real.sqrt 23 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity : 0 < Real.sqrt 23)]
    linarith
  exact (signed_tail hi hs hn).trans (by linarith [show 0 ≤ 1 / Real.sqrt N by positivity])

#print axioms scalar
#print axioms tail
#print axioms values
#print axioms small
#print axioms signed_tail
#print axioms signed_bound
end E31.Signed
end

noncomputable section
namespace E31
open Finset FieldTarget.CylinderThesis.Ellipse

theorem radius (X : ℝ) (hx : 1 ≤ X) :
    ∃ N : ℕ, 23*(N:ℝ)^2 ≤ 16*X ∧ 16*X < 23*((N:ℝ)+1)^2 := by
  let r := Real.sqrt (16*X/23)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r^2 = 16*X/23 := Real.sq_sqrt (by linarith)
  refine ⟨⌊r⌋₊, ?_, ?_⟩
  · nlinarith [Nat.floor_le hr, (Nat.cast_nonneg (α := ℝ) ⌊r⌋₊)]
  · nlinarith [Nat.lt_floor_add_one r]

theorem twice_sharp (X : ℝ) (hx : 1 ≤ X) (c : ℕ) (hc : 0 < c)
    (h : ℤ → ℂ) (hp : Function.Periodic h (c:ℤ)) (hw : ∀ n, ‖h n‖ ≤ 1) :
    ‖∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, ((reps A n : ℂ) - (reps B n : ℂ)) * h n‖ ≤
      2 * c * Real.sqrt X := by
  by_cases hs : ⌊X⌋₊ ≤ 63
  · have hd : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hx)
    rw [rows_generic h ⌊X⌋₊ _ _ (fun s k => finite_cover s k _ (by omega))]
    exact (finite_rows _ _ h hd hc hp hw (.inl hs)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le (by linarith))) (by positivity))
  have hx64 : 64 ≤ X := by
    exact_mod_cast (Nat.le_floor_iff (by linarith : 0 ≤ X)).mp (show 64 ≤ ⌊X⌋₊ by omega)
  obtain ⟨N, hl, hu⟩ := radius X hx
  rw [rows_eq h X N hl hu]
  by_cases he : c = 1
  · subst c
    have hn : 6 ≤ N := by
      by_contra! hn
      have hn' : (N:ℝ) ≤ 5 := by exact_mod_cast (show N ≤ 5 by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    simpa using one_closed X N h (by simpa using hp) hw hl hu hn
  have hrow (s : ℤ) (_ : s ∈ Icc (-(N:ℤ)) N) :
      ‖(∑ k ∈ Icc ⌈lo X s⌉ ⌊hi X s⌋, row h s k) -
        (len X s : ℂ) * mean c (row h s)‖ ≤ 5*(c:ℝ)/9 := by
    simpa only [hi_sub_lo, if_neg he] using
      round_closed hc (row_periodic hp s) (row_norm hw s) (lo_le_hi X s)
  have t := rounded_layers hc (mean_periodic hp) (mean_sum_zero hc hp)
    (mean_norm hc hw) (by linarith : (65/9:ℝ)^2 ≤ X) hl
    (fun s => ∑ k ∈ Icc ⌈lo X s⌉ ⌊hi X s⌋, row h s k) hrow
  linarith

def signed (n : ℕ) : ℝ := ((reps A n : ℝ) - (reps B n : ℝ))/2

theorem sharp (X : ℝ) (hx : 1 ≤ X) (c : ℕ) (hc : 0 < c)
    (h : ℤ → ℂ) (hp : Function.Periodic h (c:ℤ)) (hw : ∀ n, ‖h n‖ ≤ 1) :
    ‖∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, (signed n : ℂ) * h n‖ ≤ c * Real.sqrt X := by
  have t := twice_sharp X hx c hc h hp hw
  simp only [signed, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_intCast,
    Complex.ofReal_ofNat, div_mul_eq_mul_div, ← Finset.sum_div, norm_div, Complex.norm_ofNat]
  linarith

#print axioms radius
#print axioms twice_sharp
#print axioms sharp
end E31
end


noncomputable section
namespace E31
open Finset FieldTarget.CylinderThesis.Ellipse

theorem initial : Signed.Initial signed := by
  apply finite_table signed
  intro h
  rw [← show (∑ n ∈ Icc (1 : ℕ) 23, ((reps A n : ℂ) - (reps B n : ℂ)) * h n) = Short.total 23 h from
    rows_generic h 23 _ _ (fun s k => finite_cover s k 23 (by decide))]
  refine sum_congr rfl fun n _ => ?_
  unfold signed
  push_cast
  ring

theorem sharp_one (n : ℕ) (hn : 1 ≤ n) :
    |∑ i ∈ Icc 1 n, signed i| ≤ Real.sqrt n := by
  have h := sharp n (by exact_mod_cast hn) 1 (by decide) (fun _ => 1)
    (fun _ => rfl) (fun _ => by simp)
  simpa only [Nat.floor_natCast, mul_one, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs, Nat.cast_one, one_mul] using h

theorem harmonic (n : ℕ) : (∑ i ∈ Icc 1 n, signed i / i) ≤ 1 :=
  Signed.signed_bound initial (fun m hm => (le_abs_self _).trans (sharp_one m (by omega))) n

theorem sharp_at_one : |∑ i ∈ Icc 1 1, signed i| = Real.sqrt 1 := by
  simp [initial 1 (by simp)]

def residue (X : ℝ) (c r : ℕ) : ℝ :=
  ∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, if n % c = r then signed n else 0

theorem residue_l1 (X : ℝ) (hx : 1 ≤ X) (c : ℕ) (hc : 0 < c) :
    ∑ r ∈ range c, |residue X c r| ≤ (c : ℝ) * Real.sqrt X := by
  let s (r : ℕ) : ℝ := if 0 ≤ residue X c r then 1 else -1
  let h (n : ℤ) : ℂ := s (n % c).toNat
  have hp : Function.Periodic h (c:ℤ) := by
    intro n
    simp [h]
  have hb (n : ℤ) : ‖h n‖ ≤ 1 := by
    unfold h s
    split <;> simp
  have ht := sharp X hx c hc h hp hb
  have he : (∑ r ∈ range c, |residue X c r| : ℝ) =
      ∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, signed n * s (n % c) := by
    calc
      _ = ∑ r ∈ range c, residue X c r * s r := by
        refine sum_congr rfl fun r _ => ?_
        unfold s
        split
        · rename_i hr; simp [abs_of_nonneg hr]
        · rename_i hr; simp [abs_of_neg (not_le.mp hr)]
      _ = _ := by
        simp only [residue, sum_mul, ite_mul, zero_mul]
        rw [sum_comm]
        refine sum_congr rfl fun n _ => ?_
        rw [sum_eq_single_of_mem (n%c) (mem_range.mpr (Nat.mod_lt _ hc))]
        · simp
        · intro r _ hr
          simp [Ne.symm hr]
  rw [he]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, h, ← Int.natCast_emod,
    Int.toNat_natCast] using ht

#print axioms initial
#print axioms sharp_one
#print axioms harmonic
#print axioms sharp_at_one
#print axioms residue_l1
end E31
end
