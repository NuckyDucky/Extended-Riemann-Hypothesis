import EllipseCycle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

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
