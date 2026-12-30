import PrimeOrbLinear29
import PrimeOrbFull29

/-!
# A triangular cut for an exceptional end column

The other columns are treated as in PrimeOrb.Rectangle. For the exceptional
column only the lower triangle of one reflected factor is charged. The first
nonzero fibre of the mask determines the surviving right input.
-/
noncomputable section
namespace PrimeOrb.Triangle
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1200000

variable {w r C : ℕ}

/-- At the extreme width the reflected split has a single summand. -/
theorem factor (z : Term w) (hz : Binary z) (hu : z.u = 0) :
    ∃ A B : Label w → Label w → ℤ, (∀ a d, |A a d| ≤ 2^w) ∧
      ∀ a b c d, read z ((a,b),(c,d)) = A a d * B b c := by
  let y := CylinderShop.flip z
  have card : Fintype.card (Pair y.v) = 1 := by
    rw [card_pair,show y.v = 0 from hu]
    norm_num
  obtain ⟨p,hp⟩ := Fintype.card_eq_one_iff.mp card
  refine ⟨fun a d => CylinderShop.top y a d p.1 p.2,
    fun b c => CylinderShop.bottom y c b p.2 p.1,
    fun _ _ => CylinderShop.small_top (CylinderShop.flip_binary hz) _ _ _ _,?_⟩
  intro a b c d
  change z.contract a b c d = _
  rw [← CylinderShop.flip_eq z a b c d,CylinderShop.trace_split]
  exact sum_eq_single_of_mem p (mem_univ p) fun q _ hq => (hq (hp q)).elim

/-- Index an equation by its input fibre b and by d ≤ b. -/
abbrev Lower (w : ℕ) := (b : Label w) × Fin (b.val+1)

theorem lower_card (w : ℕ) :
    2 * Fintype.card (Lower w) = 2^(2*w) + 2^w := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Label, Fin.sum_univ_eq_sum_range (fun i => i+1)]
  rw [show 2*w = w+w by omega,pow_add]
  suffices h : ∀ n : ℕ, 2 * (∑ i ∈ range n, (i+1)) = n*n+n from h _
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,mul_add,ih]; ring

def triRow (A : Label w → Label w → ℤ) (p : Lower w) (x : Pair w) : ℤ :=
  if x.2 = p.1 then A x.1 (Fin.castLE p.1.isLt p.2) else 0

/-- F kills these rows. On its first nonzero fibre the remaining factors
vanish before multiplication by the second face pair. -/
theorem first (A B : Label w → Label w → ℤ) (f : Pair w → ℤ)
    (ker : ∀ p : Lower w, ∑ x, f x * triRow A p x = 0)
    (ne : ∃ x, f x ≠ 0) :
    ∃ q : Pair w, f q ≠ 0 ∧ ∑ x, f x * (A x.1 q.2 * B x.2 q.1) = 0 := by
  let S := univ.filter (fun b : Label w => ∃ a, f (a,b) ≠ 0)
  obtain ⟨⟨a,b⟩,hne⟩ := ne
  have ns : S.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,a,hne⟩⟩
  let d := S.min' ns
  obtain ⟨c,hc⟩ := (mem_filter.mp (show d ∈ S from min'_mem S ns)).2
  refine ⟨(c,d),hc,?_⟩
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_eq_zero
  intro b _
  by_cases h : d ≤ b
  · let p : Lower w := ⟨b,⟨d.val,Nat.lt_succ_of_le h⟩⟩
    have hm := ker p
    rw [Fintype.sum_prod_type] at hm
    simp only [triRow,p,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at hm
    change (∑ a, f (a,b) * (A a d * B b c)) = 0
    simp_rw [← mul_assoc]
    rw [← sum_mul,show (∑ a, f (a,b) * A a d) = 0 from hm,zero_mul]
  · apply sum_eq_zero
    intro a _
    have z : f (a,b) = 0 := by
      by_contra e
      exact h (min'_le S b (mem_filter.mpr ⟨mem_univ _,a,e⟩))
    simp [z]

abbrev Other (t : Fin r → Term w) (p : Fin r) :=
  (j : {j // j ≠ p}) × Pair (t j.val).v

theorem other_card (t : Fin r → Term w) (p : Fin r) :
    Fintype.card (Other t p) + 4^(t p).v = ∑ j, (4:ℕ)^(t j).v := by
  rw [Fintype.card_sigma]
  simp_rw [card_pair, pow_mul,show (2:ℕ)^2 = 4 by decide]
  let s := univ.erase p
  have eq : ∀ j, j ∈ s ↔ j ≠ p := by simp [s]
  rw [← sum_subtype s eq (fun j => (4:ℕ)^(t j).v)]
  exact sum_erase_add _ _ (mem_univ _)


theorem triangular (hw : 0 < w) (hc : 0 < C) (t : Fin r → Term w)
    (ht : ∀ j, Binary (t j)) (p : Fin r) (hu : (t p).u = 0)
    (room : (C+3)*(Fintype.card (Other t p) + Fintype.card (Lower w)) ≤ C*2^(2*w)) :
    Separates C t := by
  obtain ⟨A,B,bound,split⟩ := factor (t p) (ht p) hu
  let K := Other t p ⊕ Lower w
  let W : K → Pair w → ℤ := Sum.elim
    (fun j x => CylinderShop.top (t j.1.val) x.1 x.2 j.2.1 j.2.2) (triRow A)
  have small (j : K) (x : Pair w) : |W j x| ≤ 2^w := by
    cases j with
    | inl j => exact CylinderShop.small_top (ht _) _ _ _ _
    | inr j =>
      change |triRow A j x| ≤ _
      unfold triRow
      split
      · exact bound _ _
      · simp
  have cost (j : K) : ∑ x, |W j x| ≤ (2:ℤ)^(3*w) := by
    apply (sum_le_sum (s := univ) (fun x _ => small j x)).trans
    rw [sum_const,card_univ,card_pair,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
      ← pow_add,show 2*w+w=3*w by omega]
  have space : (C*w+3*w)*Fintype.card K ≤ (C*w)*Fintype.card (Pair w) := by
    rw [Fintype.card_sum,card_pair,← add_mul,mul_right_comm,mul_right_comm C w]
    exact Nat.mul_le_mul_right w room
  obtain ⟨f,hf,ker,ne⟩ := Box.kernel W (by omega)
    (by rw [card_pair]; positivity) (Nat.mul_pos hc hw) (H := 2^(C*w)) (Nat.le_succ _)
    cost space
  obtain ⟨q,hq,special⟩ := first A B f (fun j => ker (.inr j)) ne
  have kill (j : Fin r) : ∑ x, f x * read (t j) (x,q) = 0 := by
    by_cases h : j = p
    · subst j
      simp_rw [show ∀ x : Pair w, read (t p) (x,q) = A x.1 q.2 * B x.2 q.1 from
        fun x => split x.1 x.2 q.1 q.2]
      exact special
    simp only [CylinderTest.read,CylinderShop.trace_split,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    simp_rw [← mul_assoc]
    rw [← sum_mul]
    exact mul_eq_zero_of_left (ker (.inl ⟨⟨j,h⟩,a⟩)) _
  let l := fun x : Pair w => (x,q)
  have hl : Function.Injective l := fun _ _ eq => congrArg Prod.fst eq
  obtain ⟨g,hg,pair⟩ := Rectangle.place (Int.natCast_nonneg _) l hl f hf
  refine ⟨g,fun x => ?_,fun j => (pair (read (t j))).trans (kill j),?_⟩
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hg x
  · rw [pair]
    simpa only [l,target,← Prod.ext_iff,mul_ite,mul_one,mul_zero,sum_ite_eq',
      mem_univ,ite_true] using hq

theorem charge (t : Fin r → Term w) (p : Fin r) (hv : (t p).v = w)
    (small : 3*(∑ j, (4:ℕ)^(t j).v) ≤ 4*4^w) :
    6*(Fintype.card (Other t p) + Fintype.card (Lower w)) ≤ 5*2^(2*w)+3*2^w := by
  have h := other_card t p
  rw [hv] at h
  have a : (2:ℕ)^(2*w) = 4^w := by rw [pow_mul]; rfl
  have b := lower_card w
  omega

/-- Any number of remaining columns is allowed within the stated charge. -/
theorem endpoint (hw : 3 ≤ w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (p : Fin r) (hv : (t p).v = w)
    (small : 3*(∑ j, (4:ℕ)^(t j).v) ≤ 4*4^w) : Separates 33 t := by
  have width := (t p).width
  apply triangular (by omega) (by decide) t ht p (by omega)
  have h := charge t p hv small
  have a : 8 * 2^w ≤ (2:ℕ)^(2*w) := by
    rw [show (8:ℕ) = 2^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem endpoint_two (t : Fin r → Term 2) (ht : ∀ j, Binary (t j))
    (p : Fin r) (hv : (t p).v = 2)
    (small : 3*(∑ j, (4:ℕ)^(t j).v) ≤ 4*4^2) : Separates 45 t := by
  have width := (t p).width
  apply triangular (by decide) (by decide) t ht p (by omega)
  have h := charge t p hv small
  norm_num at h ⊢
  omega


theorem dichotomy {w : ℕ} (hw : 0 < w) (t : Fin (w+1) → Term w) :
    (∃ i ≤ w, 12*(∑ j, Rectangle.load (t j) (2*i)) + 8 ≤ 11*2^(2*w)) ∨
    ((∃ j, (t j).v = w) ∧ 3*(∑ j, (4:ℕ)^(t j).v) ≤ 4*4^w) := by
  rcases Occupancy.full (fun j => (t j).v)
    (fun j => by have := (t j).width; omega) hw with ⟨i,hi,e⟩ | h
  · left
    refine ⟨i,hi,?_⟩
    rw [pow_mul]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 12
      (sum_le_sum (fun j _ => Rectangle.even_scale_bound (t j) hi))) 8).trans e
  · exact Or.inr h

theorem one_more (hw : 3 ≤ w) (t : Fin (w+1) → Term w)
    (ht : ∀ j, Binary (t j)) : Separates 33 t := by
  rcases dichotomy (by omega) t with ⟨i,hi,e⟩ | ⟨⟨p,hp⟩,small⟩
  · exact Rectangle.scale_power (by omega) (s := 2*i) (by omega) t ht (by decide) (by omega)
  · exact endpoint hw t ht p hp small

theorem at_two (t : Fin (2+1) → Term 2) (ht : ∀ j, Binary (t j)) : Separates 45 t := by
  rcases dichotomy (w := 2) (by decide) t with ⟨i,hi,e⟩ | ⟨⟨p,hp⟩,small⟩
  · exact Rectangle.scale_power (by decide) (s := 2*i) (by omega) t ht (by decide) (by omega)
  · exact endpoint_two t ht p hp small

theorem up_to_next (hw : 3 ≤ w) (t : Fin r → Term w)
    (ht : ∀ j, Binary (t j)) (hr : r ≤ w+1) : Separates 33 t := by
  by_cases e : r = w+1
  · subst r
    exact one_more hw t ht
  · exact Rectangle.up_to_width (by omega) t ht (by omega)

#print axioms dichotomy
#print axioms one_more
#print axioms at_two
#print axioms up_to_next

#print axioms triangular
#print axioms endpoint
#print axioms endpoint_two

#print axioms factor
#print axioms lower_card
#print axioms first
#print axioms other_card

end PrimeOrb.Triangle
end
