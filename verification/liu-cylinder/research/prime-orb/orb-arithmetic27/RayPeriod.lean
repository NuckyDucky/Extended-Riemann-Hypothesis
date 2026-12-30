import RaySignal

/-! ## Exact period sums for the signed perturbation -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {n : ℕ} {C : Finset Cell} {h R : ℝ}

lemma box_indices (hh : 0 < h) (v a : ℝ) (m : ℕ) (k : ℤ) :
    (a ≤ v+k*h ∧ v+k*h < a+m*h) ↔
    k ∈ Finset.Ico ⌈(a-v)/h⌉ (⌈(a-v)/h⌉+(m:ℤ)) := by
  have eq : k-(m:ℤ) < ⌈(a-v)/h⌉ ↔ k < ⌈(a-v)/h⌉+(m:ℤ) := sub_lt_iff_lt_add
  rw [Finset.mem_Ico,Int.ceil_le,← eq,Int.lt_ceil,Int.cast_sub,Int.cast_natCast,
    div_le_iff₀ hh,lt_div_iff₀ hh]
  constructor <;> intro p <;> constructor <;> linarith only [p.1,p.2]

lemma box_total (hh : 0 < h) (v a : ℝ) (m : ℕ) (S : Finset ℤ) :
    ∑ k ∈ S, box a (a+m*h) (v+k*h) ≤ m := by
  unfold box
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hc : Finset.card (S.filter (fun k : ℤ => a ≤ v+k*h ∧ v+k*h < a+m*h)) ≤
      (Finset.Ico ⌈(a-v)/h⌉ (⌈(a-v)/h⌉+(m:ℤ))).card :=
    card_le_card fun k hk => (box_indices hh v a m k).mp (mem_filter.mp hk).2
  simpa using (Nat.cast_le.mpr hc : (_:ℝ) ≤ _)

lemma single_total (hh : 0 < h) (v : ℝ) (S : Finset ℤ) (hs : ⌈(0-v)/h⌉ ∈ S) :
    ∑ k ∈ S, box 0 h (v+k*h) = 1 := by
  have test (k : ℤ) : (0 ≤ v+k*h ∧ v+k*h < h) ↔ k = ⌈(0-v)/h⌉ := by
    have b := box_indices hh v 0 1 k
    rw [mem_Ico] at b
    simp only [Nat.cast_one,one_mul,zero_add] at b
    rw [b]; omega
  simp only [box,test]
  simp only [sum_ite_eq',ite_eq_left hs]

def supportBox (h R v : ℝ) := Finset.Icc ⌈(0-v)/h⌉ ⌊(R-v)/h⌋

lemma pad {f : ℝ → ℝ} (hf : ∀ v : ℝ, ¬(0 ≤ v ∧ v < R) → f v = 0)
    (hh : 0 < h) (v : ℝ) (S : Finset ℤ) :
    ∃ A : Finset ℤ, S ⊆ A ∧ (∑ k ∈ A, box 0 h (v+k*h) = 1) ∧
      (∑ k ∈ A, (f (v+k*h)-f (v+k*h-h))) = 0 := by
  let G := supportBox h R v
  let H := G.image (fun k => k+1)
  let A := insert ⌈(0-v)/h⌉ (S ∪ (G ∪ H))
  have ga : G ⊆ A := fun k hk => mem_insert_of_mem (mem_union_right _ (mem_union_left _ hk))
  have ha : H ⊆ A := fun k hk => mem_insert_of_mem (mem_union_right _ (mem_union_right _ hk))
  have zero (k : ℤ) (hk : k ∉ G) : f (v+k*h) = 0 := by
    apply hf
    rintro ⟨a,b⟩
    apply hk
    unfold G supportBox
    rw [mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ hh,le_div_iff₀ hh]
    constructor <;> linarith only [a,b]
  have shift (k : ℤ) (hk : k ∉ H) : f (v+k*h-h) = 0 := by
    rw [show v+k*h-h = v+((k-1:ℤ):ℝ)*h by push_cast;ring]
    exact zero _ fun i => hk (mem_image.mpr ⟨k-1,i,by omega⟩)
  refine ⟨A,(fun k hk => mem_insert_of_mem (mem_union_left _ hk)),single_total hh v _ (mem_insert_self ..),?_⟩
  rw [sum_sub_distrib,sub_eq_zero,← sum_subset ga (fun k _ hk => zero k hk),
    ← sum_subset ha (fun k _ hk => shift k hk)]
  unfold H
  rw [sum_image (by intro a _ b _ e; exact add_right_cancel e)]
  exact sum_congr rfl (fun k _ => by push_cast; congr 1; ring)

theorem pulse_sum (t : Tree n 0 R C) (hh : 0 < h) (σ : Signs C) (v : ℝ) (S : Finset ℤ) :
    ∃ A : Finset ℤ, S ⊆ A ∧ ∑ k ∈ A, pulse n h σ (v+k*h) = sgn σ none := by
  obtain ⟨A,sub,a,b⟩ := pad (fun _ => t.stair_out σ) hh v S
  refine ⟨A,sub,?_⟩
  unfold pulse
  rw [sum_add_distrib,← mul_sum,a,b,mul_one,add_zero]

#print axioms box_total
#print axioms single_total
#print axioms pulse_sum
end OrbArithmetic.Sharp
