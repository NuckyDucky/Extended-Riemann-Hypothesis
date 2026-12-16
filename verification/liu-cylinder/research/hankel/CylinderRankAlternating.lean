import CylinderRankComplete

/-! The signs of the interpolating coefficients agree across all
odd primes. Positive and negative parts are the odd and even indices
in the same Newton list. -/
noncomputable section
namespace FieldTarget.RankPaint
open Finset Polynomial
open scoped Classical

def alternating (s : ℝ) (P : ℝ[X]) := ∀ k : ℕ, 0 ≤ s * (-1:ℝ)^k * P.coeff k

theorem alternating_mul {s r : ℝ} {P Q : ℝ[X]} (h : alternating s P)
    (g : alternating r Q) : alternating (s*r) (P*Q) := by
  intro k
  rw [coeff_mul,mul_sum]
  refine sum_nonneg fun ij hij => ?_
  rw [← mem_antidiagonal.mp hij,pow_add]
  convert mul_nonneg (h ij.1) (g ij.2) using 1
  ring

theorem alternating_prod (s : Finset ℕ) (r : ℝ) (P : ℕ → ℝ[X])
    (h : ∀ i ∈ s, alternating r (P i)) : alternating (r^s.card) (∏ i ∈ s, P i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    by_cases hk : k = 0 <;> simp [coeff_one,hk]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',prod_insert hi]
    exact alternating_mul (h i (mem_insert_self ..))
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem point_nonneg {j : ℕ} (hj : 2 ≤ j) (t : ℕ) : 0 ≤ point t j :=
  pow_nonneg (Real.log_nonneg (by exact_mod_cast show 1 ≤ j by omega)) _

theorem divisor_sign {x y s : ℝ} (hy : 0 ≤ y) (hs : s * (x-y)⁻¹ ≤ 0) :
    alternating s (Lagrange.basisDivisor x y) := by
  intro k
  rw [Lagrange.basisDivisor,coeff_C_mul,coeff_sub,coeff_X,coeff_C]
  by_cases h : k = 0
  · subst k
    norm_num
    linarith only [mul_nonpos_of_nonpos_of_nonneg hs hy]
  by_cases h' : k = 1
  · subst k
    norm_num
    linarith only [hs]
  simp [h,h']

theorem alternating_basis {t p W : ℕ} (ht : 0 < t) (hp : p ∈ grid W) :
    alternating ((-1:ℝ)^(p-2)) (Lagrange.basis (grid W) (point t) p) := by
  obtain ⟨hp₂,hpw⟩ := mem_Icc.mp hp
  have hs : (grid W).erase p = Ico 2 p ∪ Ioc p W := by
    ext i
    simp only [grid,mem_erase,mem_Icc,mem_union,mem_Ico,mem_Ioc]
    omega
  have hd : Disjoint (Ico 2 p) (Ioc p W) :=
    disjoint_left.mpr fun _ hl hr => (mem_Ico.mp hl).2.not_ge (mem_Ioc.mp hr).1.le
  let f := fun j => Lagrange.basisDivisor (point t p) (point t j)
  have hl : alternating ((-1:ℝ)^(Ico 2 p).card) (∏ i ∈ Ico 2 p, f i) := by
    refine alternating_prod _ _ f fun i hi => ?_
    obtain ⟨h₂,hip⟩ := mem_Ico.mp hi
    apply divisor_sign (point_nonneg h₂ _)
    rw [neg_one_mul,neg_nonpos]
    exact inv_nonneg.mpr (sub_nonneg.mpr (point_lt ht h₂ hip).le)
  have hr : alternating ((1:ℝ)^(Ioc p W).card) (∏ i ∈ Ioc p W, f i) := by
    refine alternating_prod _ _ f fun i hi => ?_
    obtain ⟨hpi,_⟩ := mem_Ioc.mp hi
    apply divisor_sign (point_nonneg (hp₂.trans hpi.le) _)
    rw [one_mul]
    exact inv_nonpos.mpr (sub_nonpos.mpr (point_lt ht hp₂ hpi).le)
  rw [Lagrange.basis,hs,prod_union hd]
  simpa only [Nat.card_Ico,one_pow,mul_one] using alternating_mul hl hr

theorem odd_coeff {t W : ℕ} (ht : 0 < t) {p : Nat.Primes} (hp : p.val ≤ W)
    (ho : Odd p.val) (k : ℕ) :
    (basisAt t W p).coeff k =
      if Odd k then |(basisAt t W p).coeff k| else -|(basisAt t W p).coeff k| := by
  have hh := alternating_basis (t:=t) (p:=p.val) (W:=W) ht
    (mem_Icc.mpr ⟨p.property.two_le,hp⟩) k
  have he : (-1:ℝ)^(p.val-2) = -1 := by
    calc
      _ = (-1:ℝ)^(p.val-2+2) := by rw [pow_add]; norm_num
      _ = -1 := by rw [Nat.sub_add_cancel p.property.two_le, ho.neg_one_pow]
  rw [he] at hh
  change 0 ≤ -1 * (-1:ℝ)^k * (basisAt t W p).coeff k at hh
  split
  · next h =>
    rw [h.neg_one_pow] at hh
    exact (abs_of_nonneg (by linarith only [hh])).symm
  · next h =>
    rw [((Nat.even_or_odd k).resolve_right h).neg_one_pow] at hh
    rw [abs_of_nonpos (by linarith only [hh]),neg_neg]

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms alternating_basis
#print axioms odd_coeff
