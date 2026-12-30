import Mathlib

/-! Finite duality for the cubic cost. No asymptotic statement about the
primes is taken as an axiom. The final series test is an implication from
the two indicated comparison estimates. -/
noncomputable section
namespace GrandRH.MatchingBudget
open Finset Filter Topology
variable {ι : Type*} [Fintype ι]

def cost (w : ι → ℝ) (D : ι → ℂ) (d : ℂ) := ∑ i, w i * ‖D i - d‖

theorem centered (D a : ι → ℂ) (d : ℂ) (h : ∑ i, a i = 0) :
    ∑ i, a i * (D i - d) = ∑ i, a i * D i := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, h, zero_mul, sub_zero]

theorem dual (w : ι → ℝ) (D a : ι → ℂ) (d : ℂ) (L : ℝ)
    (h : ∑ i, a i = 0) (lim : ∀ i, ‖a i‖ ≤ L * w i) :
    ‖∑ i, a i * D i‖ ≤ L * cost w D d := by
  rw [← centered D a d h,cost,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun i _ => ?_))
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lim i) (norm_nonneg _)

theorem tolerance (w : ι → ℝ) (D a : ι → ℂ) (d y : ℂ) (L e : ℝ)
    (h : ∑ i, a i = 0) (lim : ∀ i, ‖a i‖ ≤ L * w i)
    (match_y : ‖y - ∑ i, a i * D i‖ ≤ e) (p : 0 < L) :
    (‖y‖ - e)/L ≤ cost w D d := by
  rw [div_le_iff₀ p,mul_comm]
  have t := norm_sub_norm_le y (∑ i, a i * D i)
  linarith [dual w D a d L h lim]

/-- A two-site interpolation, with opposite coefficients and no leftover. -/
theorem chord (u v y : ℂ) (hne : u ≠ v) :
    ∃ x : ℂ, x*u + (-x)*v = y ∧ ‖x‖ = ‖y‖ / ‖u-v‖ := by
  refine ⟨y/(u-v),?_,norm_div _ _⟩
  rw [neg_mul,← sub_eq_add_neg,← mul_sub,div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]

/-- Use local amplitude and an exterior derivative bound at the same time. -/
theorem local_bound (w b : ι → ℝ) (D a : ι → ℂ) (d : ℂ) (L J : ℝ)
    (h : ∑ i, a i = 0) (lim : ∀ i, ‖a i * (D i-d)‖ ≤ L*(w i*‖D i-d‖) + J*b i) :
    ‖∑ i, a i * D i‖ ≤ L * cost w D d + J * ∑ i, b i := by
  rw [← centered D a d h,cost, mul_sum, mul_sum,← sum_add_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => lim i)

theorem letters (x z : ι → ℂ) (b : ℝ)
    (hx : ∀ i, ‖x i‖ ≤ 2) (hz : ∀ i, ‖z i‖ ≤ b) :
    ‖∑ i, x i * z i‖ ≤ Fintype.card ι * (2*b) := by
  refine (norm_sum_le _ _).trans ?_
  have h (i : ι) : ‖x i*z i‖ ≤ 2*b := by
    rw [norm_mul]
    exact mul_le_mul (hx i) (hz i) (norm_nonneg _) (by norm_num)
  simpa using sum_le_sum (s:=univ) (fun i _ => h i)

theorem compare {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (h : ∀ᶠ n in atTop, f n ≤ g n)
    (hs : Summable g) : Summable f := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  rw [← summable_nat_add_iff m] at hs ⊢
  exact Summable.of_nonneg_of_le (fun n => hf (n+m))
    (fun n => hm (n+m) (by omega)) hs

/-- A sharp dividing exponent from a lower bound and any small loss upstairs. -/
theorem cutoff {P : ℕ → ℝ} {β : ℝ} (nonnegative : ∀ k, 0 ≤ P k)
    (lower : ∃ A : ℝ, ∀ᶠ k : ℕ in atTop, ((k:ℝ)^β)⁻¹ ≤ A * P k)
    (upper : ∀ s : ℝ, s < β → ∃ A : ℝ, ∀ᶠ k : ℕ in atTop, P k ≤ A * ((k:ℝ)^s)⁻¹) :
    Summable P ↔ 1 < β := by
  constructor
  · intro h
    obtain ⟨A,hA⟩ := lower
    exact Real.summable_nat_rpow_inv.mp (compare (fun n => by positivity) hA (h.mul_left A))
  · intro h
    obtain ⟨p,hp,hp'⟩ := exists_between h
    obtain ⟨A,hA⟩ := upper p hp'
    exact compare nonnegative hA ((Real.summable_nat_rpow_inv.mpr hp).mul_left A)

/-- The fixed energy floor forces an infinite total if the whole level is charged. -/
theorem floor {P : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ n in atTop, a ≤ P n) : ¬ Summable P := by
  intro hs
  have hx := hs.tendsto_atTop_zero.eventually (gt_mem_nhds ha)
  obtain ⟨n,hn,hn'⟩ := (h.and hx).exists
  exact (not_lt_of_ge hn) hn'

#print axioms centered
#print axioms dual
#print axioms tolerance
#print axioms chord
#print axioms local_bound
#print axioms letters
#print axioms compare
#print axioms cutoff
#print axioms floor
end GrandRH.MatchingBudget
