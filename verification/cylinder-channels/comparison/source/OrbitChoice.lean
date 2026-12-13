import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous readings of a product of finite choices

We evaluate the full product measure by finite distributivity. A single
minimum works for any number of tests. A test can set its own exponential
tilt, required reading and cost. Missing mass can be put at any one lift.
The lift interface is motivated by OpenAI math, Primes.Round.Choice.
-/

namespace FieldTarget.OrbitChoice
open Finset Real
variable {ι κ τ : Type*} [Fintype ι]

/-- The minimum of the total test cost is at most its factored average. -/
theorem product_test (T : Finset τ) {K : Finset κ} (hK : K.Nonempty)
    (p : ι → κ → ℝ) (z : ι → κ → τ → ℝ) (u : τ → ℝ)
    (hp : ∀ i, ∀ k ∈ K, 0 ≤ p i k) (hfull : ∀ i, ∑ k ∈ K, p i k = 1) :
    ∃ a : ι → κ, (∀ i, a i ∈ K) ∧
      ∑ t ∈ T, u t * ∏ i, z i (a i) t ≤
      ∑ t ∈ T, u t * ∏ i, ∑ k ∈ K, p i k * z i k t := by
  classical
  let A := Fintype.piFinset fun _ : ι => K
  let cost (a : ι → κ) := ∑ t ∈ T, u t * ∏ i, z i (a i) t
  let mass (a : ι → κ) := ∏ i, p i (a i)
  have hA : A.Nonempty := Fintype.piFinset_nonempty.mpr fun _ => hK
  obtain ⟨a,ha,hmin⟩ := A.exists_min_image cost hA
  have hm : ∑ b ∈ A, mass b = 1 := by
    unfold A mass
    rw [Finset.sum_prod_piFinset]
    simp [hfull]
  refine ⟨a,Fintype.mem_piFinset.mp ha,?_⟩
  calc
    _ = ∑ b ∈ A, mass b * cost a := by rw [← sum_mul,hm,one_mul]
    _ ≤ ∑ b ∈ A, mass b * cost b := by
      refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hmin b hb) ?_
      exact prod_nonneg fun i _ => hp i _ (Fintype.mem_piFinset.mp hb i)
    _ = _ := by
      simp only [cost, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [Finset.prod_univ_sum (fun _ : ι => K) (fun i k => p i k * z i k t), mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [prod_mul_distrib]
      exact mul_left_comm _ _ _

/-- A single product inequality certifies all required readings.
The right test threshold can depend on the test and the tilt is unrestricted above. -/
theorem partition (T : Finset τ) {K : Finset κ} (hK : K.Nonempty)
    (s : ι → κ → τ → ℝ) (p : ι → κ → ℝ) (θ target : τ → ℝ)
    (hp : ∀ i, ∀ k ∈ K, 0 ≤ p i k)
    (hsub : ∀ i, ∑ k ∈ K, p i k ≤ 1)
    (hs : ∀ i, ∀ k ∈ K, ∀ t ∈ T, 0 ≤ s i k t)
    (hθ : ∀ t ∈ T, 0 < θ t)
    (hcost : (∑ t ∈ T, exp (θ t * target t) *
      ∏ i, (1 + ∑ k ∈ K, p i k * (exp (-(θ t * s i k t)) - 1))) ≤ 1) :
    ∃ a : ι → κ, (∀ i, a i ∈ K) ∧ ∀ t ∈ T, target t ≤ ∑ i, s i (a i) t := by
  classical
  obtain ⟨j,hj⟩ := hK
  let pad (i : ι) := 1 - ∑ k ∈ K, p i k
  let q (i : ι) (k : κ) := p i k + if k = j then pad i else 0
  let z (i : ι) (k : κ) (t : τ) := exp (-(θ t * s i k t))
  have hr (i : ι) : 0 ≤ pad i := sub_nonneg.mpr (hsub i)
  have hq (i : ι) (k : κ) (hk : k ∈ K) : 0 ≤ q i k :=
    add_nonneg (hp i k hk) (by split <;> [exact hr i; exact le_rfl])
  have hfull (i : ι) : ∑ k ∈ K, q i k = 1 := by
    simp [q,sum_add_distrib,hj,pad]
  have hz (i : ι) (t : τ) (ht : t ∈ T) :
      ∑ k ∈ K, q i k * z i k t ≤ 1 + ∑ k ∈ K, p i k * (z i k t - 1) := by
    have hle : z i j t ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (hθ t ht).le (hs i j hj t ht)))
    have h := mul_le_of_le_one_right (hr i) hle
    simp only [q,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',ite_eq_left hj,
      mul_sub,mul_one,sum_sub_distrib]
    unfold pad at *
    linarith only [h]
  obtain ⟨a,ha,h⟩ := product_test T ⟨j,hj⟩ q z (fun t => exp (θ t * target t)) hq hfull
  have htot : ∑ t ∈ T, exp (θ t * target t) * ∏ i, z i (a i) t ≤ 1 := by
    refine h.trans (le_trans (sum_le_sum ?_) hcost)
    intro t ht
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ fun i _ => hz i t ht) (exp_pos _).le
    exact fun i _ => sum_nonneg fun k hk => mul_nonneg (hq i k hk) (exp_pos _).le
  refine ⟨a,ha,fun t ht => ?_⟩
  have hb : exp (θ t * target t) * (∏ i, z i (a i) t) ≤ 1 :=
    (single_le_sum (f := fun y => exp (θ y * target y) * ∏ i, z i (a i) y)
      (fun y _ => mul_nonneg (exp_pos _).le (prod_nonneg fun _ _ => (exp_pos _).le)) ht).trans htot
  unfold z at hb
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_one_iff, sum_neg_distrib, ← mul_sum] at hb
  exact le_of_mul_le_mul_left (by linarith only [hb]) (hθ t ht)

/-- The reciprocal of the quadratic lower Taylor polynomial majorises
the exponential at a negative argument. -/
theorem negative_exp {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) - 1 ≤ x^2 / 2 - x := by
  have h : 0 ≤ 1 + (x^2 / 2 - x) := by nlinarith [sq_nonneg (x-1)]
  have prod : 1 ≤ (1 + (x^2 / 2 - x)) * exp x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg hx) h)
    nlinarith [sq_nonneg (x^2)]
  rw [exp_neg, sub_le_iff_le_add, add_comm, inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact prod

/-- The budget counts the second moment against the original masses.
Neither a worst-case score nor a common tilt is required. -/
theorem moments (T : Finset τ) {K : Finset κ} (hK : K.Nonempty)
    (s : ι → κ → τ → ℝ) (p : ι → κ → ℝ) (θ ε : τ → ℝ)
    (hp : ∀ i, ∀ k ∈ K, 0 ≤ p i k)
    (hsub : ∀ i, ∑ k ∈ K, p i k ≤ 1)
    (hs : ∀ i, ∀ k ∈ K, ∀ t ∈ T, 0 ≤ s i k t)
    (hθ : ∀ t ∈ T, 0 < θ t)
    (hcost : (∑ t ∈ T, exp ((∑ i, ∑ k ∈ K, p i k * ((θ t * s i k t)^2 / 2))
      - θ t * ε t)) ≤ 1) :
    ∃ a : ι → κ, (∀ i, a i ∈ K) ∧ ∀ t ∈ T,
      ∑ i, ∑ k ∈ K, p i k * s i k t ≤ (∑ i, s i (a i) t) + ε t := by
  let base (i : ι) (t : τ) := ∑ k ∈ K, p i k * s i k t
  let cost (i : ι) (t : τ) := ∑ k ∈ K, p i k * ((θ t * s i k t)^2 / 2)
  let z (i : ι) (t : τ) := 1 + ∑ k ∈ K, p i k * (exp (-(θ t * s i k t)) - 1)
  have hz (i : ι) (t : τ) : 0 ≤ z i t := by
    have hx : 0 ≤ ∑ k ∈ K, p i k * exp (-(θ t * s i k t)) :=
      sum_nonneg fun k hk => mul_nonneg (hp i k hk) (exp_pos _).le
    simp only [z,mul_sub,mul_one,sum_sub_distrib]
    linarith only [hx,hsub i]
  have hle (i : ι) (t : τ) (ht : t ∈ T) :
      z i t ≤ exp (cost i t - θ t * base i t) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [add_comm _ (1 : ℝ)]
    refine add_le_add le_rfl ?_
    unfold cost base
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun k hk => ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (negative_exp (mul_nonneg (hθ t ht).le (hs i k hk t ht))) (hp i k hk)) ?_
    exact le_of_eq (by ring)
  let target (t : τ) := (∑ i, base i t) - ε t
  have h : (∑ t ∈ T, exp (θ t * target t) * ∏ i, z i t) ≤ 1 := by
    refine le_trans (sum_le_sum ?_) hcost
    intro t ht
    refine le_trans (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun i _ => hz i t) (fun i _ => hle i t ht)) (exp_pos _).le) ?_
    rw [← exp_sum, ← exp_add, sum_sub_distrib, ← mul_sum]
    unfold target cost
    apply le_of_eq
    congr 1
    ring
  obtain ⟨a,ha,hat⟩ := partition T hK s p θ target hp hsub hs hθ h
  exact ⟨a,ha,fun t ht => sub_le_iff_le_add.mp (hat t ht)⟩

/-- A uniform corollary for the cylinder. The quadratic cost is halved
and there is no smallness restriction on the product of tilt and score. -/
theorem select (T : Finset τ) {K : Finset κ} (hK : K.Nonempty)
    (s : ι → κ → τ → ℝ) (p : ι → κ → ℝ)
    (hp : ∀ i, ∀ k ∈ K, 0 ≤ p i k)
    (hsub : ∀ i, ∑ k ∈ K, p i k ≤ 1)
    {M θ ε : ℝ}
    (hs : ∀ i, ∀ k ∈ K, ∀ t ∈ T, s i k t ∈ Set.Icc 0 M)
    (hθ : 0 < θ)
    (hcost : T.card ≤ exp (θ * ε - Fintype.card ι * ((θ * M)^2 / 2))) :
    ∃ a : ι → κ, (∀ i, a i ∈ K) ∧ ∀ t ∈ T,
      ∑ i, ∑ k ∈ K, p i k * s i k t ≤ (∑ i, s i (a i) t) + ε := by
  refine moments T hK s p (fun _ => θ) (fun _ => ε) hp hsub
    (fun i k hk t ht => (hs i k hk t ht).1) (fun _ _ => hθ) ?_
  let V := (θ * M)^2 / 2
  have hV : 0 ≤ V := by unfold V; positivity
  have hm (i : ι) (t : τ) (ht : t ∈ T) :
      ∑ k ∈ K, p i k * ((θ * s i k t)^2 / 2) ≤ V := by
    calc
      _ ≤ ∑ k ∈ K, p i k * V := by
        refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hp i k hk)
        have ⟨h₀,h₁⟩ := hs i k hk t ht
        unfold V
        gcongr
      _ ≤ V := by rw [← sum_mul]; exact mul_le_of_le_one_left hV (hsub i)
  let c := θ * ε - Fintype.card ι * V
  calc
    _ ≤ ∑ _t ∈ T, exp (-c) := by
      refine sum_le_sum fun t ht => exp_le_exp.mpr ?_
      have h := sum_le_sum (s := univ) (fun i _ => hm i t ht)
      rw [sum_const,card_univ,nsmul_eq_mul] at h
      dsimp [c]
      linarith only [h]
    _ ≤ 1 := by
      rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
      exact hcost

end FieldTarget.OrbitChoice

#print axioms FieldTarget.OrbitChoice.product_test
#print axioms FieldTarget.OrbitChoice.partition
#print axioms FieldTarget.OrbitChoice.negative_exp
#print axioms FieldTarget.OrbitChoice.moments
#print axioms FieldTarget.OrbitChoice.select
