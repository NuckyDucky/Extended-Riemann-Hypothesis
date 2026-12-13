import OrbitOneGrid

/-!
# One finite mixture works at every shift

Each component is a genuine regular one-interval band at physical
mass equal to the base. The lower bound holds for their weighted
average. The coefficients and bands are independent of the shift.
-/
namespace FieldTarget.OrbitOneMix
open Real Finset
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

theorem transfer {q : ℕ} {v R X δ : ℝ}
    (J : Finset ℤ) (a : ℤ → ℝ) (C : ℤ → Band) (ha : ∀ i ∈ J, 0 ≤ a i)
    (hδ : 0 < δ) (hX : 0 < X)
    (grid : ∀ z : ℝ, 0 < z → |log z| ≤ R →
      weight (log q) v (log z) ≤ (∑ i ∈ J, if z ∈ (C i).carrier then a i else 0) + 4*δ)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p)
    (s : ℝ) (hs : 0 < s) (P : Finset Nat.Primes)
    (hP : ∀ p : Nat.Primes, |log p.val - log X + log s| ≤ R → p ∈ P) :
    (∑' p : Nat.Primes, w p * (if |log p.val - log X + log s| ≤ R then
      weight (log q) v (log p.val - log X + log s) else 0)) ≤
      (∑ i ∈ J, a i * (C i).weight (s/X) w) + (∑ p ∈ P, w p)*(4*δ) := by
  rw [tsum_eq_sum (s := P)]
  · let f (p : Nat.Primes) (i : ℤ) := a i * (if p ∈ (C i).primes (s/X) then w p else 0)
    calc
      _ ≤ ∑ p ∈ P, ((∑ i ∈ J, f p i) + w p*(4*δ)) := by
        refine sum_le_sum fun p _ => ?_
        split
        · next h =>
            have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
            have eq : log (s/X * p.val) = log p.val - log X + log s := by
              rw [log_mul (by positivity) hp.ne', log_div hs.ne' hX.ne']
              ring
            have hh := grid (s/X*p.val) (by positivity) (by rwa [eq])
            rw [eq] at hh
            refine (mul_le_mul_of_nonneg_left hh (hw p)).trans_eq ?_
            rw [mul_add,mul_sum]
            refine congrArg (· + w p * (4*δ)) (sum_congr rfl fun i _ => ?_)
            unfold f
            simp only [Band.mem_primes]
            split <;> ring
        · rw [mul_zero]
          refine add_nonneg (sum_nonneg fun i hi => ?_) (mul_nonneg (hw _) (by positivity))
          exact mul_nonneg (ha i hi) (by split <;> [exact hw _; exact le_rfl])
      _ ≤ _ := by
        rw [sum_add_distrib,sum_comm,← sum_mul]
        refine add_le_add (sum_le_sum fun i hi => ?_) le_rfl
        unfold f
        rw [← mul_sum,← sum_filter,Band.weight]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
          (fun _ hp => (mem_filter.mp hp).2) (fun p _ _ => hw p)) (ha i hi)
  · intro p hp
    rw [ite_eq_right (fun h => hp (hP p h)),mul_zero]

theorem physical {b q : ℕ} {v R : ℝ}
    (hq : 1 < (q:ℝ)) (hb : 1 < (b:ℝ)) (hv : 1 ≤ v)
    (hlog : 10 ≤ log b) (hlarge : 104 * log b ≤ b)
    (hR : 0 ≤ R) (hsmall : R ≤ log b/2) (hq' : 3*log q ≤ log b) :
    ∃ (J : Finset ℤ) (a : ℤ → ℝ) (L C : ℤ → Band), (∑ i ∈ J, a i) = 1 ∧
      (∀ i ∈ J, 0 ≤ a i ∧ RegularL b b q (L i) (C i) ∧ (L i).card = 1 ∧ (C i).card = 1) ∧
      ∀ (w : Nat.Primes → ℝ), (∀ p, 0 ≤ w p) → (∀ p, w p ≤ log p.val / p.val) →
        ∀ s : ℝ, 0 < s → |log s| + R ≤ 2 * log b →
          (∑' p : Nat.Primes, w p * (if |log p.val - log (Xval b b) + log s| ≤ R then
            weight (log q) v (log p.val - log (Xval b b) + log s) else 0)) <
          (∑ i ∈ J, a i * (C i).weight (s/Xval b b) w) + 1/(b:ℝ)^51 := by
  let X := Xval b b
  let L := X/(b:ℝ)^2
  let U := X*(b:ℝ)^2
  have b0 := zero_lt_one.trans hb
  have X0 : 0 < X := by unfold X Xval; positivity
  have L0 : 0 < L := by unfold L; positivity
  have U0 : 0 < U := by unfold U; positivity
  have hu : log U ≤ b := by
    unfold U X Xval
    simp (disch := positivity) only [log_mul,log_pow]
    push_cast
    linarith only [hlarge]
  obtain ⟨P,pc,_,mem⟩ := OrbitWindow.interval L0 U0
  have q2 : 2 ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by exact_mod_cast hq)
  have B : 1/2 ≤ log q := by
    have hx := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hx
    exact le_trans (by linarith : (1:ℝ)/2 ≤ log 2) (log_le_log (by norm_num) q2)
  have h2 := log_le_self (by norm_num : (0:ℝ) ≤ 2)
  have h4 := log_le_self (by norm_num : (0:ℝ) ≤ 4)
  have step : 4*(1/(b:ℝ)^98) ≤ log q := by
    apply le_trans _ B
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    push_cast
    linarith
  have buffer : 1/(b:ℝ)^100 < (1/(b:ℝ)^98)*(1/(b:ℝ)) := by
    rw [← log_lt_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    push_cast
    linarith
  have loss : 2*(1/(b:ℝ)^98) ≤ 1/(b:ℝ)^3 := by
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    push_cast
    linarith
  obtain ⟨J,a,F,C,one,reg,grid⟩ := OrbitOneGrid.family (δ := 1/(b:ℝ)^98) hq hb hv hR
    (by linarith only [hq',step,hsmall,hlog]) (by positivity) step buffer loss
  refine ⟨J,a,F,C,one,reg,?_⟩
  intro w hw hw' s hs h₁
  have supp (p : Nat.Primes)
      (hp : |log p.val - log X + log s| ≤ R) : p ∈ P := by
    have p0 : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
    have h₂ := le_abs_self (log s)
    have h₃ := neg_le_abs (log s)
    rw [abs_le] at hp
    rw [mem,← log_le_log_iff L0 p0,← log_le_log_iff p0 U0]
    unfold L U
    rw [log_div X0.ne' (by positivity),log_mul X0.ne' (by positivity),log_pow]
    push_cast
    constructor <;> linarith only [h₁,h₂,h₃,hp]
  have mass : ∑ p ∈ P, w p ≤ U*(b/L) := by
    have h := sum_le_card_nsmul P w ((b:ℝ)/L) fun p hp =>
      (hw' p).trans (OrbitWeights.point L0 hu b0 ((mem p).mp hp))
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right pc (by positivity))
  have est := transfer (δ := 1/(b:ℝ)^98) J a C (fun i h => (reg i h).1) (by positivity) X0 grid w hw s hs P supp
  refine est.trans_lt (add_lt_add_right ?_ _)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right mass (by positivity)) ?_
  unfold U L
  rw [← log_lt_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
  push_cast
  linarith

end FieldTarget.OrbitOneMix

#print axioms FieldTarget.OrbitOneMix.transfer
#print axioms FieldTarget.OrbitOneMix.physical

