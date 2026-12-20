import TurnStack

/-!
Use a head of k turns and estimate the tail only from two-site
upper bounds. No estimate on the negative part of the edges is needed.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnStack
open Finset Filter Topology

def geom (r : ℝ) (n : ℕ) : ℝ := ∑ a ∈ range n, r^a

theorem geom_pos {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    0 < geom r n := by
  exact sum_pos (fun a _ => pow_pos hr a) (nonempty_range_iff.mpr hn.ne')

theorem geom_cost (r : ℝ) (n : ℕ) :
    (1-r)*geom r n = 1-r^n := by
  unfold geom
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ,mul_add,ih];ring

theorem geom_le {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    geom r n ≤ 1/(1-r) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-r),mul_comm,geom_cost]
  exact sub_le_self _ (by positivity)

private theorem grow (q : ℝ) (a : ℕ) (hq : 0 < q) (h : q ≤ 3/8) :
    q^a*(1+(a:ℝ)) ≤ (3/4:ℝ)^a := by
  calc
    q^a*(1+(a:ℝ)) ≤ q^a*2^a := by
      apply mul_le_mul_of_nonneg_left _ (pow_pos hq _).le
      have ht : 1+a ≤ 2^a := by
        induction a with
        | zero => decide
        | succ a ih => rw [pow_succ];omega
      exact_mod_cast ht
    _ = (q * 2)^a := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) a

theorem compare {q C : ℝ} {J : ℕ → ℕ → ℝ} (hq : 0 < q) (hr : q ≤ 3/8)
    (hc : 0 ≤ C) (h : ∀ a b : ℕ, J a b ≤ C*(1+a+b))
    (a b : ℕ) :
    q^a*q^b*J a b ≤ C*(3/4)^a*(3/4)^b := by
  calc
    _ ≤ q^a*q^b*(C*((1+(a:ℝ))*(1+(b:ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (h a b).trans (mul_le_mul_of_nonneg_left ?_ hc)
      nlinarith [show 0 ≤ (a:ℝ)*b by positivity]
    _ = C*(q^a*(1+(a:ℝ)))*(q^b*(1+(b:ℝ))) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (grow q a hq hr) hc)
        (grow q b hq hr) (by positivity) (by positivity)

theorem tail {q C : ℝ} {J : ℕ → ℕ → ℝ} (hq : 0 < q) (hr : q ≤ 3/8)
    (hc : 0 ≤ C) (h : ∀ a b : ℕ, J a b ≤ C*(1+a+b))
    {k n : ℕ} (hk : k ≤ n) :
    stack q J n ≤ stack q J k + 32*C*(3/4)^k := by
  let R (a b : ℕ) := C*(3/4)^a*(3/4)^b - q^a*q^b*J a b
  have hR (a b : ℕ) : 0 ≤ R a b := sub_nonneg.mpr (compare hq hr hc h a b)
  have hu : (∑ a ∈ range k, ∑ b ∈ range k, R a b) ≤
      ∑ a ∈ range n, ∑ b ∈ range n, R a b := by
    refine le_trans (b := ∑ a ∈ range k, ∑ b ∈ range n, R a b) ?_ ?_
    · exact sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg
        (range_mono hk) fun b _ _ => hR a b
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hk)
        fun a _ _ => sum_nonneg (fun b _ => hR a b)
  have he (m : ℕ) : (∑ a ∈ range m, ∑ b ∈ range m, R a b) =
      C*(geom (3/4) m)^2 - stack q J m := by
    simp only [R,sum_sub_distrib,stack,geom,pow_two,← mul_sum,← sum_mul]
    ring
  rw [he,he] at hu
  have hu' (m : ℕ) : geom (3/4) m = 4*(1-(3/4)^m) := by
    linarith [geom_cost (3/4) m]
  have hx : C*(geom (3/4) n)^2 ≤ C*16 := by
    apply mul_le_mul_of_nonneg_left _ hc
    have h1 : geom (3/4) n ≤ 4 := by linarith [hu' n,show (0:ℝ) ≤ (3/4)^n by positivity]
    have h2 : 0 ≤ geom (3/4) n := sum_nonneg fun _ _ => by positivity
    nlinarith
  rw [hu' k] at hu
  linarith [show 0 ≤ C*((3/4:ℝ)^k)^2 by positivity]

/-- A finite bound at k turns plus a linear upper bound on each layer
pair suffices. The convergence assumption concerns one fixed list. -/
theorem transfer {q C : ℝ} (K : ℕ → ℕ → ℝ) (hq : 0 < q) (hr : q ≤ 3/8)
    (hd : ∀ n, K n n = K 0 0)
    (hfar : Tendsto (fun n => q^n*(K n 0 + K 0 n)) atTop (𝓝 0))
    (hc : 0 ≤ C) (h : ∀ a b : ℕ, mixed q K a b ≤ C*(1+a+b))
    {k : ℕ} {M : ℝ} (head : stack q (mixed q K) k ≤ M) :
    K 0 0 ≤ M + 32*C*(3/4)^k := by
  apply le_of_tendsto (recover q K hq (by linarith) hd hfar)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (tail hq hr hc h hn).trans (add_le_add_left head _)

#print axioms compare
#print axioms tail
#print axioms transfer

end FieldTarget.CylinderThesis.TurnStack
