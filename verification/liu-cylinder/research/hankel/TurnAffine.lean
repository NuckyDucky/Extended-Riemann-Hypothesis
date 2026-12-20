import TurnCap

/-!
For any positive stretch ρ, keep the first ⌈ρT⌉ translated layers.
The cost of the remaining layers is bounded independently of T.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnLists

def AffineCap {τ : Type} (F : Kernel τ) (β A u : ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → Cap F β T (A + u*T)

theorem squared_geometric (n : ℕ) : (n:ℝ)^2*(3/4:ℝ)^n ≤ 64 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : n < 7
    · have h : (n:ℝ)+1 ≤ 8 := by exact_mod_cast Nat.succ_le_of_lt hn |>.trans (by decide : 7 ≤ 8)
      have hp : (3/4:ℝ)^(n+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [Nat.cast_succ]
      exact (mul_le_of_le_one_right (sq_nonneg _) hp).trans (by nlinarith)
    · have h : (7:ℝ) ≤ n := by exact_mod_cast le_of_not_gt hn
      have h' : ((n:ℝ)+1)^2*(3/4) ≤ (n:ℝ)^2 := by nlinarith
      rw [Nat.cast_succ,pow_succ' (3/4:ℝ) n,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h' (by positivity)).trans ih

theorem tail_uniform {β T A L ρ : ℝ} (hb : 0 < β) (ht : 1 ≤ T)
    (ha : 0 ≤ A) (hl : 0 ≤ L) (hr : 0 < ρ) (c : ℕ) :
    32*((c:ℝ)*(T/β+1)*A*(T+L))*(3/4)^⌈ρ*T⌉₊ ≤
      32*((c:ℝ)*(1/β+1)*A*(1+L))*(64/ρ^2) := by
  have ht0 : 0 < T := by linarith
  have hb' : T/β+1 ≤ (1/β+1)*T := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add_right ht _
  have hl' : T+L ≤ (1+L)*T := by nlinarith
  have hsq : T^2*(3/4:ℝ)^⌈ρ*T⌉₊ ≤ 64/ρ^2 := by
    have hx : (ρ*T)^2 ≤ (⌈ρ*T⌉₊:ℝ)^2 := by
      have h₁ := Nat.le_ceil (ρ*T)
      nlinarith [show 0 ≤ ρ*T by positivity]
    apply (le_div_iff₀ (by positivity : 0 < ρ^2)).2
    rw [mul_right_comm,mul_comm (T^2),← mul_pow]
    exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans (squared_geometric _)
  calc
    _ ≤ 32*((c:ℝ)*((1/β+1)*T)*A*((1+L)*T))*(3/4)^⌈ρ*T⌉₊ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine mul_le_mul ?_ hl' (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' (by positivity)) ha
    _ = 32*((c:ℝ)*(1/β+1)*A*(1+L))*(T^2*(3/4)^⌈ρ*T⌉₊) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

variable {τ : Type} [Fintype τ]

/-- A finite intercept suffices. No rate in the boundary limit is used. -/
theorem affine {F : Kernel τ} {β L q A u ρ : ℝ}
    (hb : 0 < β) (hl : 0 ≤ L) (hq : 0 < q) (hs : q ≤ 3/8)
    (sym : Symmetric F) (bd : Boundary F q L) (gap : Gap (filterPair F L q) β)
    (ha : 0 ≤ A) (hu : 0 ≤ u) (hr : 0 < ρ)
    (h : AffineCap (filterPair F L q) β A u) :
    AffineCap F β
      ((4/(1-q)^2)*(A+u*L) + 32*((Fintype.card τ:ℝ)*(1/β+1)*(A+u)*(1+L))*(64/ρ^2))
      ((4/(1-q)^2)*u*(1+ρ*L)) := by
  have lin : LinearCap (filterPair F L q) β (A+u) := by
    intro S hS
    exact (h _ hS).mono (by nlinarith)
  intro T ht
  have ht0 : 0 < T := by linarith
  have hρ : 0 < ρ*T := by positivity
  have hn : 0 < ⌈ρ*T⌉₊ := Nat.ceil_pos.mpr hρ
  have he : 1 ≤ T + (⌈ρ*T⌉₊:ℝ)*L := ht.trans (le_add_of_nonneg_right (by positivity))
  apply (transfer hb ht hl hq hs sym bd gap (by positivity) lin hn (by positivity) (h _ he)).mono
  have hT := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hρ.le).le hl
  have hd := mul_le_mul_of_nonneg_left hT (show 0 ≤ (4/(1-q)^2)*u by positivity)
  have htail := tail_uniform hb ht (add_nonneg ha hu) hl hr (Fintype.card τ)
  linarith only [hd,htail]

#print axioms squared_geometric
#print axioms tail_uniform
#print axioms affine
end FieldTarget.CylinderThesis.TurnLists
