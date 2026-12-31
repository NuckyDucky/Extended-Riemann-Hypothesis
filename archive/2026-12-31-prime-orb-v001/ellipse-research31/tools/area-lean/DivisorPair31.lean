import PairedArea31

noncomputable section
namespace E31.PairedArea
open Finset

theorem split_triangle (s : Finset ℕ) (F : ℕ → ℕ → ℝ) (hz : ∀ i, F i i = 0) :
    (∑ i ∈ s, ∑ j ∈ s, F i j) =
      ∑ i ∈ s, ∑ j ∈ s with i < j, (F i j + F j i) := by
  have he (i j : ℕ) : F i j =
      (if i < j then F i j else 0) + (if j < i then F i j else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,not_lt_of_ge h.le]
    · subst j; simp [hz]
    · simp [h,not_lt_of_ge h.le]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ((if i < j then F i j else 0) +
        (if j < i then F i j else 0)) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
    _ = _ := by
      simp only [sum_add_distrib, sum_filter]
      congr 1
      rw [sum_comm]

theorem finite_area (s : Finset ℕ) (w x : ℕ → ℝ) :
    (∑ i ∈ s, w i) * (∑ i ∈ s, w i * x i ^ 2) - (∑ i ∈ s, w i * x i)^2 =
      ∑ i ∈ s, ∑ j ∈ s with i < j, w i * w j * (x j - x i)^2 := by
  let F (i j : ℕ) := w i * (w j * x j ^ 2) - (w i * x i) * (w j * x j)
  have hz (i : ℕ) : F i i = 0 := by unfold F; ring
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, F i j := by
      unfold F
      rw [sq (∑ i ∈ s, w i * x i)]
      simp only [sum_sub_distrib, ← mul_sum, ← sum_mul]
    _ = _ := by
      rw [split_triangle s F hz]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold F; ring

theorem by_divisors (θ : ℝ) (n k : ℕ) :
    M θ n k = ∑ d ∈ n.divisors, c θ d (n/d) * (Real.log (n/d : ℕ))^k := by
  exact Nat.sum_divisorsAntidiagonal (fun d r => c θ d r * (Real.log r)^k)

theorem pair_formula (θ : ℝ) (n : ℕ) :
    det θ n =
      ∑ d ∈ n.divisors, ∑ e ∈ n.divisors with d < e,
        c θ d (n/d) * c θ e (n/e) * (Real.log ((d : ℝ)/e))^2 := by
  let w (d : ℕ) := c θ d (n/d)
  let x (d : ℕ) := Real.log (n/d : ℕ)
  have hx (d : ℕ) (hd : d ∈ n.divisors) : x d = Real.log n - Real.log d := by
    obtain ⟨hdv,hn⟩ := Nat.mem_divisors.mp hd
    have hdp := Nat.pos_of_mem_divisors hd
    unfold x
    rw [Nat.cast_div hdv (by positivity : (d:ℝ) ≠ 0), Real.log_div (by positivity) (by positivity)]
  unfold det
  rw [by_divisors,by_divisors,by_divisors]
  simp only [pow_zero,mul_one,pow_one]
  refine (finite_area n.divisors w x).trans ?_
  refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
  have he' := (mem_filter.mp he).1
  have hd' := Nat.pos_of_mem_divisors hd
  have he'' := Nat.pos_of_mem_divisors he'
  rw [hx d hd,hx e he', Real.log_div (by positivity) (by positivity)]
  unfold w
  ring

#print axioms split_triangle
#print axioms finite_area
#print axioms by_divisors
#print axioms pair_formula

open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product
open S3Windows

theorem tilt_scalar (θ m a : ℝ)
    (h : (m=2 ∧ a=2) ∨ (m=0 ∧ a=0) ∨ (m=2 ∧ a= -1)) :
    (m-θ*a)^2 = (2+θ^2)*m + (θ^2-4*θ)*a := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring

theorem tilt_regular (θ : ℝ) {p : ℕ} (hp : p.Prime) (h : p ≠ 23) (k : ℕ) :
    (delta θ (p^(k+1)))^2 =
    ((2+θ^2)*Λ false (p^(k+1)) + (θ^2-4*θ)*Λ true (p^(k+1))) * Real.log p := by
  obtain ⟨g,hg⟩ := regular hp h
  unfold delta Λ
  rw [EllipseInverse30.mass_log hp hg,EllipseInverse30.regular_log hp hg]
  rcases joint_values (baseAt g (k+1)) with ⟨ha,hm⟩|⟨ha,hm⟩|⟨ha,hm⟩ <;>
    rw [ha,hm] <;> push_cast <;> ring

theorem tilt_det (θ : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    det θ (p^(k+1)) =
    -((2+θ^2)*Λ false (p^(k+1)) + (θ^2-4*θ)*Λ true (p^(k+1))) * Real.log p +
    (if p=23 then (1-θ)^2*(Real.log p)^2 else 0) := by
  rw [det_away θ (ne_of_gt (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)))]
  by_cases h : p = 23
  · subst p
    rw [ite_eq_left (rfl : (23:ℕ)=23),at_23]
    unfold Λ
    rw [EllipseInverse30.at_23,EllipseInverse30.at_23]
    ring
  rw [ite_eq_right h,tilt_regular θ hp h]
  ring

theorem det_pairs (n : ℕ) :
    (∑ d ∈ n.divisors, ∑ e ∈ n.divisors with d < e,
        c 1 d (n/d) * c 1 e (n/e) * (Real.log ((d : ℝ)/e))^2) =
      -(Λ false n - Λ true n)^2 := by
  rw [← pair_formula,paired]

#print axioms tilt_scalar
#print axioms tilt_regular
#print axioms tilt_det
#print axioms det_pairs
theorem tilt_interpolation (θ : ℝ) (n : ℕ) :
    det θ n = ((1-θ)^2/9)*det 4 n + ((4*θ-θ^2)/3)*det 1 n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [det,M]
  | one => simp [det,M]
  | prime_pow p j hp hj =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [tilt_det θ hp k,tilt_det 4 hp k,tilt_det 1 hp k]
    split <;> ring
  | coprime a b ha hb hc _ _ =>
    have h : a*b ≠ 1 := ne_of_gt (lt_of_lt_of_le ha (Nat.le_mul_of_pos_right _ (by omega)))
    simp [det_away _ h,coprime_zero _ ha hb hc]

theorem complementary (n : ℕ) : det (-2) n + 4 * det 1 n = det 4 n := by
  rw [tilt_interpolation (-2)]
  ring

theorem recover_rows {p : ℕ} (hp : p.Prime) (k : ℕ) :
    let R := if p=23 then 9*(Real.log p)^2 else 0
    18 * Λ false (p^(k+1)) * Real.log p = -det 4 (p^(k+1)) + R ∧
    18 * Λ true (p^(k+1)) * Real.log p = -det 4 (p^(k+1)) + 6 * det 1 (p^(k+1)) + R := by
  dsimp only
  rw [tilt_det 4 hp k, tilt_det 1 hp k]
  split <;> constructor <;> ring

#print axioms tilt_interpolation
#print axioms complementary
#print axioms recover_rows
theorem tilt_basis (θ : ℝ) (n : ℕ) :
    det θ n = ((1-θ)^2/9)*det (-2) n + ((2+θ)^2/9)*det 1 n := by
  rw [tilt_interpolation θ, ← complementary n]
  ring

theorem disjoint_area (n : ℕ) : det (-2) n * det 1 n = 0 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [det,M]
  | one => simp [det,M]
  | prime_pow p j hp hj =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [power_det hp k]
    split
    · rename_i h
      have h23 : p ≠ 23 := by
        intro he
        subst p
        have hr : coeff true 23 = 1 := by simpa using at_ramified true 1
        linarith [h.1]
      obtain ⟨g,hg⟩ := regular hp h23
      have ht := h.1
      rw [(first_regular hp hg).2] at ht
      have he : paint g = 1 := by exact_mod_cast (show (paint g:ℝ) = 1 by linarith)
      rw [det_away _ (ne_of_gt (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)))]
      unfold delta Λ
      rw [EllipseInverse30.mass_log hp hg,EllipseInverse30.regular_log hp hg]
      simp only [baseAt,he]
      norm_num [turnAt,h.2,paint,parity]
      <;> ring
    · exact mul_zero _
  | coprime a b ha hb hc _ _ =>
    have h : a*b ≠ 1 := ne_of_gt (lt_of_lt_of_le ha (Nat.le_mul_of_pos_right _ (by omega)))
    simp [det_away _ h,coprime_zero _ ha hb hc]

#print axioms tilt_basis
#print axioms disjoint_area
end E31.PairedArea



