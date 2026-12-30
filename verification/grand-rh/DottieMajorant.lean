import Mathlib

/- Symmetric character bounds from the balanced residues of shifted Super Zeta.
   Here M is the truncation length and k the fixed shift (4 in the application). -/
noncomputable section
open Finset
namespace DeltaDottie

def B (j : ℕ) : ℝ := (Nat.centralBinom j : ℝ) / 4^j
def R (M : ℕ) (x : ℝ) := ∑ j ∈ range M, B j * x^j
def V (M : ℕ) (x : ℝ) := (3/2:ℝ) * R M x

@[simp] lemma start : B 0 = 1 := by simp [B]
lemma pos (j : ℕ) : 0 < B j := by
  have := Nat.centralBinom_pos j
  unfold B
  positivity

theorem next (j : ℕ) :
    2*((j:ℝ)+1)*B (j+1) = (2*j+1)*B j := by
  have h : ((j:ℝ)+1)*↑(Nat.centralBinom (j+1)) =
      2*(2*j+1)*↑(Nat.centralBinom j) := by exact_mod_cast Nat.succ_mul_centralBinom_succ j
  unfold B
  rw [pow_succ]
  field_simp
  linear_combination 2*h

theorem decrease (j : ℕ) : B (j+1) ≤ B j := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*((j:ℝ)+1) by positivity)
  rw [next]
  linarith [pos j]

theorem upper (j : ℕ) : (3*(j:ℝ)+1)*(B j)^2 ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (show 0 < (2*((j:ℝ)+1))^2 by positivity)
    calc
      _ = (3*((j:ℝ)+1)+1)*((2*j+1)*B j)^2 := by rw [← next]; ring
      _ ≤ (2*((j:ℝ)+1))^2*((3*j+1)*B j^2) := by
        nlinarith only [show 0 ≤ (j:ℝ)*B j^2 by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sq_nonneg _)

theorem convolution (n : ℕ) :
    ∑ p ∈ antidiagonal n, B p.1 * B p.2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
    rw [mul_one, mul_sum]
    calc
      _ = (∑ p ∈ antidiagonal (n+1), (p.1:ℝ)*B p.1 * B p.2) +
          (∑ p ∈ antidiagonal (n+1), B p.1 * ((p.2:ℝ)*B p.2)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun p hp => ?_
        have e : (p.1:ℝ)+p.2 = (n:ℝ)+1 := by exact_mod_cast mem_antidiagonal.mp hp
        rw [← e]; ring
      _ = ((n:ℝ)+1) * (∑ p ∈ antidiagonal n, B p.1 * B p.2) := by
        rw [Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_add, Nat.cast_one]
        rw [← sum_add_distrib,mul_sum]
        refine sum_congr rfl fun p hp => ?_
        have e : (p.1:ℝ)+p.2 = n := by exact_mod_cast mem_antidiagonal.mp hp
        rw [← e]
        linear_combination B p.2 / 2 * next p.1 + B p.1 / 2 * next p.2
      _ = _ := by rw [ih,mul_one]

theorem geometric (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ range M, x^j ≤ R M x ^ 2 := by
  let f (p : ℕ × ℕ) := B p.1 * x^p.1 * (B p.2 * x^p.2)
  have h (j : ℕ) : x^j = ∑ p ∈ antidiagonal j, f p := by
    calc
      _ = x^j * (∑ p ∈ antidiagonal j, B p.1 * B p.2) := by rw [convolution,mul_one]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun p hp => ?_
        unfold f
        rw [← mem_antidiagonal.mp hp,pow_add]
        ring
  calc
    _ = ∑ p ∈ (range M).biUnion antidiagonal, f p := by
      rw [sum_biUnion]
      · exact sum_congr rfl fun j _ => h j
      · intro i _ j _ hij
        exact disjoint_left.mpr fun p hi hj => hij ((mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj))
    _ ≤ ∑ p ∈ (range M) ×ˢ (range M), f p := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
        have e := mem_antidiagonal.mp hp
        simp only [mem_range] at hj
        simp only [mem_product, mem_range]
        omega
      · intro p _ _
        have := pos p.1
        have := pos p.2
        unfold f
        positivity
    _ = _ := by
      simp only [R,sq,sum_product,sum_mul,mul_sum,f]
      exact sum_comm

theorem cover (M : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1)
    (hM : y^2 ≤ M) (hy : (1-x)*y^2 ≤ 1) :
    |y| ≤ V M x := by
  let G := ∑ j ∈ range M, x^j
  have hg : 0 ≤ G := sum_nonneg fun _ _ => by positivity
  have h : (M:ℝ)*x^M ≤ G := by
    calc
      _ = ∑ _ ∈ range M, x^M := by simp
      _ ≤ _ := sum_le_sum fun j hj => pow_le_pow_of_le_one hx hu (mem_range.mp hj).le
  have e : G*(x-1) = x^M-1 := geom_sum_mul x M
  have small : y^2 ≤ 2*G := by
    nlinarith only [mul_le_mul_of_nonneg_right hM (show 0 ≤ x^M by positivity),
      mul_le_mul_of_nonneg_left hy hg, congrArg (fun a : ℝ => a*y^2) e,h]
  have hr : 0 ≤ R M x := sum_nonneg fun j _ => mul_nonneg (pos j).le (by positivity)
  have g : G ≤ R M x ^ 2 := geometric M hx
  unfold V
  nlinarith only [sq_abs y, small,g,hr,abs_nonneg y,sq_nonneg (|y| - 3/2*R M x)]

theorem total (M : ℕ) : R M 1 = 2*M*B M := by
  induction M with
  | zero => simp [R]
  | succ m ih =>
    unfold R at *
    rw [sum_range_succ,ih,one_pow,Nat.cast_succ,next]
    ring

theorem dimension (n : ℕ) : V (n^2) 1 ≤ 2*n := by
  rw [V,total,Nat.cast_pow]
  have h := upper (n^2)
  rw [Nat.cast_pow] at h
  have b : (n:ℝ)*B (n^2) ≤ 2/3 := by
    nlinarith [sq_nonneg (B (n^2)),sq_nonneg ((n:ℝ)*B (n^2)-2/3)]
  nlinarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

def pole (M k : ℕ) :=
  ∑ j ∈ range M, B j * B (j+k) / ((j:ℝ)+k+1)

theorem telescope (M k : ℕ) :
    (2*(k:ℝ)+1)*pole M k = 4*M*B M*B (M+k) := by
  induction M with
  | zero => simp [pole]
  | succ m ih =>
    unfold pole at *
    rw [sum_range_succ, mul_add,ih,Nat.cast_succ,show m+1+k=m+k+1 by omega]
    have h := next (m+k)
    rw [Nat.cast_add] at h
    field_simp
    linear_combination -2 * ((m:ℝ)+k+1) * B (m+k+1) * next m -
      (2*(m:ℝ)+1)*B m * h

lemma four : B 4 = 35/128 := by
  have : Nat.centralBinom 4 = 70 := by decide
  norm_num [B,this]

theorem pole_gap (M : ℕ) : 3/2 * pole M 4 / B 4 ≤ 5/6 := by
  have h := telescope M 4
  norm_num at h
  have a : B (M+4) ≤ B M := (antitone_nat_of_succ_le decrease) (Nat.le_add_right M 4)
  have b : 4*(M:ℝ)*B M*B (M+4) ≤ 4*M*B M*B M :=
    mul_le_mul_of_nonneg_left a (by have := pos M; positivity)
  rw [four]
  nlinarith [upper M,sq_nonneg (B M)]

theorem edge (X r a : ℝ) (hX : 1 ≤ X) (hr : 0 ≤ r)
    (h : 1/(a+r) ≤ (5/6)/a+X) (ha : a=1/(12*X)) :
    1/(144*X) ≤ r := by
  have hx : 0 < X := by linarith
  have ha' : 0 < a := by rw [ha]; positivity
  have he : (5/6)/a+X = 11*X := by rw [ha]; field_simp; ring
  rw [he,div_le_iff₀ (by positivity)] at h
  rw [div_le_iff₀ (by positivity)]
  have ht : 12*X*a = 1 := by rw [ha]; field_simp
  nlinarith

#print axioms next
#print axioms upper
#print axioms convolution
#print axioms geometric
#print axioms cover
#print axioms total
#print axioms dimension
#print axioms telescope
#print axioms pole_gap
#print axioms edge
end DeltaDottie
