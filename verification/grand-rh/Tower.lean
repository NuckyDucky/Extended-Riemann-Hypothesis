import Mathlib

/- The characters have g(t,0)=0 and g(t,j+1)=chi_j. This is the
   closed positive-degree kernel, including the endpoints t,u=±2. -/
noncomputable section
open Finset Filter Topology
namespace DeltaTower

def g (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => t*g t (n+1)-g t n

def D (t u : ℝ) := 9-10*t*u+4*(t^2+u^2)
def K (t u : ℝ) := 12 / D t u - 1

theorem positive {t u : ℝ} (ht : |t| ≤ 2) (hu : |u| ≤ 2) :
    1 ≤ D t u := by
  have a := pow_le_pow_left₀ (abs_nonneg _) ht 2
  have b := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at a b
  unfold D
  nlinarith [sq_nonneg (t-u)]

theorem unit (t : ℝ) (n : ℕ) :
    g t (n+1)^2 - t*g t (n+1)*g t n + g t n^2 = 1 := by
  induction n with
  | zero => simp [g]
  | succ n ih =>
    rw [show n.succ+1=n+2 by omega,g]
    linear_combination ih

theorem bound {t : ℝ} (ht : |t| ≤ 2) (n : ℕ) : |g t n| ≤ (n:ℝ) := by
  induction n with
  | zero => simp [g]
  | succ n ih =>
    have b := le_abs_self (t*g t (n+1)*g t n)
    rw [abs_mul,abs_mul] at b
    have a := (b.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht (abs_nonneg _)) (abs_nonneg _)))
    have h : (|g t (n+1)| - |g t n|)^2 ≤ 1 := by
      nlinarith only [unit t n,a,sq_abs (g t n),sq_abs (g t (n+1))]
    rw [Nat.cast_succ]
    change |g t (n+1)| ≤ _
    nlinarith only [h, ih, sq_nonneg (|g t (n+1)| - |g t n| - 1)]

def F (t u a b c d : ℝ) :=
  12*a*c + (4*u-8*t)*a*d + (4*t-8*u)*b*c + 6*b*d

theorem step (t u a b c d : ℝ) :
    F t u a b c d = D t u*a*c + (1/2)*F t u (t*a-b) a (u*c-d) c := by
  unfold F D
  ring

def term (t u : ℝ) (n : ℕ) := (1/2:ℝ)^(n+1)*g t (n+2)*g u (n+2)
def tail (t u : ℝ) (n : ℕ) :=
  (1/2:ℝ)^(n+1)*F t u (g t (n+2)) (g t (n+1)) (g u (n+2)) (g u (n+1))

theorem finite (t u : ℝ) (n : ℕ) :
    D t u * (∑ j ∈ range n, term t u j) + tail t u n = 12 - D t u := by
  induction n with
  | zero => norm_num [tail,F,D,g]; ring
  | succ n ih =>
    rw [sum_range_succ]
    have h : tail t u n = D t u * term t u n + tail t u (n+1) := by
      unfold tail term
      have shift (x : ℝ) : g x (n+3) = x*g x (n+2)-g x (n+1) := by
        exact g.eq_3 x (n+1)
      rw [step t u (g t (n+2)) (g t (n+1)) (g u (n+2)) (g u (n+1)),
          show n+1+2=n+3 by omega, shift t, shift u, pow_succ _ (n+1)]
      ring
    rw [h] at ih
    linear_combination ih

lemma major : Summable (fun n : ℕ => ((n:ℝ)+2)^2*(1/2:ℝ)^(n+1)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 2 (r:=(1/2:ℝ)) (by norm_num)
  have s := ((summable_nat_add_iff 2).mpr h).mul_left (2:ℝ)
  refine s.congr fun n => ?_
  simp only [Nat.cast_add,Nat.cast_ofNat,pow_succ]
  ring

lemma cross {t u : ℝ} (ht : |t| ≤ 2) (hu : |u| ≤ 2)
    (i k : ℕ) (hi : i ≤ 2) (hk : k ≤ 2) :
    Summable (fun n : ℕ => (1/2:ℝ)^(n+1)*g t (n+i)*g u (n+k)) := by
  apply major.of_norm_bounded
  intro n
  have a : |g t (n+i)| ≤ (n:ℝ)+2 := (bound ht _).trans (by exact_mod_cast Nat.add_le_add_left hi n)
  have b : |g u (n+k)| ≤ (n:ℝ)+2 := (bound hu _).trans (by exact_mod_cast Nat.add_le_add_left hk n)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (1/2:ℝ)^(n+1) by positivity)]
  calc
    _ ≤ (1/2:ℝ)^(n+1)*((n:ℝ)+2)*((n:ℝ)+2) := by gcongr
    _ = _ := by ring

lemma tail_zero {t u : ℝ} (ht : |t| ≤ 2) (hu : |u| ≤ 2) :
    Tendsto (tail t u) atTop (𝓝 0) := by
  have a := (cross ht hu 2 2 le_rfl le_rfl).mul_left 12
  have b := (cross ht hu 2 1 le_rfl (by decide)).mul_left (4*u-8*t)
  have c := (cross ht hu 1 2 (by decide) le_rfl).mul_left (4*t-8*u)
  have d := (cross ht hu 1 1 (by decide) (by decide)).mul_left 6
  have s : Summable (tail t u) := by
    refine (((a.add b).add c).add d).congr fun n => ?_
    simp only [tail,F]
    ring
  exact s.tendsto_atTop_zero

theorem kernel {t u : ℝ} (ht : |t| ≤ 2) (hu : |u| ≤ 2) :
    HasSum (term t u) (K t u) := by
  have den : D t u ≠ 0 := by linarith [positive ht hu]
  have h : Summable (term t u) := cross ht hu 2 2 le_rfl le_rfl
  refine (hasSum_iff_tendsto_nat_of_summable_norm h.norm).mpr ?_
  have l := ((tendsto_const_nhds (x:=12-D t u)).sub (tail_zero ht hu)).div_const (D t u)
  rw [sub_zero,sub_div,div_self den] at l
  refine l.congr' (Eventually.of_forall fun n => ?_)
  apply (div_eq_iff den).mpr
  linarith [finite t u n]

variable {ι : Type*} (S : Finset ι) (W : ι → ι → ℝ) (b t : ι → ℝ)
def form (v : ι → ℝ) := ∑ p ∈ S, ∑ q ∈ S, W p q * v p * v q
def score := ∑ p ∈ S, ∑ q ∈ S, (W p q * b p * b q) * K (t p) (t q)

theorem allDegrees (ht : ∀ p ∈ S, |t p| ≤ 2) :
    HasSum (fun n : ℕ => (1/2:ℝ)^(n+1) *
      form S W (fun p => b p*g (t p) (n+2))) (score S W b t) := by
  have h : HasSum (fun n : ℕ => ∑ p ∈ S, ∑ q ∈ S,
      (W p q * b p * b q) * term (t p) (t q) n) (score S W b t) :=
    hasSum_sum fun p hp => hasSum_sum fun q hq =>
      (kernel (ht p hp) (ht q hq)).mul_left _
  refine h.congr_fun fun n => ?_
  simp only [form, mul_sum, term]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

theorem nonnegative (ht : ∀ p ∈ S, |t p| ≤ 2)
    (hw : ∀ v, 0 ≤ form S W v) : 0 ≤ score S W b t :=
  (allDegrees S W b t ht).nonneg (fun _ => mul_nonneg (by positivity) (hw _))

#print axioms positive
#print axioms unit
#print axioms bound
#print axioms step
#print axioms finite
#print axioms tail_zero
#print axioms kernel
#print axioms allDegrees
#print axioms nonnegative
end DeltaTower
