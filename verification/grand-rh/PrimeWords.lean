import Mathlib

/-!
Finite part of the prime word test. Each split prime supplies two slots.
Boundary slots may occur repeatedly at either endpoint. No zero estimate is assumed.
-/
noncomputable section
namespace GrandRH.PrimeWords
open Finset

def mark (p t : ℝ) : ℝ := if p ≤ t then 1 else 0

variable {ι : Type*} [Fintype ι]

def net (x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i, (mark (x i) t - mark (y i) t)
def load (x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i, |mark (x i) t - mark (y i) t|

theorem unavoidable (x y : ι → ℝ) (t : ℝ) : |net x y t| ≤ load x y t :=
  Finset.abs_sum_le_sum_abs _ _

/-- Two increasing lists realize the lower bound at every cut simultaneously. -/
theorem sorted [LinearOrder ι] (x y : ι → ℝ) (hx : Monotone x) (hy : Monotone y)
    (t : ℝ) : load x y t = |net x y t| := by
  by_cases h : ∀ i, mark (x i) t ≤ mark (y i) t
  · have hh : ∀ i, mark (x i) t - mark (y i) t ≤ 0 := fun i => sub_nonpos.mpr (h i)
    rw [net, abs_of_nonpos (sum_nonpos (fun i _ => hh i)), ← sum_neg_distrib, load]
    exact sum_congr rfl fun i _ => abs_of_nonpos (hh i)
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hit : x i ≤ t ∧ t < y i := by
      unfold mark at hi
      split_ifs at hi <;> grind
    have hh (j : ι) : 0 ≤ mark (x j) t - mark (y j) t := by
      rcases le_total j i with e | e
      · simp only [mark, ite_eq_left ((hx e).trans hit.1)]
        split <;> norm_num
      · simp only [mark, ite_eq_right (not_le.mpr (hit.2.trans_le (hy e)))]
        split <;> norm_num
    rw [net, abs_of_nonneg (sum_nonneg (fun j _ => hh j)), load]
    exact sum_congr rfl fun j _ => abs_of_nonneg (hh j)

/-- Relabeling partners can never lower the sorted cost. -/
theorem cheapest [LinearOrder ι] (x y : ι → ℝ) (hx : Monotone x) (hy : Monotone y)
    (σ : Equiv.Perm ι) (t : ℝ) : load x y t ≤ load x (y ∘ σ) t := by
  have e : net x (y ∘ σ) t = net x y t := by
    simp only [net, sum_sub_distrib, Function.comp_apply]
    rw [Equiv.sum_comp σ (fun j => mark (y j) t)]
  rw [sorted x y hx hy t, ← e]
  exact unavoidable _ _ _

/-- Aggregate over any finite nonnegative schedule of cuts. -/
theorem schedule [LinearOrder ι] (x y : ι → ℝ) (hx : Monotone x) (hy : Monotone y)
    (σ : Equiv.Perm ι) (S : Finset ℝ) (w : ℝ → ℝ) (hw : ∀ t ∈ S, 0 ≤ w t) :
    ∑ t ∈ S, w t * load x y t ≤ ∑ t ∈ S, w t * load x (y ∘ σ) t :=
  sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (cheapest x y hx hy σ t) (hw t ht)

def cost (w d : ι → ℝ) (c : ℝ) := ∑ i, w i * |d i - c|

/-- A probe of total weight zero ignores any incoming offset. -/
theorem probe (w d a : ι → ℝ) (ha : ∑ i, a i = 0)
    {B : ℝ} (hB : ∀ i, |a i| ≤ B * w i) (c : ℝ) :
    |∑ i, a i * d i| ≤ B * cost w d c := by
  have h : ∑ i, a i * (d i - c) = ∑ i, a i * d i := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ha, zero_mul, sub_zero]
  rw [← h, cost, mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hB i) (abs_nonneg _)

/-- A median is certified by signed cut weights. At ties the weight may split. -/
theorem certified_minimum (w d a : ι → ℝ) (ha : ∑ i, a i = 0)
    (hw : ∀ i, |a i| ≤ w i) (m : ℝ)
    (hit : ∀ i, a i * (d i - m) = w i * |d i - m|) (c : ℝ) :
    cost w d m ≤ cost w d c := by
  have h : cost w d m = ∑ i, a i * d i := by
    simp only [cost, ← hit, mul_sub, sum_sub_distrib, ← sum_mul, ha, zero_mul, sub_zero]
  rw [h]
  have v := probe w d a ha (B := 1) (by simpa using hw) c
  rw [one_mul] at v
  exact (le_abs_self _).trans v

/-- Removing a constant from just one whole window is free for zero-total tests. -/
theorem shift (w d : ι → ℝ) (b c : ℝ) :
    cost w (fun i => d i + b) (c + b) = cost w d c := by
  simp [cost]


/-- The two half-mass conditions on the median suffice, even at tied values. -/
theorem median (w d : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (m : ℝ)
    (lo : 2 * ∑ i, (if d i < m then w i else 0) ≤ ∑ i, w i)
    (hi : 2 * ∑ i, (if m < d i then w i else 0) ≤ ∑ i, w i)
    (c : ℝ) : cost w d m ≤ cost w d c := by
  have mono (u v : ι → ℝ) (h : ∀ i, u i ≤ v i) :
      ∑ i, w i * u i ≤ ∑ i, w i * v i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
  have up (k : ι → Prop) [DecidablePred k] (x : ℝ) (hx : 0 ≤ x)
      (hk : 2 * ∑ i, (if k i then w i else 0) ≤ ∑ i, w i)
      (step : ∀ i, |d i - m| ≤ |d i - c| - x + (if k i then 2*x else 0)) :
      cost w d m ≤ cost w d c := by
    have z := mono _ _ step
    have aux (i : ι) : w i * (if k i then 2*x else 0) =
        2*(if k i then w i else 0)*x := by
      split <;> ring
    simp only [mul_add, mul_sub, aux, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      ← mul_sum] at z
    unfold cost
    linarith [mul_le_mul_of_nonneg_right hk hx]
  rcases le_total m c with h | h
  · refine up (fun i => m < d i) (c-m) (sub_nonneg.mpr h) hi ?_
    intro i
    split <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (d i-c), neg_le_abs (d i-c)]
  · refine up (fun i => d i < m) (m-c) (sub_nonneg.mpr h) lo ?_
    intro i
    split <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (d i-c), neg_le_abs (d i-c)]

/-- Four sites in increasing order. The two matches have identical total
length in this coordinate. Nesting adds a nonnegative amount to the squares. -/
theorem exchange (u v w z : ℝ) :
    (w-u)+(z-v) = (w-v)+(z-u) ∧
    (w-v)^2+(z-u)^2 = (w-u)^2+(z-v)^2+2*(v-u)*(z-w) ∧
    ∀ b : ℝ, (w-u+b)*(z-v+b) = (w-v+b)*(z-u+b)+(v-u)*(z-w) := by
  refine ⟨by ring, by ring, fun b => ?_⟩
  ring

theorem exchange_log {u v w z b : ℝ} (h₁ : u ≤ v) (h₂ : v < w)
    (h₃ : w ≤ z) (hb : 0 ≤ b) :
    Real.log (w-v+b) + Real.log (z-u+b) ≤ Real.log (w-u+b) + Real.log (z-v+b) := by
  have a : 0 < w-v+b := by linarith
  have c : 0 < z-u+b := by linarith
  have d : 0 < w-u+b := by linarith
  have e : 0 < z-v+b := by linarith
  rw [← Real.log_mul a.ne' c.ne', ← Real.log_mul d.ne' e.ne']
  apply Real.log_le_log (mul_pos a c)
  rw [(exchange u v w z).2.2 b]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₃))

/-- Ideal length in nats for the probability 1/(d(d+1)) on positive jumps. -/
def jump (d : ℝ) : ℝ := Real.log d + Real.log (d+1)

theorem exchange_cost {u v w z : ℝ} (h₁ : u ≤ v) (h₂ : v < w) (h₃ : w ≤ z) :
    jump (w-v) + jump (z-u) ≤ jump (w-u) + jump (z-v) ∧
    (w-u)^2+(z-v)^2 ≤ (w-v)^2+(z-u)^2 ∧ max (w-u) (z-v) ≤ z-u := by
  refine ⟨?_, ?_, max_le (by linarith) (by linarith)⟩
  · have a := exchange_log h₁ h₂ h₃ (le_refl 0)
    simp only [add_zero] at a
    unfold jump
    linarith [exchange_log h₁ h₂ h₃ (show (0 : ℝ) ≤ 1 by norm_num)]
  · rw [(exchange u v w z).2.1]
    exact le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h₁)) (sub_nonneg.mpr h₃))

#print axioms exchange
#print axioms exchange_log
#print axioms exchange_cost
#print axioms median
#print axioms unavoidable
#print axioms sorted
#print axioms cheapest
#print axioms schedule
#print axioms probe
#print axioms certified_minimum
#print axioms shift
end GrandRH.PrimeWords
