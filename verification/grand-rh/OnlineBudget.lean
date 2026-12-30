import Mathlib

/-!
Allocate a pool of K extra positions to a stream of nonnegative readings.
The online rule never uses the size of the final sum or later observations.
The two price bounds apply to all finite inputs. No zero hypothesis is used.
-/
noncomputable section
namespace GrandRH.OnlineBudget
open Finset

def mass (c : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, c j
def curve (w x : ℝ) := x / (w+x)
def offer (K : ℕ) (w x y : ℝ) := (K+1)*(curve w (x+y) - curve w x)
def extra (K : ℕ) (w : ℝ) (c : ℕ → ℝ) (i : ℕ) : ℕ :=
  ⌊offer K w (mass c i) (c i)⌋₊

theorem step (K : ℕ) {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    offer K w x y = ((K+1)*w*y)/((w+x)*(w+x+y)) := by
  have hwx : 0 < w+x := by positivity
  have hwxy : 0 < w+x+y := by positivity
  unfold offer curve
  rw [← add_assoc w x y]
  field_simp
  ring

theorem mass_nn {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) (i : ℕ) : 0 ≤ mass c i :=
  sum_nonneg (fun j _ => hc j)

theorem before {c d : ℕ → ℝ} {i : ℕ} (K : ℕ) (w : ℝ) (h : ∀ j ≤ i, c j = d j) :
    extra K w c i = extra K w d i := by
  have he : mass c i = mass d i :=
    sum_congr rfl (fun j hj => h _ (mem_range.mp hj).le)
  unfold extra
  rw [he,h i le_rfl]

theorem within (K n : ℕ) {w : ℝ} {c : ℕ → ℝ} (hw : 0 < w) (hc : ∀ i, 0 ≤ c i) :
    ∑ i ∈ range n, extra K w c i ≤ K := by
  have h₁ : ((∑ i ∈ range n, extra K w c i : ℕ) : ℝ) ≤
      (K+1)*(curve w (mass c n) - curve w (mass c 0)) := by
    rw [Nat.cast_sum, ← sum_range_sub (fun i => curve w (mass c i)), Finset.mul_sum]
    apply sum_le_sum
    intro i _
    have h₂ : 0 ≤ offer K w (mass c i) (c i) := by
      rw [step K hw (mass_nn hc i) (hc i)]
      have := mass_nn hc i
      have := hc i
      positivity
    have hs : mass c (i+1) = mass c i + c i := sum_range_succ _ _
    rw [hs]
    exact Nat.floor_le h₂
  have h₃ : curve w (mass c n) < 1 :=
    (div_lt_one (by have := mass_nn hc n; positivity : 0 < w+mass c n)).mpr (by linarith)
  have h₀ : curve w (mass c 0) = 0 := by simp [curve,mass]
  rw [h₀, sub_zero] at h₁
  have h₄ := h₁.trans_lt (mul_lt_of_lt_one_right (by positivity : 0 < (K:ℝ)+1) h₃)
  have h₅ : (∑ i ∈ range n, extra K w c i) < K+1 := by exact_mod_cast h₄
  omega

theorem one_price (K : ℕ) {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3*(K+1)*w*(y^2 / ((⌊offer K w x y⌋₊ : ℝ) + 1)) + y^3 ≤
      (w+x+y)^3 - (w+x)^3 := by
  have hs := Nat.lt_floor_add_one (offer K w x y)
  nth_rw 1 [step K hw hx hy] at hs
  have hp : 0 < (w+x)*(w+x+y) := by positivity
  have hd : 0 < (⌊offer K w x y⌋₊ : ℝ)+1 := by positivity
  have h := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hp).mp hs).le hy
  rw [← le_sub_iff_add_le, ← mul_div_assoc,div_le_iff₀ hd]
  linear_combination 3 * h

theorem online (K n : ℕ) {w : ℝ} {c : ℕ → ℝ} (hw : 0 < w) (hc : ∀ i, 0 ≤ c i) :
    3*(K+1)*w*(∑ i ∈ range n, c i ^ 2 / ((extra K w c i : ℝ) + 1)) +
        (∑ i ∈ range n, c i ^ 3) ≤ (w+mass c n)^3 - w^3 := by
  have h := sum_range_sub (fun i => (w+mass c i)^3) n
  have z : mass c 0 = 0 := by simp [mass]
  rw [z,add_zero] at h
  rw [← h,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hs : mass c (j+1) = mass c j + c j := sum_range_succ _ _
  rw [hs,← add_assoc]
  exact one_price K hw (mass_nn hc j) (hc j)

/-- An offline oracle with every future reading available faces this same lower bound. -/
theorem lower {ι : Type*} {s t : Finset ι} (c : ι → ℝ) (v : ι → ℕ)
    (K : ℕ) (h : ∑ i ∈ s, v i ≤ K) (sub : t ⊆ s) :
    (∑ i ∈ t, c i)^2 ≤ ((K:ℝ)+t.card) * ∑ i ∈ s, c i^2 / ((v i:ℝ)+1) := by
  have hu : ∑ i ∈ t, ((v i : ℝ)+1) ≤ (K:ℝ)+t.card := by
    have ha := (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => Nat.zero_le (v i))).trans h
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    exact add_le_add_left (by exact_mod_cast ha) _
  have step₁ := sum_sq_le_sum_mul_sum_of_sq_le_mul t
    (f:=fun i => (v i:ℝ)+1) (g:=fun i => c i^2/((v i:ℝ)+1)) (r:=c)
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun i _ => by rw [mul_div_cancel₀ _ (by positivity : (v i:ℝ)+1 ≠ 0)])
  refine step₁.trans (mul_le_mul hu ?_ (sum_nonneg fun i _ => by positivity) (by positivity))
  exact sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)

/-- Exact cost of using a constant reserve per window. -/
theorem fixed {ι : Type*} (c : ι → ℝ) (s : Finset ι) (b : ℕ) :
    (∑ i ∈ s, c i^2 / ((b:ℝ)+1)) = (∑ i ∈ s, c i^2) / ((b:ℝ)+1) := by
  rw [sum_div]

#print axioms step
#print axioms mass_nn
#print axioms before
#print axioms within
#print axioms one_price
#print axioms online
#print axioms lower
#print axioms fixed
end GrandRH.OnlineBudget
