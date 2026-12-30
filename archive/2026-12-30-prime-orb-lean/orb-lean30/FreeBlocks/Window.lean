import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-! Finite forms of the two-price estimates. Complex observation, real
amplitudes, arbitrary strictly ordered log sites. Independent of any
asymptotic assertion about primes or zeros. -/
noncomputable section
namespace GrandRH.JointPrice
open Finset Filter Topology

def kernel (s x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  x i * x j * Real.exp (-|s i - s j|)

def energy (s x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, kernel s x i j

/-- Prefix just before the next site, with an anchor at its log address. -/
def past (s x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, x i * Real.exp (s i - s n)

def gap (s : ℕ → ℝ) (n : ℕ) : ℝ := Real.exp (s n - s (n+1))

theorem step (s x : ℕ → ℝ) (n : ℕ) :
    past s x (n+1) = gap s n * (past s x n + x n) := by
  unfold past gap
  rw [sum_range_succ, mul_add, Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [mul_left_comm, ← Real.exp_add, show s n - s (n+1) + (s i - s n) =
      s i - s (n+1) by ring]
  · ring

theorem symmetry (s x : ℕ → ℝ) (i j : ℕ) : kernel s x i j = kernel s x j i := by
  unfold kernel
  rw [abs_sub_comm, mul_comm (x i)]

theorem grow {s : ℕ → ℝ} (hs : StrictMono s) (x : ℕ → ℝ) (n : ℕ) :
    energy s x (n+1) = energy s x n + (past s x n + x n)^2 - (past s x n)^2 := by
  have h : (∑ i ∈ range n, kernel s x i n) = past s x n * x n := by
    unfold past
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    unfold kernel
    rw [abs_of_neg (sub_neg.mpr (hs (mem_range.mp hi))), neg_neg]
    ring
  have h' : (∑ i ∈ range n, kernel s x n i) = past s x n * x n :=
    (sum_congr rfl fun i _ => symmetry s x n i).trans h
  have d : kernel s x n n = x n ^ 2 := by simp [kernel, sq]
  unfold energy
  rw [sum_range_succ]
  simp only [sum_range_succ, sum_add_distrib, h, h', d]
  ring

/-- Include the exact terminal tail even when the integer sign sum is zero. -/
theorem diag {s : ℕ → ℝ} (hs : StrictMono s) (x : ℕ → ℝ) (n : ℕ) :
    energy s x n =
      (∑ i ∈ range n, (1-(gap s i)^2)*(past s x i+x i)^2) + (past s x n)^2 := by
  induction n with
  | zero => simp [energy, past]
  | succ n ih =>
    rw [grow hs, ih, sum_range_succ, step]
    ring

theorem expandRead (s x : ℕ → ℝ) (v : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range n, v i * (x i : ℂ)) =
      (∑ i ∈ range n, (v i - gap s i * v (i+1)) * ((past s x i : ℂ) + x i)) +
        v n * (past s x n : ℂ) := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, step]
    push_cast
    ring

theorem gap_pos {s : ℕ → ℝ} (hs : StrictMono s) (i : ℕ) :
    0 < 1 - (gap s i)^2 := by
  have p : 0 < gap s i := Real.exp_pos _
  have h : gap s i < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr (hs (Nat.lt_succ_self i)))
  nlinarith

def dual (s : ℕ → ℝ) (v : ℕ → ℂ) (n : ℕ) : ℝ :=
  (∑ i ∈ range n, ‖v i - gap s i * v (i+1)‖^2 / (1-(gap s i)^2)) + ‖v n‖^2

theorem pair_bound {a b c d x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : x^2 ≤ a*b) (hy : y^2 ≤ c*d) :
    (x+y)^2 ≤ (a+c)*(b+d) := by
  have h : (2*x*y)^2 ≤ (a*d+b*c)^2 := by
    have h₁ := mul_le_mul hx hy (sq_nonneg y) (mul_nonneg ha hb)
    nlinarith [sq_nonneg (a*d-b*c)]
  have h₂ : 2*x*y ≤ a*d+b*c := by
    have h₃ : 0 ≤ a*d+b*c := by positivity
    by_contra! h₄
    nlinarith
  nlinarith

/-- No spacing estimates or unproved positivity hypotheses are needed. -/
theorem finite_dual {s : ℕ → ℝ} (hs : StrictMono s)
    (x : ℕ → ℝ) (v : ℕ → ℂ) (n : ℕ) :
    ‖∑ i ∈ range n, v i * (x i : ℂ)‖^2 ≤ energy s x n * dual s v n := by
  rw [expandRead, diag hs, dual]
  let a := fun i => (1-(gap s i)^2)*(past s x i + x i)^2
  let b := fun i => ‖v i - gap s i * v (i+1)‖^2 / (1-(gap s i)^2)
  let u := fun i => (v i - gap s i * v (i+1)) * ((past s x i : ℂ) + x i)
  have ha (i : ℕ) : 0 ≤ a i := mul_nonneg (gap_pos hs i).le (sq_nonneg _)
  have hb (i : ℕ) : 0 ≤ b i := div_nonneg (sq_nonneg _) (gap_pos hs i).le
  have hu (i : ℕ) : ‖u i‖^2 ≤ a i * b i := by
    have hi := gap_pos hs i
    unfold u a b
    rw [norm_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    apply le_of_eq
    field_simp
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (range n)
    (f:=a) (g:=b) (r:=fun i => ‖u i‖) (fun i _ => ha i) (fun i _ => hb i) (fun i _ => hu i)
  have ht : ‖v n * (past s x n : ℂ)‖^2 ≤ (past s x n)^2 * ‖v n‖^2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  have h₁ := norm_add_le (∑ i ∈ range n, u i) (v n * (past s x n : ℂ))
  have h₂ := norm_sum_le (range n) u
  exact (pow_le_pow_left₀ (norm_nonneg _) (h₁.trans (add_le_add_left h₂ _)) 2).trans
    (pair_bound (sum_nonneg fun i _ => ha i) (sum_nonneg fun i _ => hb i)
      (sq_nonneg _) (sq_nonneg _) h ht)

theorem cutoff {d full inside : ℂ} {c W L e E A : ℝ}
    (hc : c ≤ ‖d‖) (h₀ : 0 ≤ c) (herr : ‖d-full‖ ≤ e)
    (htail : ‖full-inside‖ ≤ W*L) (hpaid : e+W*L ≤ 3*c/4)
    (hdual : ‖inside‖^2 ≤ E*A) : c^2 ≤ 16*E*A := by
  have hb := norm_sub_norm_le d full
  have hi := norm_sub_norm_le full inside
  have h : c/4 ≤ ‖inside‖ := by linarith
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ c/4) h 2]

/-- At least half the central hits have small individual bill. -/
theorem half {ι : Type*} (s : Finset ι) (w : ι → ℝ) (B : ℝ) (hp : 0 < B)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i ∈ s, w i ≤ B) :
    s.card ≤ 2 * (s.filter fun i => (s.card : ℝ) * w i ≤ 2*B).card := by
  let t := s.filter fun i => ¬ (s.card : ℝ) * w i ≤ 2*B
  have h₁ : (t.card:ℝ) * (2*B) ≤ (s.card:ℝ) * B := by
    calc
      _ = ∑ _i ∈ t, 2*B := by simp
      _ ≤ ∑ i ∈ t, (s.card:ℝ)*w i :=
        sum_le_sum fun i hi => (not_le.mp (mem_filter.mp hi).2).le
      _ ≤ ∑ i ∈ s, (s.card:ℝ)*w i := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun i _ _ => mul_nonneg (by positivity) (hw i))
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hs (by positivity)
  have h₂ : 2*t.card ≤ s.card := by
    have h₃ : ((2:ℝ) * t.card) * B ≤ s.card * B := by linarith
    exact_mod_cast (le_of_mul_le_mul_right h₃ hp)
  have h₄ := card_filter_add_card_filter_not (s:=s) (fun i => (s.card:ℝ) * w i ≤ 2*B)
  unfold t at h₂
  omega

#print axioms step
#print axioms symmetry
#print axioms grow
#print axioms diag
#print axioms expandRead
#print axioms gap_pos
#print axioms pair_bound
#print axioms finite_dual
#print axioms cutoff
#print axioms half
end GrandRH.JointPrice
end

noncomputable section
namespace OrbFree
open GrandRH.JointPrice Finset
set_option maxHeartbeats 900000

def tone (t y : ℝ) := Complex.exp (Complex.I * ((-t*y : ℝ) : ℂ))

@[simp] theorem unit (t y : ℝ) : ‖tone t y‖ = 1 := by
  simp [tone,Complex.norm_exp]

theorem chord (t x y : ℝ) (h : x ≤ y) :
    ‖tone t x - tone t y‖ ≤ |t| * (y-x) := by
  have e : tone t x - tone t y =
      (Complex.exp (Complex.I * ((t*(y-x) : ℝ) : ℂ)) - 1) * tone t y := by
    unfold tone
    rw [sub_mul,one_mul,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e,norm_mul,unit,mul_one]
  simpa [Real.norm_eq_abs, abs_mul,abs_of_nonneg (sub_nonneg.mpr h)] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x:=t*(y-x))

theorem decay {h : ℝ} (hh : 0 < h) :
    min 1 h / 2 ≤ 1 - Real.exp (-h) ∧ 1 - Real.exp (-h) ≤ min 1 h := by
  constructor
  · have h1 : Real.exp (-h) ≤ 1/(h+1) := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)
    have h2 : 1/(h+1) ≤ 1 - min 1 h / 2 := by
      rw [div_le_iff₀ (by positivity : 0 < h+1)]
      rcases le_total 1 h with a|a
      · rw [min_eq_left a]; linarith
      · rw [min_eq_right a]; nlinarith
    linarith
  · exact le_min (by linarith [Real.exp_pos (-h)]) (by linarith [Real.add_one_le_exp (-h)])

def charge (T : ℝ) := 2*(3+T)^2

theorem term {t T x y : ℝ} (ht : |t| ≤ T) (h : x < y) :
    ‖tone t x - (Real.exp (x-y) : ℂ) * tone t y‖^2 / (1 - Real.exp (x-y)^2) ≤
      charge T * min 1 (y-x) := by
  let r := Real.exp (x-y)
  let a := min 1 (y-x)
  have ap : 0 < a := lt_min one_pos (sub_pos.mpr h)
  have rp : 0 < r := Real.exp_pos _
  have dec : a/2 ≤ 1-r ∧ 1-r ≤ a := by
    simpa [a,r,neg_sub] using decay (sub_pos.mpr h)
  have lo : a/2 ≤ 1-r^2 := by nlinarith [dec.1]
  have tp : 0 ≤ T := (abs_nonneg _).trans ht
  have dist : ‖tone t x - tone t y‖ ≤ (2+T)*a := by
    unfold a
    rcases le_total 1 (y-x) with e|e
    · rw [min_eq_left e]
      have H := norm_sub_le (tone t x) (tone t y)
      rw [unit,unit] at H
      linarith
    · rw [min_eq_right e]
      exact (chord t x y h.le).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have bound : ‖tone t x - (r:ℂ) * tone t y‖ ≤ (3+T)*a := by
    have eq : tone t y - (r:ℂ)*tone t y = ((1-r:ℝ):ℂ)*tone t y := by push_cast; ring
    have G := norm_sub_le_norm_sub_add_norm_sub (tone t x) (tone t y) ((r:ℂ)*tone t y)
    rw [eq,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith [dec.1] : 0 ≤ 1-r)] at G
    linarith [dec.2]
  apply (div_le_iff₀ (by change 0 < 1-r^2; linarith)).mpr
  exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans
    (le_trans (by unfold charge; ring_nf; exact le_rfl :
        ((3+T)*a)^2 ≤ charge T * a * (a/2))
      (mul_le_mul_of_nonneg_left lo (by unfold charge; positivity)))

def probe (t : ℝ) (s : ℕ → ℝ) (n : ℕ) (i : ℕ) :=
  if i ≤ n then tone t (s i) else (gap s n : ℂ) * tone t (s n)

theorem probe_cost {s : ℕ → ℝ} (hs : StrictMono s) {t T : ℝ} (ht : |t| ≤ T) (n : ℕ) :
    dual s (probe t s n) (n+1) ≤ 1 + charge T * min (n:ℝ) (s n - s 0) := by
  let f (i : ℕ) := min (1:ℝ) (s (i+1)-s i)
  have expense : ∑ i ∈ range n, f i ≤ min (n:ℝ) (s n - s 0) := by
    apply le_min
    · simpa using sum_le_sum (s:=range n) (fun i _ => min_le_left (1:ℝ) (s (i+1)-s i))
    · exact (sum_le_sum fun i _ => min_le_right _ _).trans_eq (sum_range_sub s n)
  let v := probe t s n
  let e (i : ℕ) := ‖v i - (gap s i:ℂ) * v (i+1)‖^2 / (1-(gap s i)^2)
  have hcost : ∑ i ∈ range n, e i ≤ charge T * min (n:ℝ) (s n - s 0) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left expense (by unfold charge; positivity))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    simp only [e,v,probe,ite_eq_left (by omega : i ≤ n),ite_eq_left (by omega : i+1 ≤ n)]
    exact term ht (hs (Nat.lt_succ_self i))
  have endcost : e n + ‖v (n+1)‖^2 = 1 := by
    have hp := gap_pos hs n
    have H : 0 < gap s n := Real.exp_pos _
    have eq : v n - (gap s n:ℂ) * v (n+1) =
        ((1-(gap s n)^2:ℝ):ℂ)*tone t (s n) := by
      simp [v,probe]; ring
    unfold e
    rw [eq,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    rw [show v (n+1) = (gap s n:ℂ)*tone t (s n) by simp [v,probe],norm_mul,unit,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos H]
    field_simp
    ring
  change (∑ i ∈ range (n+1),e i) + ‖v (n+1)‖^2 ≤ _
  rw [sum_range_succ,add_assoc,endcost,add_comm]
  exact add_le_add_right hcost 1

#print axioms probe_cost
end OrbFree
end
