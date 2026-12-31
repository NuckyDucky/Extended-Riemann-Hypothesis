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

noncomputable section
namespace OrbFree
open GrandRH.JointPrice Finset
set_option maxHeartbeats 1100000

theorem energy_pos {s : ℕ → ℝ} (hs : StrictMono s) (x : ℕ → ℝ) (n : ℕ) :
    0 ≤ energy s x n := by
  rw [diag hs]
  exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (gap_pos hs i).le (sq_nonneg _)) (sq_nonneg _)

/-- n is the number of extra sites. Only indices 0 through n are charged. -/
structure Window where
  n : ℕ
  s : ℕ → ℝ
  strict : StrictMono s
  x : ℕ → ℂ

namespace Window
def bill (p : Window) :=
  energy p.s (fun i => (p.x i).re) (p.n+1) + energy p.s (fun i => (p.x i).im) (p.n+1)
def observation (p : Window) (t : ℝ) :=
  ∑ i ∈ range (p.n+1), tone t (p.s i) * p.x i
def inInterval (p : Window) (N : ℝ) := N/2 ≤ p.s 0 ∧ p.s p.n ≤ 3*N/2

theorem nonneg (p : Window) : 0 ≤ p.bill :=
  add_nonneg (energy_pos p.strict _ _) (energy_pos p.strict _ _)

theorem lower (p : Window) {t T : ℝ} (ht : |t| ≤ T) :
    ‖p.observation t‖^2 ≤ p.bill * (2*(1 + charge T * min (p.n:ℝ) (p.s p.n - p.s 0))) := by
  let v := probe t p.s p.n
  let f (a : ℕ → ℝ) := ∑ i ∈ range (p.n+1), v i * (a i : ℂ)
  let a := fun i => (p.x i).re
  let b := fun i => (p.x i).im
  have eq : p.observation t = f a + f b * Complex.I := by
    unfold observation f
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e : v i = tone t (p.s i) := if_pos (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [e,mul_assoc,← mul_add]
    exact congrArg _ (Complex.re_add_im (p.x i)).symm
  have H : ‖p.observation t‖ ≤ ‖f a‖ + ‖f b‖ := by
    rw [eq]
    simpa [norm_mul] using norm_add_le (f a) (f b * Complex.I)
  have L : ‖f a‖^2 + ‖f b‖^2 ≤ p.bill * dual p.s v (p.n+1) := by
    rw [bill,add_mul]
    exact add_le_add (finite_dual p.strict a v _) (finite_dual p.strict b v _)
  have J := mul_le_mul_of_nonneg_left (probe_cost p.strict ht p.n) p.nonneg
  have G := L.trans J
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) H 2,sq_nonneg (‖f a‖-‖f b‖)]

end Window

def sites (N : ℝ) (i : ℕ) := N/2 + i

theorem increasing (N : ℝ) : StrictMono (sites N) := by
  intro i j hij; unfold sites; gcongr

theorem spaced (N : ℝ) (x : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hx : ∀ i, |x i| ≤ a) (n : ℕ) : energy (sites N) x n ≤ 3*n*a^2 := by
  have pastbound (m : ℕ) : |past (sites N) x m| ≤ a := by
    induction m with
    | zero => simpa [past] using ha
    | succ m ih =>
      rw [step,abs_mul,abs_of_pos (show 0 < gap (sites N) m from Real.exp_pos _)]
      have e : gap (sites N) m ≤ 1/2 := by
        rw [gap,show sites N m - sites N (m+1) = -1 by unfold sites; push_cast; ring]
        have H := (decay (by norm_num : (0:ℝ)<1)).1
        rw [min_self] at H
        linarith
      exact (mul_le_mul e ((abs_add_le _ _).trans (add_le_add ih (hx m)))
        (abs_nonneg _) (by norm_num)).trans (by linarith)
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    rw [grow (increasing N)]
    push_cast
    have m := (abs_le.mp (pastbound n))
    have h := abs_le.mp (hx n)
    have p : past (sites N) x n * x n ≤ a*a := by
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (pastbound n) (hx n) (abs_nonneg _) ha)
    nlinarith [sq_abs (x n),pow_le_pow_left₀ (abs_nonneg _) (hx n) 2]

def flat (N t : ℝ) (d : ℂ) (n : ℕ) : Window :=
  ⟨n,sites N,increasing N,fun i => d / (n+1:ℂ) / tone t (sites N i)⟩

theorem flat_ok (N t : ℝ) (d : ℂ) (n : ℕ) (hn : (n:ℝ) ≤ N) :
    (flat N t d n).inInterval N ∧ (flat N t d n).observation t = d ∧
      (flat N t d n).bill ≤ 6*‖d‖^2/(n+1:ℝ) := by
  have u (i : ℕ) : tone t (sites N i) ≠ 0 := Complex.exp_ne_zero _
  have b (i : ℕ) : ‖(flat N t d n).x i‖ = ‖d‖/(n+1:ℝ) := by
    simp only [flat,norm_div,unit,div_one]
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ) < n+1)]
  refine ⟨?_,?_,?_⟩
  · simp only [Window.inInterval,flat,sites,Nat.cast_zero]; constructor <;> linarith
  · simp only [Window.observation,flat,mul_div_cancel₀ _ (u _)]
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_div_cancel₀]
    exact_mod_cast (Nat.succ_ne_zero n)
  · have X := spaced N (fun i => ((flat N t d n).x i).re) (‖d‖/(n+1)) (by positivity)
      (fun i => (Complex.abs_re_le_norm _).trans_eq (b i)) (n+1)
    have Y := spaced N (fun i => ((flat N t d n).x i).im) (‖d‖/(n+1)) (by positivity)
      (fun i => (Complex.abs_im_le_norm _).trans_eq (b i)) (n+1)
    refine (add_le_add X Y).trans_eq ?_
    push_cast
    field_simp
    ring

#print axioms Window.lower
#print axioms flat_ok
end OrbFree
end
noncomputable section
namespace OrbFree
open Finset
set_option maxHeartbeats 1300000
variable {M : ℕ}
def width (i : Fin M) := (M:ℝ)+i.val
def Costs (t : Fin M → ℝ) (d : Fin M → ℂ) (K : ℕ) : Set ℝ :=
  {e | ∃ p : Fin M → Window, (∀ i, (p i).inInterval (width i)) ∧
    (∀ i, (p i).observation (t i) = d i) ∧ ∑ i, (p i).n ≤ K ∧ e = ∑ i, (p i).bill}
def Q (t : Fin M → ℝ) (d : Fin M → ℂ) (K : ℕ) := sInf (Costs t d K)
def rate (M K : ℕ) := (M:ℝ)/(K+Real.sqrt M) + 1/Real.sqrt M

/-- The two analytic moments are the only data used for the construction. -/
theorem upper {t : Fin M → ℝ} {d : Fin M → ℂ} {C : ℝ} (hM : 0 < M)
    (hc : 1 ≤ C) (h1 : ∑ i, ‖d i‖ ≤ C*Real.sqrt M)
    (h2 : ∑ i, ‖d i‖^2 ≤ C*Real.sqrt M) (K : ℕ) :
    ∃ E ∈ Costs t d K, E ≤ 6*(C^2+C)*rate M K := by
  let u := Real.sqrt (M:ℝ)
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hu : 0 < u := Real.sqrt_pos.2 hm
  have huu : u^2 = M := Real.sq_sqrt hm.le
  have cp : 0 < C := by linarith
  let S := C*u
  have sp : 0 < S := by unfold S; positivity
  let l (i : Fin M) := ⌊(K:ℝ)*‖d i‖/S⌋₊
  let n (i : Fin M) := min (l i) M
  let p (i : Fin M) := flat (width i) (t i) (d i) (n i)
  have legal (i : Fin M) := flat_ok (width i) (t i) (d i) (n i)
    ((Nat.cast_le.mpr (min_le_right _ _)).trans (le_add_of_nonneg_right (by positivity)))
  have budget : ∑ i, n i ≤ K := by
    have H : ∑ i, (n i:ℝ) ≤ K := by
      calc
        _ ≤ ∑ i, (K:ℝ)*‖d i‖/S := sum_le_sum fun i _ =>
          (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
        _ ≤ K := by
          rw [← sum_div,← mul_sum,div_le_iff₀ sp]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
    exact_mod_cast H
  refine ⟨∑ i, (p i).bill,⟨p,fun i => (legal i).1,fun i => (legal i).2.1,budget,rfl⟩,?_⟩
  let a (i : Fin M) := ‖d i‖^2/((l i:ℝ)+1)
  have cap (i : Fin M) : (p i).bill ≤ 6*a i + 6*‖d i‖^2/M := by
    refine (legal i).2.2.trans ?_
    unfold n a
    rcases le_total (l i) M with h|h
    · rw [min_eq_left h,mul_div_assoc]; exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h]
      exact (div_le_div_of_nonneg_left (by positivity) hm (by linarith)).trans
        (le_add_of_nonneg_left (by positivity))
  have hsmall : ∑ i, a i ≤ S :=
    (sum_le_sum (s:=univ) fun i _ =>
      (div_le_self (sq_nonneg ‖d i‖) (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (l i))))).trans h2
  have hlarge : (K:ℝ)*(∑ i, a i) ≤ S^2 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ i, S*‖d i‖ := by
        apply sum_le_sum
        intro i _
        have f : (K:ℝ)*‖d i‖ ≤ ((l i:ℝ)+1)*S :=
          (div_le_iff₀ sp).mp (Nat.lt_floor_add_one _).le
        unfold a
        rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (l i:ℝ)+1)]
        nlinarith only [mul_le_mul_of_nonneg_right f (norm_nonneg (d i))]
      _ ≤ S^2 := by rw [← mul_sum,sq]; exact mul_le_mul_of_nonneg_left h1 sp.le
  have avg : ∑ i, a i ≤ (C^2+C)*M/(K+u) := by
    rw [le_div_iff₀ (by positivity : 0 < (K:ℝ)+u)]
    have H := add_le_add hlarge (mul_le_mul_of_nonneg_left hsmall hu.le)
    unfold S at H
    rw [← huu]
    linarith
  have tail : (∑ i, ‖d i‖^2)/(M:ℝ) ≤ (C^2+C)/u := by
    rw [div_le_div_iff₀ hm hu,← huu]
    change ∑ i, ‖d i‖^2 ≤ C*u at h2
    have e : C*u*u ≤ (C^2+C)*u^2 := by nlinarith [sq_nonneg (C*u)]
    exact (mul_le_mul_of_nonneg_right h2 hu.le).trans e
  refine (sum_le_sum (s:=univ) fun i _ => cap i).trans ?_
  rw [sum_add_distrib,← sum_div,← mul_sum,← mul_sum,mul_div_assoc]
  unfold rate
  change _ ≤ 6*(C^2+C)*((M:ℝ)/(K+u)+1/u)
  linarith [show (C^2+C)*M/(K+u) = (C^2+C)*((M:ℝ)/(K+u)) by ring,
    show (C^2+C)/u = (C^2+C)*(1/u) by ring]

theorem lower {t : Fin M → ℝ} {d : Fin M → ℂ} {C T : ℝ} (hM : 0 < M)
    (hc : 1 ≤ C) (hit : Finset (Fin M)) (hh : (hit.card:ℝ) ≤ C*Real.sqrt M)
    (hd : Real.sqrt M ≤ C * ∑ i ∈ hit, ‖d i‖)
    (ht : ∀ i ∈ hit, |t i| ≤ T) (K : ℕ) {E : ℝ} (hE : E ∈ Costs t d K) :
    rate M K ≤ 8*C^3*(1+charge T)*E := by
  obtain ⟨p,hp,obs,hk,rfl⟩ := hE
  let u := Real.sqrt (M:ℝ)
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0:ℝ) < M := by linarith
  have hu : 0 < u := Real.sqrt_pos.mpr hm0
  have huu : u^2 = M := Real.sq_sqrt hm0.le
  have cp : 0 < C := by linarith
  let e := ∑ i, (p i).bill
  have he : 0 ≤ e := sum_nonneg fun i _ => (p i).nonneg
  let F := 2*(1+charge T)
  have ct : 0 ≤ charge T := by unfold charge; positivity
  have hf : 0 < F := by unfold F; positivity
  let b (i : Fin M) := 1 + min ((p i).n:ℝ) ((p i).s (p i).n - (p i).s 0)
  have bp (i : Fin M) : 0 ≤ b i :=
    add_nonneg zero_le_one (le_min (by positivity) (sub_nonneg.mpr ((p i).strict.monotone (Nat.zero_le _))))
  have bd (i) (hi : i ∈ hit) : ‖d i‖^2 ≤ (p i).bill * (F*b i) := by
    rw [← obs i]
    refine ((p i).lower (ht i hi)).trans (mul_le_mul_of_nonneg_left ?_ (p i).nonneg)
    have h : 0 ≤ min ((p i).n:ℝ) ((p i).s (p i).n - (p i).s 0) :=
      le_min (by positivity) (sub_nonneg.mpr ((p i).strict.monotone (Nat.zero_le _)))
    unfold F b
    nlinarith
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul hit
    (f:=fun i => (p i).bill) (g:=fun i => F*b i) (r:=fun i => ‖d i‖)
    (fun i _ => (p i).nonneg) (fun i _ => mul_nonneg hf.le (bp i)) bd
  rw [← mul_sum] at cs
  have bound (Y : ℝ) (hy : ∑ i ∈ hit, b i ≤ Y) :
      (M:ℝ) ≤ C^2 * (e * (F*Y)) := by
    rw [← huu]
    refine (pow_le_pow_left₀ hu.le hd 2).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
    refine cs.trans (mul_le_mul ?_ (mul_le_mul_of_nonneg_left hy hf.le)
      (mul_nonneg hf.le (sum_nonneg fun i _ => bp i)) he)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (p i).nonneg)
  have one := bound (C*(K+u)) (by
    calc
      _ ≤ ∑ i ∈ hit, (1+((p i).n:ℝ)) := sum_le_sum fun i _ => add_le_add_right (min_le_left _ _) _
      _ ≤ C*(K+u) := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
        have a : ∑ i ∈ hit, ((p i).n:ℝ) ≤ K :=
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by positivity)).trans
            (by exact_mod_cast hk)
        change (hit.card:ℝ) ≤ C*u at hh
        nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) K)])
  have two := bound (3*M*(C*u)) (by
    calc
      _ ≤ ∑ _i ∈ hit, 3*(M:ℝ) := by
        apply sum_le_sum
        intro i _
        have h : (i.val:ℝ) < M := by exact_mod_cast i.isLt
        obtain ⟨x,y⟩ := hp i
        unfold width at x y
        exact (add_le_add_right (min_le_right _ _) (1:ℝ)).trans (by linarith)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left hh (by positivity))
  have a : (M:ℝ)/(K+u) ≤ C^3*F*e := by
    rw [div_le_iff₀ (by positivity : 0 < (K:ℝ)+u)]
    exact one.trans_eq (by ring)
  have z : 1/u ≤ 3*C^3*F*e := by
    rw [div_le_iff₀ hu]
    apply le_of_mul_le_mul_left _ hm0
    rw [mul_one]
    exact two.trans_eq (by ring)
  exact (add_le_add a z).trans_eq (by unfold F e; ring)

theorem block {t : Fin M → ℝ} {d : Fin M → ℂ} {C T : ℝ} (hM : 0 < M)
    (hc : 1 ≤ C) (h1 : ∑ i, ‖d i‖ ≤ C*Real.sqrt M)
    (h2 : ∑ i, ‖d i‖^2 ≤ C*Real.sqrt M)
    (hit : Finset (Fin M)) (hh : (hit.card:ℝ) ≤ C*Real.sqrt M)
    (hd : Real.sqrt M ≤ C * ∑ i ∈ hit, ‖d i‖)
    (ht : ∀ i ∈ hit, |t i| ≤ T) (K : ℕ) :
    rate M K / (8*C^3*(1+charge T)) ≤ Q t d K ∧ Q t d K ≤ 6*(C^2+C)*rate M K := by
  obtain ⟨E,he,H⟩ := upper (t:=t) hM hc h1 h2 K
  have cp : 0 < C := by linarith
  have h (x : ℝ) (hx : x ∈ Costs t d K) : rate M K / (8*C^3*(1+charge T)) ≤ x := by
    rw [div_le_iff₀ (by unfold charge; positivity),mul_comm x]
    exact lower hM hc hit hh hd ht K hx
  exact ⟨le_csInf ⟨E,he⟩ h,(csInf_le ⟨_,h⟩ he).trans H⟩

#print axioms upper
#print axioms lower
#print axioms block
end OrbFree
end
