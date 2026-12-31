import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace OrbJoint
open Finset Filter
open scoped Classical Topology
set_option maxHeartbeats 1150000

def logistic (t : ℝ) := 1/(1+Real.exp (-t))
def uniform (u t : ℝ) := min 1 (max 0 (1/2+t/(2*u)))
def F (q u t : ℝ) := q * logistic t + (1-q)*uniform u t
def mid {M : ℕ} (i : Fin M) : ℝ := ((i.val:ℝ)+1/2)/M

theorem logStrict : StrictMono logistic := by
  intro x y h
  exact one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_right (Real.exp_lt_exp.mpr (by linarith : -y < -x)) _)

theorem monotone {u q : ℝ} (hu : 0 < u) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Monotone (F q u) := by
  intro x y h
  exact add_le_add (mul_le_mul_of_nonneg_left (logStrict.monotone h) hq)
    (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (max_le_max le_rfl (add_le_add_right
        (div_le_div_of_nonneg_right h (by positivity : 0 ≤ 2*u)) _))) (by linarith))

theorem bounds {u q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (t : ℝ) :
    0 ≤ F q u t ∧ F q u t ≤ 1 := by
  have h : 0 ≤ 1-q := by linarith
  have hlo : 0 ≤ uniform u t := le_min zero_le_one (le_max_left _ _)
  have hhi : uniform u t ≤ 1 := min_le_left _ _
  have he : logistic t ≤ 1 := div_le_self zero_le_one (by linarith [Real.exp_pos (-t)])
  exact ⟨add_nonneg (mul_nonneg hq (by unfold logistic; positivity)) (mul_nonneg h hlo),
    (add_le_add (mul_le_mul_of_nonneg_left he hq)
      (mul_le_mul_of_nonneg_left hhi h)).trans_eq (by ring)⟩

/-- One unit of rounding loss on either side, independent of the mixture. -/
theorem hit_count {M : ℕ} (hM : 0 < M) (t : Fin M → ℝ) (f : ℝ → ℝ)
    (hf : Monotone f) (ht : ∀ i, f (t i) = mid i)
    {a b : ℝ} (ha : 0 ≤ f a) (hb : f b ≤ 1) :
    (M:ℝ)*(f b-f a) ≤ ((univ.filter (fun i => a ≤ t i ∧ t i ≤ b)).card:ℝ)+2 := by
  let X := univ.filter fun i => t i < a
  let Y := univ.filter fun i => b < t i
  let Z := univ.filter fun i => a ≤ t i ∧ t i ≤ b
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hx : (X.card:ℝ) ≤ M*f a+1 := by
    have h : X.card ≤ (range (⌊(M:ℝ)*f a⌋₊+1)).card := by
      apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
      intro i hi
      have g := hf (mem_filter.mp hi).2.le
      rw [ht,mid,div_le_iff₀ hm] at g
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by nlinarith)))
    rw [card_range] at h
    exact (Nat.cast_le.mpr h).trans (by push_cast; exact add_le_add_left (Nat.floor_le (by positivity)) _)
  have hy : (Y.card:ℝ) ≤ M*(1-f b)+1 := by
    have h : Y.card ≤ (range (⌊(M:ℝ)*(1-f b)⌋₊+1)).card := by
      apply card_le_card_of_injOn (fun i : Fin M => M-1-i.val)
      · intro i hi
        have g := hf (mem_filter.mp hi).2.le
        rw [ht,mid,le_div_iff₀ hm] at g
        refine mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
        rw [Nat.cast_sub (by omega : i.val ≤ M-1),Nat.cast_sub hM,Nat.cast_one]
        nlinarith
      · intro i _ j _ h
        exact Fin.ext (by dsimp at h; omega)
    rw [card_range] at h
    have : 0 ≤ 1-f b := by linarith
    exact (Nat.cast_le.mpr h).trans (by push_cast; exact add_le_add_left (Nat.floor_le (by positivity)) _)
  have h : M ≤ X.card + Y.card + Z.card := by
    have sub : (univ : Finset (Fin M)) ⊆ X ∪ Y ∪ Z := by
      intro i _
      simp only [X,Y,Z,mem_union,mem_filter,mem_univ,true_and]
      rcases lt_or_ge (t i) a with e|e
      · exact Or.inl (Or.inl e)
      rcases lt_or_ge b (t i) with g|g
      · exact Or.inl (Or.inr g)
      exact Or.inr ⟨e,g⟩
    simpa using (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hh : (M:ℝ) ≤ X.card + (Y.card:ℝ) + Z.card := by exact_mod_cast h
  change _ ≤ (Z.card:ℝ)+2
  linarith

theorem reflect (x : ℝ) : logistic (-x) = 1 - logistic x := by
  rw [logistic,logistic,neg_neg,Real.exp_neg]; field_simp; ring

end OrbJoint
end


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

noncomputable section
namespace OrbFree
open OrbJoint Finset
open scoped Classical
set_option maxHeartbeats 1300000

def logit {M : ℕ} (i : Fin M) := Real.log (mid i / (1-mid i))
theorem invert {M : ℕ} (i : Fin M) : logistic (logit i) = mid i := by
  have pos : 0 < M := Nat.zero_lt_of_lt i.isLt
  have h : (0:ℝ) < mid i := by unfold mid; positivity
  have l : mid i < 1 := by
    rw [mid,div_lt_iff₀ (by positivity : 0 < (M:ℝ))]
    linarith [show (i.val:ℝ)+1 ≤ M by exact_mod_cast i.isLt]
  have e : 0 < 1-mid i := by linarith
  rw [logistic,logit,Real.exp_neg,Real.exp_log (by positivity)]
  field_simp
  <;> ring

def weight (a : ℝ) := Real.exp (-a) / (2*(1+Real.exp (-a))^2)

theorem increment (a h : ℝ) (hh : 0 < h) (ht : h ≤ 1) :
    weight a*h ≤ logistic (a+h) - logistic a := by
  have ha : 0 < Real.exp (-a) := Real.exp_pos _
  have ht' : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he := (decay hh).1
  rw [min_eq_right ht] at he
  let r := Real.exp (-a)
  let s := Real.exp (-h)
  have sr : 0 < r := ha
  have ss : 0 < s := Real.exp_pos _
  have g : h/2 ≤ 1-s := he
  have less : 1+r*s ≤ 1+r := by nlinarith [show s ≤ 1 from ht']
  unfold weight logistic
  rw [neg_add,Real.exp_add]
  change r/(2*(1+r)^2)*h ≤ 1/(1+r*s)-1/(1+r)
  calc
    _ = r*(h/2)/((1+r)*(1+r)) := by field_simp <;> ring
    _ ≤ r*(1-s)/((1+r*s)*(1+r)) :=
      div_le_div₀ (mul_nonneg sr.le (by linarith)) (mul_le_mul_of_nonneg_left g sr.le)
        (by positivity) (mul_le_mul_of_nonneg_right less (by positivity))
    _ = _ := by field_simp; ring

theorem logistic_count {M : ℕ} (a : ℝ) (hM : 0 < M) :
    weight a*Real.sqrt M ≤
      ((univ.filter (fun i : Fin M => a ≤ logit i ∧ logit i ≤ a+1/Real.sqrt M)).card:ℝ)+2 := by
  have hu : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr (by exact_mod_cast hM)
  have hu0 : 0 < Real.sqrt M := by linarith
  have le : ∀ x, logistic x ≤ 1 := fun x =>
    div_le_self zero_le_one (by linarith [Real.exp_pos (-x)])
  have h := hit_count hM logit logistic logStrict.monotone invert
    (show 0 ≤ logistic a by unfold logistic; positivity) (le (a+1/Real.sqrt M))
  refine le_trans ?_ h
  have eq : weight a*Real.sqrt M = M*(weight a*(1/Real.sqrt M)) := by
    field_simp
    nlinarith [congrArg (fun x => weight a*x) (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) M))]
  rw [eq]
  exact mul_le_mul_of_nonneg_left (increment a _ (by positivity) (div_le_self zero_le_one hu))
    (by positivity)

/-- Uniform in all natural budgets. For fixed B and ordinate a the threshold
    is independent of the readings and of the budget. -/
theorem logistic_block {M : ℕ} {d : Fin M → ℂ} {B a : ℝ} (hM : 0 < M) (hb : 1 ≤ B)
    (large : 2 ≤ Real.sqrt M / B) (hw : 2 ≤ B * weight a)
    (h1 : ∑ i, ‖d i‖ ≤ B*Real.sqrt M)
    (h2 : ∑ i, ‖d i‖^2 ≤ B*Real.sqrt M)
    (strong : ∀ i : Fin M, |logit i - a| ≤ 1/Real.sqrt M → 1 ≤ B*‖d i‖)
    (K : ℕ) :
    rate M K / (8*(B^2)^3*(1+charge (|a|+1))) ≤ Q logit d K ∧
      Q logit d K ≤ 6*((B^2)^2+B^2)*rate M K := by
  let X := univ.filter (fun i : Fin M => a ≤ logit i ∧ logit i ≤ a+1/Real.sqrt M)
  have bp : 0 < B := by linarith
  have hu : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr (by exact_mod_cast hM)
  have close (i : Fin M) (hi : i ∈ X) : |logit i-a| ≤ 1/Real.sqrt M := by
    have ht := (mem_filter.mp hi).2
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have ct : (X.card:ℝ) ≤ B*∑ i ∈ X, ‖d i‖ := by
    rw [mul_sum]
    simpa using sum_le_sum (s:=X) fun i hi => strong i (close i hi)
  have hh : (X.card:ℝ) ≤ B^2 * Real.sqrt M := by
    rw [sq,mul_assoc]
    exact ct.trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)).trans h1) bp.le)
  have hd : Real.sqrt M ≤ B^2*∑ i ∈ X, ‖d i‖ := by
    have H : weight a * Real.sqrt M ≤ (X.card:ℝ)+2 := logistic_count a hM
    have g := (le_div_iff₀ bp).mp large
    have ub : Real.sqrt M ≤ B*(X.card:ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg M),mul_le_mul_of_nonneg_left H bp.le]
    rw [sq,mul_assoc]
    exact ub.trans (mul_le_mul_of_nonneg_left ct bp.le)
  have mono := mul_le_mul_of_nonneg_right (show B ≤ B^2 by nlinarith) (Real.sqrt_nonneg M)
  refine block hM (by nlinarith : 1 ≤ B^2) (h1.trans mono) (h2.trans mono) X hh hd ?_ K
  intro i hi
  have g := (close i hi).trans (div_le_self zero_le_one hu)
  have j := abs_add_le (logit i-a) a
  rw [sub_add_cancel] at j
  linarith

#print axioms invert
#print axioms logistic_count
#print axioms logistic_block
end OrbFree
end
noncomputable section
namespace OrbJoint
open Finset
set_option maxHeartbeats 1200000

theorem logistic_delta {x y a : ℝ} (h : x ≤ y) (ha : a ≤ x) :
    logistic y - logistic x ≤ Real.exp (-a)*(y-x) := by
  rcases h.eq_or_lt with e|e
  · simp [e]
  have eq : logistic y - logistic x =
      (Real.exp (-x)*(1-Real.exp (-(y-x)))) /
      ((1+Real.exp (-y))*(1+Real.exp (-x))) := by
    unfold logistic
    field_simp
    have he : Real.exp (-x) * Real.exp (-(y-x)) = Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  rw [eq]
  have d := OrbFree.decay (sub_pos.mpr e)
  have s := d.2.trans (min_le_right _ _)
  have z : 0 ≤ 1-Real.exp (-(y-x)) := by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have b : 1 ≤ (1+Real.exp (-y))*(1+Real.exp (-x)) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Real.exp_pos _).le)
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  exact (div_le_self (mul_nonneg (Real.exp_pos _).le z) b).trans
    (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) s z (Real.exp_pos _).le)

end OrbJoint
end
noncomputable section
namespace OrbProfile
open Filter
open scoped Topology
set_option maxHeartbeats 1200000

/-- H on the imaginary axis with a = 1/2. -/
def H (x : ℝ) := Complex.exp (Complex.I * (x:ℂ)) * (Real.sinc (x/2):ℂ)
theorem norm_H (x : ℝ) : ‖H x‖ = |Real.sinc (x/2)| := by
  simp [H,norm_mul,Complex.norm_exp]

theorem bounded (x : ℝ) : ‖H x‖ ≤ 1 := by rw [norm_H]; exact Real.abs_sinc_le_one _

theorem inverse (x : ℝ) (hx : x ≠ 0) : ‖H x‖ ≤ 2/|x| := by
  rw [norm_H,Real.sinc_of_ne_zero (div_ne_zero hx (by norm_num)),abs_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 1/(|x|/2) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ = _ := by ring

theorem envelope (x : ℝ) : ‖H x‖ ≤ 3/(1+|x|) := by
  rw [le_div_iff₀ (by positivity : 0 < 1+|x|)]
  by_cases h : x = 0
  · subst x; norm_num [H]
  have h' := (le_div_iff₀ (abs_pos.mpr h)).mp (inverse x h)
  linarith [bounded x]

theorem gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x : ℝ, δ ≤ |x| → ‖H x‖ ≤ r := by
  let a := min δ 4
  have ap : 0 < a := lt_min hδ (by norm_num)
  have h : Continuous (fun x : ℝ => |Real.sinc (x/2)|) :=
    (Real.continuous_sinc.comp (continuous_id.div_const 2)).abs
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (min_le_right δ 4))
    h.continuousOn
  have zp : 0 < z := ap.trans_le hz.1
  refine ⟨max (1/2) |Real.sinc (z/2)|,lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) ?_,?_⟩
  · have z0 : z/2 ≠ 0 := by positivity
    rw [Real.sinc_of_ne_zero z0,abs_div,div_lt_one (abs_pos.mpr z0)]
    exact Real.abs_sin_lt_abs z0
  intro x hx
  rcases le_total 4 |x| with e|e
  · have hn := abs_pos.mp (hδ.trans_le hx)
    exact (inverse x hn).trans ((div_le_iff₀ (abs_pos.mpr hn)).mpr
      (by linarith : (2:ℝ) ≤ 1/2*|x|) |>.trans (le_max_left _ _))
  have w := hmax (show |x| ∈ Set.Icc a 4 from ⟨(min_le_left _ _).trans hx,e⟩)
  rw [norm_H]
  apply le_trans _ (le_max_right _ _)
  rcases le_total 0 x with h|h
  · simpa [abs_of_nonneg h] using w
  · simpa [abs_of_nonpos h,neg_div] using w

/-- A fixed-width central plateau, without invoking asymptotic equivalence. -/
theorem plateau {R t : ℝ} {N : ℕ} (hN : 1 ≤ (N:ℝ)) (hr : R^2 ≤ N)
    (ht : |t| ≤ R/Real.sqrt N) :
    Real.exp (-(R^2)/4) ≤ ‖H (-t)^N‖ := by
  have pn : (0:ℝ) < N := by linarith
  have a := (le_div_iff₀ (Real.sqrt_pos.mpr pn)).mp ht
  have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) a 2
  rw [mul_pow,sq_abs,Real.sq_sqrt pn.le] at h
  have h1 : t^2 ≤ 1 := le_of_mul_le_mul_right (by linarith : t^2*N ≤ 1*N) pn
  have sm : |(-t)/2| < Real.pi/2 := by
    rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [Real.pi_gt_three,sq_abs t]
  have g : Real.exp (-(t^2)/4) ≤ ‖H (-t)‖ := by
    rw [norm_H,show -(t^2)/4 = -(t^2/4) by ring,Real.exp_neg,← one_div]
    refine (one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)).trans ?_
    refine le_trans ?_ ((Real.one_sub_sq_div_two_le_cos.trans (Real.cos_le_sinc sm)).trans (le_abs_self _))
    rw [div_le_iff₀ (by positivity : 0 < t^2/4+1)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg t)]
  rw [norm_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le g N)
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  linarith
#print axioms gap
#print axioms plateau


variable {I : Type}
/-- The bounds here are on the ordinates, separately from any prime readings. -/
structure Spectrum (I : Type) where
  γ : I → ℝ
  m : I → ℕ
  α : ℝ
  pos : 0 < α
  gap : ∀ i, 2*α ≤ |γ i|
  C : ℝ
  cp : 0 < C
  summable : ∀ t : ℝ, Summable fun i => (m i:ℝ)/(1+|γ i - t|)^2
  weight : ∀ t : ℝ, ∑' i, (m i:ℝ)/(1+|γ i - t|)^2 ≤ C*Real.log (3+|t|)

def Z (s : Spectrum I) (n : ℕ) (t : ℝ) : ℂ :=
  ∑' i, (s.m i:ℂ)*H (s.γ i - t)^n

theorem major (s : Spectrum I) {n : ℕ} (hn : 2 ≤ n) {t r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖H (s.γ i-t)‖ ≤ r) :
    ‖Z s n t‖ ≤ (9*r^(n-2))*(s.C * Real.log (3+|t|)) := by
  let f (i : I) := (s.m i:ℂ)*H (s.γ i-t)^n
  let g (i : I) := (s.m i:ℝ)/(1+|s.γ i-t|)^2
  have h1 (i : I) : ‖f i‖ ≤ 9*r^(n-2) * g i := by
    unfold f g
    rw [norm_mul,Complex.norm_natCast,norm_pow]
    conv_lhs => rhs; rw [show n = n-2+2 by omega,pow_add]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h i) (n-2))
        (pow_le_pow_left₀ (norm_nonneg _) (envelope _) 2) (by positivity) (by positivity))
      (by positivity : 0 ≤ (s.m i:ℝ)))
    rw [div_pow]; exact le_of_eq (by ring)
  have sg := (s.summable t).mul_left (9*r^(n-2))
  have sf := Summable.of_nonneg_of_le (fun i => norm_nonneg (f i)) h1 sg
  refine (norm_tsum_le_tsum_norm sf).trans ((sf.tsum_le_tsum h1 sg).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (s.weight t) (by positivity)

def central (n : ℕ) (t : ℝ) : ℂ := (1/2)*H (-t)^n
def Rapid (f : ℕ → ℝ → ℂ) : Prop :=
  ∀ L : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ Real.sqrt n →
    ‖f n t‖ ≤ C/(n:ℝ)^L

/-- D is the corrected prime power reading and sq is the square contribution.
    The contour estimate and fixed-field prime estimates enter separately. -/
structure Inputs (s : Spectrum I) (d D sq higher : ℕ → ℝ → ℂ) : Prop where
  split : ∀ n t, d n t = -D n t + sq n t + higher n t
  contour : Rapid (fun n t => D n t + Z s n t)
  squares : Rapid (fun n t => sq n t - central n t)
  powers : Rapid higher

variable {s : Spectrum I} {d D sq higher : ℕ → ℝ → ℂ}
theorem profile (h : Inputs s d D sq higher) :
    Rapid (fun n t => d n t - (central n t + Z s n t)) := by
  intro L
  obtain ⟨a,ha,hA⟩ := h.contour L
  obtain ⟨b,hb,hB⟩ := h.squares L
  obtain ⟨c,hc,hC⟩ := h.powers L
  refine ⟨a+b+c,by positivity,?_⟩
  filter_upwards [hA,hB,hC] with n x y z t ht
  rw [h.split,show -D n t + sq n t + higher n t - (central n t + Z s n t) =
    -(D n t+Z s n t)+(sq n t-central n t)+higher n t by ring,add_div,add_div]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ (y t ht))) (z t ht))
  rw [norm_neg]; exact x t ht

theorem profile_upper (h : Inputs s d D sq higher) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ Real.sqrt n →
      ‖d n t‖ ≤ B*Real.log (3+|t|) := by
  obtain ⟨C,hC,Htail⟩ := profile h 0
  have h3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have cp := s.cp
  refine ⟨(C+1)/Real.log 3 + 9*s.C,by positivity,?_⟩
  filter_upwards [Htail,eventually_ge_atTop 2] with n hN hn t ht
  have e := hN t ht
  rw [pow_zero,div_one] at e
  have ct : ‖central n t‖ ≤ 1 := by
    rw [central,norm_mul,norm_pow]
    norm_num
    nlinarith [pow_le_one₀ (norm_nonneg (H (-t))) (bounded (-t)) (n:=n)]
  have z := major s hn zero_le_one (t:=t) (fun _ => bounded _)
  rw [one_pow,mul_one] at z
  have w := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num : (0:ℝ)<3)
    (le_add_of_nonneg_right (abs_nonneg t))) (by positivity : 0 ≤ (C+1)/Real.log 3)
  rw [div_mul_cancel₀ _ h3.ne'] at w
  linarith [norm_sub_norm_le (d n t) (central n t + Z s n t),norm_add_le (central n t) (Z s n t)]
#print axioms major
#print axioms profile
#print axioms profile_upper


theorem isolated (s : Spectrum I) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ s.α → ‖Z s n t‖ ≤ 1/(n:ℝ)^L := by
  obtain ⟨r,rp,rt,bound⟩ := gap s.pos
  have cp := s.cp
  have a := s.pos
  let B := 9 * (s.C * Real.log (3+s.α)) / r^2
  have Bp : 0 < B := by
    have := Real.log_pos (by linarith : 1 < 3+s.α)
    unfold B; positivity
  have H := tendsto_pow_const_mul_const_pow_of_lt_one L rp.le rt
  filter_upwards [H.eventually (gt_mem_nhds (show 0 < 1/B by positivity)),eventually_ge_atTop 2]
    with n hn hn2 t ht
  have ng (i : I) : s.α ≤ |s.γ i-t| := by
    have he := abs_add_le (s.γ i-t) t
    rw [sub_add_cancel] at he
    linarith [s.gap i]
  refine (major s hn2 rp.le (fun i => bound _ (ng i))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity : 0 < 3+|t|) (by linarith : 3+|t| ≤ 3+s.α)) cp.le)
    (by positivity : 0 ≤ 9*r^(n-2))).trans ?_
  have hn0 : 0 < n := by omega
  change (n:ℝ)^L * r^n < 1/B at hn
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)^L)]
  refine le_trans (le_of_eq ?_) ((lt_div_iff₀ Bp).mp hn).le
  rw [show r^n = r^(n-2)*r^2 by rw [← pow_add,Nat.sub_add_cancel hn2]]
  unfold B
  field_simp

theorem near (h : Inputs s d D sq higher) (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ R/Real.sqrt n → B ≤ ‖d n t‖ := by
  let b := Real.exp (-(R^2)/4) / 4
  have bp : 0 < b := by unfold b; positivity
  obtain ⟨C,cp,error⟩ := profile h 1
  have sp := s.pos
  refine ⟨b,bp,?_⟩
  filter_upwards [error, isolated s 1, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((C+1)/b)), tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((R/s.α)^2)), tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (R^2)),eventually_ge_atTop 1]
    with n he hz late far hn hn1 t ht
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hp : 0 < (n:ℝ) := by linarith
  have h2 := (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mp ht
  have h3 := Real.sq_sqrt hp.le
  have x : |t| ≤ Real.sqrt n := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp)
    nlinarith
  have y : |t| ≤ s.α := by
    have hg : R/s.α ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
    have ha := (div_le_iff₀ sp).mp hg
    exact le_of_mul_le_mul_right (by linarith : |t| *Real.sqrt n ≤ s.α * Real.sqrt n)
      (Real.sqrt_pos.mpr hp)
  have z := hz t y
  have e := he t x
  rw [pow_one] at z e
  have tiny : C/n + 1/n ≤ b := by
    rw [← add_div,div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ bp).mp late
  have big : 2*b ≤ ‖central n t‖ := by
    rw [central,norm_mul]
    norm_num
    unfold b
    have ph := plateau h1 hn ht
    rw [norm_pow] at ph
    linarith
  have sub := norm_sub_norm_le (central n t + Z s n t) (d n t)
  rw [norm_sub_rev] at sub
  have add := norm_sub_norm_le (central n t) (central n t+Z s n t)
  rw [sub_add_cancel_left,norm_neg] at add
  linarith
#print axioms isolated
#print axioms near
end OrbProfile
end


noncomputable section
namespace OrbProfile
open Real
set_option maxHeartbeats 1200000

theorem single_decay (x : ℝ) : ‖H x‖^2 * (1+x^2/256) ≤ 1 := by
  rcases le_total |x| 4 with e|e
  · have a : |x/4| ≤ 1 := by rw [abs_div]; norm_num; linarith
    have eq : Real.sinc (x/2) = Real.sinc (x/4)*Real.cos (x/4) := by
      by_cases h : x = 0
      · simp [h]
      rw [Real.sinc_of_ne_zero (div_ne_zero h (by norm_num : (2:ℝ) ≠ 0)),
        Real.sinc_of_ne_zero (div_ne_zero h (by norm_num : (4:ℝ) ≠ 0)),
        show Real.sin (x/2) = 2*Real.sin (x/4)*Real.cos (x/4) by
          rw [← Real.sin_two_mul]; congr 1; ring]
      ring
    have p : 0 ≤ Real.cos (x/4) := by
      nlinarith [Real.one_sub_sq_div_two_le_cos (x:=x/4),
        pow_le_pow_left₀ (abs_nonneg _) a 2,sq_abs (x/4)]
    have bound : ‖H x‖ ≤ Real.cos (x/4) := by
      rw [norm_H,eq,abs_mul,abs_of_nonneg p]
      exact mul_le_of_le_one_left p (Real.abs_sinc_le_one _)
    have ck := Real.cos_le_one_sub_mul_cos_sq (a.trans (by linarith [Real.pi_gt_three]))
    have pi : 1/8 ≤ 2/Real.pi^2 := by
      rw [le_div_iff₀ (by positivity : 0 < Real.pi^2)]
      nlinarith [Real.pi_lt_four,Real.pi_pos]
    have g : ‖H x‖^2 ≤ 1-x^2/128 := by
      nlinarith [mul_le_mul_of_nonneg_right pi (sq_nonneg (x/4)),
        mul_le_of_le_one_right (norm_nonneg (H x)) (bounded x)]
    refine (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ 1+x^2/256)).trans ?_
    nlinarith [sq_nonneg x,sq_nonneg (x^2)]
  · have h : 0 < |x| := by linarith
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (inverse x (abs_pos.mp h)) 2) (by positivity : 0 ≤ 1+x^2/256)).trans ?_
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < |x|^2)]
    nlinarith [sq_abs x]

/-- Reserve four groups of powers, giving a summable majorant after sampling. -/
theorem rational_decay (x : ℝ) {m n : ℕ} (hn : 4*m ≤ n) :
    ‖H x ^ n‖ ≤ 1 / (1+(m:ℝ)*x^2/256)^2 := by
  have a : 1+(m:ℝ)*x^2/256 ≤ (1+x^2/256)^m := by
    rw [mul_div_assoc]
    exact one_add_mul_le_pow (by nlinarith : (-2:ℝ) ≤ x^2/256) m
  rw [norm_pow,le_div_iff₀ (by positivity : 0 < (1+(m:ℝ)*x^2/256)^2)]
  refine (mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) (bounded x) hn)
    (pow_le_pow_left₀ (by positivity) a 2) (sq_nonneg _) (by positivity)).trans ?_
  rw [show 4*m = 2*m*2 by ring,pow_mul _ (2*m) 2,pow_mul _ 2 m,← mul_pow,← mul_pow]
  exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (single_decay x))

#print axioms rational_decay
end OrbProfile
end

noncomputable section
namespace OrbProfile
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
variable {M : ℕ}

/-- A short interval hits at most one sample plus the interval length
    times the reciprocal spacing. -/
theorem short {u B : ℝ} (hu : 0 < u) (hb : 0 ≤ B) (t : Fin M → ℝ)
    (S : Finset (Fin M)) (spacing : ∀ i ∈ S, ∀ j ∈ S, (i.val:ℝ) - j.val ≤ B*|t i - t j|)
    (diam : ∀ i ∈ S, ∀ j ∈ S, |t i - t j| ≤ 1/u) :
    (S.card:ℝ) ≤ 1+B/u := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]; positivity
  let a := S.min' h
  have ma : a ∈ S := min'_mem S h
  have bound (i) (hi : i ∈ S) : ((i.val:ℝ)-a.val) ≤ B/u :=
    (spacing i hi a ma).trans ((mul_le_mul_of_nonneg_left (diam i hi a ma) hb).trans_eq (by ring))
  have key (i) (hi : i ∈ S) : a.val ≤ i.val := min'_le S i hi
  have cap : S.card ≤ (range (⌊B/u⌋₊+1)).card := by
    apply card_le_card_of_injOn (fun i : Fin M => i.val - a.val)
    · intro i hi
      refine mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
      rw [Nat.cast_sub (key i hi)]
      exact bound i hi
    · intro i hi j hj he
      have := key i hi
      have := key j hj
      exact Fin.ext (by dsimp at he; omega)
  rw [card_range] at cap
  exact (Nat.cast_le.mpr cap).trans (by push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ B/u)])

def shell (u a : ℝ) (t : Fin M → ℝ) (i : Fin M) := ⌊u*|a-t i|⌋₊

theorem shell_size {u B : ℝ} (hu : 0 < u) (hb : 0 ≤ B) (t : Fin M → ℝ)
    (S : Finset (Fin M)) (spacing : ∀ i ∈ S, ∀ j ∈ S, (i.val:ℝ) - j.val ≤ B*|t i - t j|)
    (a : ℝ) (k : ℕ) :
    ((S.filter (fun i => shell u a t i = k)).card:ℝ) ≤ 2*(1+B/u) := by
  let A := S.filter (fun i => shell u a t i = k)
  have mem (i) (hi : i ∈ A) : i ∈ S ∧ (k:ℝ) ≤ u*|a-t i| ∧ u*|a-t i| < k+1 := by
    obtain ⟨h,e⟩ := mem_filter.mp hi
    rw [← e]
    exact ⟨h,Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have side (p : Fin M → Prop) [DecidablePred p]
      (same : ∀ i j, p i → p j → (t i ≤ a ∧ t j ≤ a) ∨ (a ≤ t i ∧ a ≤ t j)) :
      ((A.filter p).card:ℝ) ≤ 1+B/u := by
    refine short hu hb t _ (fun i hi j hj =>
      spacing i (mem i (mem_filter.mp hi).1).1 j (mem j (mem_filter.mp hj).1).1) ?_
    intro i hi j hj
    obtain ⟨ii,pi⟩ := mem_filter.mp hi
    obtain ⟨jj,pj⟩ := mem_filter.mp hj
    obtain ⟨_,li,ri⟩ := mem i ii
    obtain ⟨_,lj,rj⟩ := mem j jj
    rw [le_div_iff₀ hu,show |t i-t j| *u = |(t i-t j)*u| by rw [abs_mul,abs_of_pos hu],abs_le]
    rcases same i j pi pj with ⟨x,y⟩|⟨x,y⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr x)] at li ri
      rw [abs_of_nonneg (sub_nonneg.mpr y)] at lj rj
      constructor <;> linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr x)] at li ri
      rw [abs_of_nonpos (sub_nonpos.mpr y)] at lj rj
      constructor <;> linarith
  change (A.card:ℝ) ≤ _
  have eq := card_filter_add_card_filter_not (s:=A) (fun i => t i ≤ a)
  have e := congrArg (fun x : ℕ => (x:ℝ)) eq
  rw [Nat.cast_add] at e
  linarith [side (fun i => t i ≤ a) (fun i j hi hj => Or.inl ⟨hi,hj⟩),
    side (fun i => ¬ t i ≤ a) (fun i j hi hj => Or.inr ⟨le_of_not_ge hi,le_of_not_ge hj⟩)]

theorem layer (a : ℝ) {u : ℝ} (hu : 0 < u) (t : Fin M → ℝ)
    (i : Fin M) {n : ℕ} (hn : 8 ≤ n) (hm : u^2 ≤ n) :
    ‖H (a - t i)^n‖ ≤ 8192*(1/((shell u a t i:ℝ)+1)-1/((shell u a t i:ℝ)+2)) := by
  let k := (shell u a t i:ℝ)
  let m := n/4
  have nn : 4*m ≤ n := by unfold m; omega
  have lo : u^2 ≤ 8*(m:ℝ) := hm.trans (by exact_mod_cast (by unfold m; omega : n ≤ 8*m))
  have kp : 0 ≤ k := by unfold k; positivity
  have h : k ≤ u*|a-t i| := Nat.floor_le (by positivity)
  have g := pow_le_pow_left₀ kp h 2
  rw [mul_pow,sq_abs] at g
  have v := g.trans (mul_le_mul_of_nonneg_right lo (sq_nonneg _))
  refine (rational_decay _ nn).trans ?_
  change _ ≤ 8192*(1/(k+1)-1/(k+2))
  rw [show 1/(k+1)-1/(k+2) = 1/((k+1)*(k+2)) by field_simp; ring,
    ← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  have c : 0 ≤ (m:ℝ)*(a-t i)^2/256 := by positivity
  nlinarith [sq_nonneg (k-1),sq_nonneg ((m:ℝ)*(a-t i)^2/256)]

theorem sample_bound {u B : ℝ} (hu : 0 < u) (hb : 0 ≤ B) (t : Fin M → ℝ)
    (S : Finset (Fin M)) (spacing : ∀ i ∈ S, ∀ j ∈ S, (i.val:ℝ) - j.val ≤ B*|t i - t j|)
    (a : ℝ) (n : Fin M → ℕ) (hn : ∀ i, 8 ≤ n i) (hm : ∀ i, u^2 ≤ n i) :
    ∑ i ∈ S, ‖H (a-t i)^(n i)‖ ≤ 16384*(1+B/u) := by
  let L := S.sup (shell u a t)+1
  have hl : ∀ i ∈ S, shell u a t i ∈ range L :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  let w (k : ℕ) := 1/((k:ℝ)+1)
  have dec (k : ℕ) : 0 ≤ w k - w (k+1) := by
    unfold w; push_cast
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [← sum_fiberwise_of_maps_to hl]
  calc
    _ ≤ ∑ k ∈ range L, (16384*(1+B/u))*(w k - w (k+1)) := by
      refine sum_le_sum fun k _ => ?_
      let X := S.filter (fun i => shell u a t i = k)
      calc
        _ ≤ ∑ _i ∈ X, 8192*(w k - w (k+1)) := by
          refine sum_le_sum fun i hi => ?_
          have g := layer a hu t i (hn i) (hm i)
          rw [(mem_filter.mp hi).2] at g
          simpa [w,show (2:ℝ) = 1+1 by norm_num,add_assoc] using g
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right (shell_size hu hb t S spacing a k)
            (mul_nonneg (by norm_num : (0:ℝ) ≤ 8192) (dec k))).trans_eq (by ring)
    _ ≤ _ := by
      have tele : ∑ k ∈ range L, (w k - w (k+1)) = w 0 - w L := by
        rw [sum_sub_distrib,← neg_sub (w L) (w 0),← sum_range_sub w L,sum_sub_distrib,neg_sub]
      rw [← mul_sum,tele]
      apply mul_le_of_le_one_right (by positivity)
      have : 0 ≤ w L := by unfold w; positivity
      simpa [w] using (sub_le_self (w 0) this)
#print axioms short
#print axioms shell_size
#print axioms layer
#print axioms sample_bound
end OrbProfile
end





noncomputable section
namespace OrbMoment
open OrbProfile OrbFree OrbJoint Finset Filter
open scoped Classical
set_option maxHeartbeats 1800000
variable {M : ℕ}

def size (x : ℝ) := 1+|x|
theorem spos (x : ℝ) : 0 < size x := by unfold size; positivity
theorem sone (x : ℝ) : 1 ≤ size x := le_add_of_nonneg_right (abs_nonneg _)
theorem size_sub (x y : ℝ) : size x ≤ size (x-y) * size y := by
  have h := abs_add_le (x-y) y
  rw [sub_add_cancel] at h
  unfold size
  nlinarith [mul_nonneg (abs_nonneg (x-y)) (abs_nonneg y)]

theorem logit_exp (i : Fin M) : Real.exp |logit i| ≤ 2*M := by
  have hm : (0:ℝ) < M := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have h : 1/(2*M) ≤ logistic (-|logit i|) := by
    rcases le_total 0 (logit i) with e|e
    · rw [abs_of_nonneg e,reflect,invert,mid]
      have v : (i.val:ℝ)+1 ≤ M := by exact_mod_cast i.isLt
      field_simp
      linarith
    · rw [abs_of_nonpos e,neg_neg,invert,mid]
      field_simp
      linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  rw [logistic,neg_neg,div_le_div_iff₀ (by positivity) (by positivity)] at h
  linarith

theorem small_cube (i : Fin M) : size (logit i)^3 ≤ 100*Real.sqrt M := by
  have h := Real.pow_div_factorial_le_exp (size (logit i)) (spos _).le 6
  norm_num [Nat.factorial] at h
  have e : Real.exp (size (logit i)) ≤ 3*(2*M) := by
    rw [size,Real.exp_add]
    exact mul_le_mul (by linarith [Real.exp_one_lt_d9]) (logit_exp i)
      (Real.exp_pos _).le (by norm_num)
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) M),Real.sqrt_nonneg (M:ℝ),
    sq_nonneg (size (logit i)^3 - 100*Real.sqrt M)]

theorem spacing {y : ℝ} (i j : Fin M)
    (hi : y - 1 ≤ logit i ∧ logit i ≤ y+1) (hj : y-1 ≤ logit j ∧ logit j ≤ y+1) :
    (i.val:ℝ)-j.val ≤ M*Real.exp (1-|y|)*|logit i-logit j| := by
  have hm : (0:ℝ) < M := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have e : (i.val:ℝ)-j.val = M*(logistic (logit i) - logistic (logit j)) := by
    rw [invert,invert,mid,mid]; field_simp <;> ring
  rw [e,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm.le
  rcases le_total (logit i) (logit j) with a|a
  · exact (sub_nonpos.mpr (logStrict.monotone a)).trans (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr a)]
  rcases le_total 0 y with p|p
  · rw [abs_of_nonneg p,show 1-y = -(y-1) by ring]
    exact logistic_delta a hj.1
  · rw [abs_of_nonpos p,show 1- -y = -(-y-1) by ring]
    have h1 := logistic_delta (neg_le_neg a) (by linarith [hi.2] : -y-1 ≤ -logit i)
    rw [reflect,reflect] at h1
    linarith

def nearSet (M : ℕ) (y : ℝ) := univ.filter fun i : Fin M => |y - logit i| ≤ 1

theorem near_sum (y : ℝ) (n : Fin M → ℕ) (hm : 8 ≤ M) (hn : ∀ i, M ≤ n i) :
    ∑ i ∈ nearSet M y, (size y)^2 * size (logit i) * ‖H (y-logit i)^(n i)‖ ≤
      30000000*Real.sqrt M := by
  let u := Real.sqrt M
  let B := (M:ℝ)*Real.exp (1-|y|)
  have mu : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have pu : 0 < u := Real.sqrt_pos.mpr mu
  have su : u^2 = M := Real.sq_sqrt mu.le
  have sy := spos y
  let S := nearSet M y
  have dist (i) (hi : i ∈ S) : y - 1 ≤ logit i ∧ logit i ≤ y+1 := by
    have h := abs_le.mp (mem_filter.mp hi).2
    constructor <;> linarith
  have sp (i) (hi : i ∈ S) (j) (hj : j ∈ S) : (i.val:ℝ) - j.val ≤ B*|logit i-logit j| :=
    spacing i j (dist i hi) (dist j hj)
  have sm := sample_bound pu (by unfold B; positivity : 0 ≤ B) logit S sp y n
    (fun i => hm.trans (hn i)) (fun i => su.le.trans (Nat.cast_le.mpr (hn i)))
  have close (i) (hi : i ∈ S) : size (logit i) ≤ 2*size y ∧ size y ≤ 2*size (logit i) := by
    have h := (mem_filter.mp hi).2
    have x := abs_sub_abs_le_abs_sub y (logit i)
    have z := abs_sub_abs_le_abs_sub (logit i) y
    rw [abs_sub_comm] at z
    unfold size
    constructor <;> linarith [abs_nonneg (logit i),abs_nonneg y]
  rcases S.eq_empty_or_nonempty with h|h
  · change ∑ i ∈ S, _ ≤ _
    rw [h,sum_empty]; positivity
  obtain ⟨i,hi⟩ := h
  have cube : size y ^3 ≤ 800*u := by
    have g := pow_le_pow_left₀ sy.le (close i hi).2 3
    unfold u; linarith [small_cube i]
  have exp : size y ^3*Real.exp (1-|y|) ≤ 54 := by
    have g := Real.pow_div_factorial_le_exp (size y) sy.le 3
    norm_num [Nat.factorial] at g
    have a := mul_le_mul_of_nonneg_right g (Real.exp_pos (1-|y|)).le
    rw [← Real.exp_add,show size y+(1-|y|) = 1+1 by unfold size; ring,Real.exp_add] at a
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  have eq : B/u = u*Real.exp (1-|y|) := by unfold B; rw [← su]; field_simp
  calc
    _ ≤ ∑ j ∈ S, 2*size y^3 * ‖H (y-logit j)^(n j)‖ := by
      refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_left (close j hj).1 (sq_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left sm (by positivity)).trans ?_
      rw [eq]
      change _ ≤ 30000000*u
      linarith [mul_le_mul_of_nonneg_right exp pu.le]

#print axioms logit_exp
#print axioms near_sum


/-- Keep two powers to pay for distant ordinates, then charge an
    exponentially small factor for every remaining power. -/
theorem logistic_kernel :
    ∀ᶠ M : ℕ in atTop, ∀ (y : ℝ) (n : Fin M → ℕ), (∀ i, M ≤ n i) →
      ∑ i, size (logit i) * ‖H (y-logit i)^(n i)‖ ≤
        31000000 * Real.sqrt M / (size y)^2 := by
  obtain ⟨r,rp,rt,g⟩ := gap (by norm_num : (0:ℝ)<1)
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 1 rp.le rt
  filter_upwards [eventually_ge_atTop 8,h.eventually (gt_mem_nhds (by positivity : 0 < r^2))]
    with M hm hM y n hn
  have m : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have py := spos y
  have tiny : (M:ℝ)*r^(M-2) ≤ 1 := by
    change (M:ℝ)^1 * r^M < r^2 at hM
    rw [pow_one,show r^M = r^(M-2)*r^2 by rw [← pow_add]; congr 1; omega,← mul_assoc] at hM
    exact (le_of_mul_le_mul_right (hM.le.trans_eq (one_mul _).symm) (by positivity : 0 < r^2))
  rw [le_div_iff₀ (by positivity : 0 < size y ^2),mul_comm,Finset.mul_sum]
  let f (i : Fin M) := (size y)^2 * size (logit i) * ‖H (y-logit i)^(n i)‖
  have split : ∑ i, size y^2 * (size (logit i)*‖H (y-logit i)^(n i)‖) =
      (∑ i ∈ nearSet M y, f i) + ∑ i ∈ univ.filter (fun i : Fin M => ¬ |y-logit i| ≤ 1), f i := by
    rw [nearSet,sum_filter_add_sum_filter_not]; simp [f,mul_assoc]
  rw [split]
  have far (i : Fin M) (hi : ¬ |y-logit i| ≤ 1) :
      f i ≤ 900*Real.sqrt M * r^(M-2) := by
    let z := y-logit i
    let v := size (logit i)
    have vp : 0 < v := spos _
    have zp := spos z
    have h1 : (size y)^2 ≤ (size z)^2*v^2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ py.le (size_sub y (logit i)) 2
    have h2 : ‖H z‖^2 ≤ 9/(size z)^2 := by
      simpa [div_pow,size,show (3:ℝ)^2 = 9 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) (envelope z) 2
    have hr : ‖H z‖^(n i-2) ≤ r^(M-2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (g z (not_le.mp hi).le) _).trans
        (pow_le_pow_of_le_one rp.le rt.le (Nat.sub_le_sub_right (hn i) 2))
    change (size y)^2*v*‖H z^(n i)‖ ≤ _
    rw [norm_pow,show (n i) = 2+(n i-2) by have := hn i; omega,pow_add]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h1 vp.le)
      (mul_le_mul h2 hr (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
    have e : size z^2*v^2*v*(9/size z^2*r^(M-2)) = 9*v^3*r^(M-2) := by field_simp <;> ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by unfold v; linarith [small_cube i]) (by positivity)
  have total : (∑ i ∈ univ.filter (fun i : Fin M => ¬ |y-logit i| ≤ 1), f i) ≤
      900 * Real.sqrt M := by
    let b := 900*Real.sqrt M*r^(M-2)
    refine le_trans (sum_le_sum (g:=fun _ => b) (fun i hi => far i (mem_filter.mp hi).2)) ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by unfold b; positivity)) ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold b
    linarith [mul_le_mul_of_nonneg_left tiny (Real.sqrt_nonneg (M:ℝ))]
  have good : (∑ i ∈ nearSet M y,f i) ≤ 30000000*Real.sqrt M := near_sum y n hm hn
  linarith [Real.sqrt_nonneg (M:ℝ)]

#print axioms logistic_kernel


variable {I : Type}
theorem upper_moments (a : I → ℝ) (m : I → ℝ) (mp : ∀ j, 0 ≤ m j)
    (mass : Summable fun j => m j/(size (a j))^2) {D : ℝ} (dp : 1 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ M : ℕ in atTop, ∀ (n : Fin M → ℕ) (d : Fin M → ℂ),
      (∀ i, M ≤ n i) → (∀ i, ‖d i‖ ≤ D*size (logit i)) →
      (∀ i, ‖d i‖ ≤ 1/M + ∑' j, m j*‖H (a j-logit i)^(n i)‖) →
      (∑ i, ‖d i‖) ≤ B*Real.sqrt M ∧ (∑ i, ‖d i‖^2) ≤ B*Real.sqrt M := by
  let b (j : I) := m j / (size (a j))^2
  let S := ∑' j, b j
  have sp : 0 ≤ S := tsum_nonneg (fun j => div_nonneg (mp _) (sq_nonneg _))
  let P := 100+31000000*S
  have pp : 1 ≤ P := by unfold P; linarith
  refine ⟨D*P,one_le_mul_of_one_le_of_one_le dp pp,?_⟩
  filter_upwards [logistic_kernel,eventually_ge_atTop 8] with M kernel hm n d hn point profile
  have mm : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  let u := Real.sqrt M
  have up : 0 < u := Real.sqrt_pos.mpr mm
  let f (i : Fin M) (j : I) := size (logit i)*(m j*‖H (a j-logit i)^(n i)‖)
  have fn (i j) : 0 ≤ f i j := mul_nonneg (spos _).le (mul_nonneg (mp _) (norm_nonneg _))
  have pay (j) : (∑ i, f i j) ≤ (31000000*u)*b j := by
    have e := mul_le_mul_of_nonneg_left (kernel (a j) n hn) (mp j)
    calc
      _ = m j*∑ i, size (logit i)*‖H (a j-logit i)^(n i)‖ := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        unfold f
        ring
      _ ≤ _ := e.trans_eq (by unfold b u; ring)
  have sm : Summable (fun j => ∑ i, f i j) :=
    Summable.of_nonneg_of_le (fun j => sum_nonneg fun i _ => fn i j) pay (mass.mul_left _)
  have si (i : Fin M) : Summable (f i) :=
    Summable.of_nonneg_of_le (fn i) (fun j => single_le_sum (f:=fun l => f l j)
      (fun l _ => fn l j) (mem_univ i)) sm
  have total : (∑ i, ∑' j, f i j) ≤ 31000000*u*S := by
    rw [← Summable.tsum_finsetSum (s:=univ) (fun i _ => si i)]
    exact (sm.tsum_le_tsum pay (mass.mul_left _)).trans_eq (tsum_mul_left ..)
  have weighted : (∑ i, size (logit i)*‖d i‖) ≤ P*u := by
    calc
      _ ≤ ∑ i, ((100*u)/M + ∑' j, f i j) := by
        apply sum_le_sum
        intro i _
        refine (mul_le_mul_of_nonneg_left (profile i) (spos _).le).trans ?_
        rw [mul_add,← tsum_mul_left]
        apply add_le_add_left
        rw [← mul_div_assoc,mul_one]
        exact div_le_div_of_nonneg_right ((le_self_pow₀ (sone _) (by decide : (3:ℕ) ≠ 0)).trans
          (small_cube i)) mm.le
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ mm.ne']
        unfold P
        linarith
  constructor
  · exact (sum_le_sum (s:=univ) fun i _ => le_mul_of_one_le_left (norm_nonneg (d i)) (sone _)).trans
      (weighted.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by linarith : 0 ≤ P) dp) up.le))
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left weighted (by linarith : 0 ≤ D))
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (point i) (norm_nonneg _)

#print axioms upper_moments
end OrbMoment
end

noncomputable section
namespace OrbMoment
open OrbProfile OrbFree Finset Filter
open scoped Classical
set_option maxHeartbeats 1600000

variable {I : Type}
/-- The distinguished zero is located at a. Other ordinates in s are expressed
relative to a. Their multiplicities need not be bounded. -/
def main (a : ℝ) (m n : ℕ) (t : ℝ) := (m:ℂ)*H (a-t)^n
def residue (a : ℝ) (m : ℕ) (M : ℕ) (d : Fin M → ℂ) (i : Fin M) :=
  d i + main a m (M+i.val) (logit i)

def model (s : Spectrum I) (a : ℝ) (m : ℕ) (M : ℕ) (d : Fin M → ℂ) :=
  ∀ i, ‖residue a m M d i + Z s (M+i.val) (logit i-a)‖ ≤ 1/M

theorem shift_summable (s : Spectrum I) (a : ℝ) :
    Summable (fun j => (s.m j:ℝ)/size (s.γ j+a)^2) := by
  simpa [size,sub_neg_eq_add] using s.summable (-a)

theorem residual_moments (s : Spectrum I) (a : ℝ) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ M : ℕ in atTop, ∀ d : Fin M → ℂ, model s a m M d →
      (∑ i, ‖residue a m M d i‖) ≤ B*Real.sqrt M ∧
      (∑ i, ‖residue a m M d i‖^2) ≤ B*Real.sqrt M := by
  let D := 1+9*s.C*(3+|a|)
  have cp := s.cp
  have dp : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  obtain ⟨B,bp,hb⟩ := upper_moments (fun j => s.γ j+a) (fun j => (s.m j:ℝ))
    (fun _ => by positivity) (shift_summable s a) dp
  refine ⟨B,bp,?_⟩
  filter_upwards [hb,eventually_ge_atTop 2] with M h hm d hd
  have mm : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  let n (i : Fin M) := M+i.val
  have len (i : Fin M) : 2 ≤ n i := by unfold n; omega
  have r (i : Fin M) : ‖residue a m M d i‖ ≤ 1/M + ‖Z s (n i) (logit i-a)‖ := by
    have h := norm_sub_norm_le (residue a m M d i) (-Z s (n i) (logit i-a))
    rw [norm_neg,sub_neg_eq_add] at h
    exact sub_le_iff_le_add.mp (h.trans (hd i))
  refine h n _ (fun i => Nat.le_add_right _ _) ?_ ?_
  · intro i
    have g := major s (len i) zero_le_one (t:=logit i-a) (fun _ => bounded _)
    rw [one_pow,mul_one] at g
    have up : Real.log (3+|logit i-a|) ≤ (3+|a|)*size (logit i) := by
      have l := Real.log_le_sub_one_of_pos (by positivity : 0 < 3+|logit i-a|)
      unfold size
      nlinarith [abs_sub (logit i) a,abs_nonneg (logit i),mul_nonneg (abs_nonneg a) (abs_nonneg (logit i))]
    refine (r i).trans ?_
    unfold D
    linarith [mul_le_mul_of_nonneg_left up cp.le,div_le_self zero_le_one mm,sone (logit i)]
  · intro i
    let t := logit i-a
    let f (j : I) := (s.m j:ℂ)*H (s.γ j - t)^(n i)
    have majorant (j : I) : ‖f j‖ ≤ 9*((s.m j:ℝ)/(1+|s.γ j-t|)^2) := by
      unfold f
      rw [norm_mul,Complex.norm_natCast,norm_pow]
      have q := (pow_le_pow_of_le_one (norm_nonneg _) (bounded (s.γ j-t)) (len i)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (envelope _) 2)
      rw [div_pow] at q
      exact (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (s.m j))).trans_eq (by ring)
    have sf := Summable.of_nonneg_of_le (fun j => norm_nonneg (f j)) majorant
      ((s.summable t).mul_left 9)
    refine (r i).trans (add_le_add_right ((norm_tsum_le_tsum_norm sf).trans_eq ?_) _)
    apply tsum_congr
    intro j
    unfold f t
    rw [norm_mul,Complex.norm_natCast,show s.γ j-(logit i-a) = s.γ j+a-logit i by ring]

theorem moments (s : Spectrum I) (a : ℝ) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ M : ℕ in atTop, ∀ d : Fin M → ℂ, model s a m M d →
      (∑ i, ‖d i‖) ≤ B*Real.sqrt M ∧ (∑ i, ‖d i‖^2) ≤ B*Real.sqrt M := by
  obtain ⟨C,cp,hc⟩ := residual_moments s a m
  let K := (31000000:ℝ)
  have kp : 0 < K := by unfold K; norm_num
  refine ⟨2*C+2*((m:ℝ)+m^2)*K,by nlinarith [mul_nonneg (by positivity : 0 ≤ (m:ℝ)+m^2) kp.le],?_⟩
  filter_upwards [hc,logistic_kernel] with M h Hk d hd
  let v (i : Fin M) := ‖H (a-logit i)^(M+i.val)‖
  let e := residue a m M d
  obtain ⟨h1,h2⟩ := h d hd
  have sv : ∑ i, v i ≤ K*Real.sqrt M := by
    have g := Hk a (fun i => M+i.val) (fun i => Nat.le_add_right _ _)
    exact (sum_le_sum (s:=univ) (fun i _ => le_mul_of_one_le_left (by unfold v; positivity : 0 ≤ v i) (sone (logit i)))).trans (g.trans (div_le_self (by positivity) (one_le_pow₀ (sone a))))
  have b (i : Fin M) : ‖d i‖ ≤ ‖e i‖+m*v i := by
    have g := norm_sub_le (e i) (main a m (M+i.val) (logit i))
    rw [show e i - main a m (M+i.val) (logit i) = d i by unfold e residue; abel,main,
      norm_mul,Complex.norm_natCast] at g
    exact g
  have b' (i : Fin M) : ‖d i‖^2 ≤ 2*‖e i‖^2 + (2*(m:ℝ)^2)*v i := by
    have p : 0 ≤ v i := norm_nonneg _
    have q : v i ≤ 1 := by unfold v; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (bounded _)
    have j := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right p q) (sq_nonneg (m:ℝ))
    nlinarith [sq_nonneg (‖e i‖-m*v i),pow_le_pow_left₀ (norm_nonneg _) (b i) 2]
  change (∑ i, ‖e i‖) ≤ _ at h1
  change (∑ i, ‖e i‖^2) ≤ _ at h2
  constructor
  · refine (sum_le_sum (s:=univ) fun i _ => b i).trans ?_
    rw [sum_add_distrib,← mul_sum]
    have g := mul_le_mul_of_nonneg_left sv (Nat.cast_nonneg m)
    nlinarith [show 0 ≤ C*Real.sqrt M by exact mul_nonneg (by linarith) (Real.sqrt_nonneg _),
      show 0 ≤ (m:ℝ)*K*Real.sqrt M by positivity,show 0 ≤ (m:ℝ)^2*K*Real.sqrt M by positivity]
  · refine (sum_le_sum (s:=univ) fun i _ => b' i).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    linarith [mul_le_mul_of_nonneg_left sv (sq_nonneg (m:ℝ)),
      show 0 ≤ (m:ℝ)*K*Real.sqrt M by positivity]

#print axioms moments


/-- A fixed zero supplies the lower estimate without a prior sample-count
hypothesis. The profile error 1/M is absolute and uniform in the block. -/
theorem signal (s : Spectrum I) (a : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ M : ℕ in atTop, ∀ d : Fin M → ℂ, model s a m M d →
    ∀ i : Fin M, |logit i-a| ≤ 1/Real.sqrt M → Real.exp (-1)/2 ≤ ‖d i‖ := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (isolated s 1)
  have A := s.pos
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 4,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((1/s.α)^2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/Real.exp (-1)))]
    with M hM h4 big large d hd i hi
  let n := M+i.val
  have hg : (M:ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_add_right _ _)
  have hv : (n:ℝ) ≤ 2*M := by exact_mod_cast (by unfold n; omega : n ≤ 2*M)
  have hp : (4:ℝ) ≤ M := by exact_mod_cast h4
  have h : 0 < (M:ℝ) := by linarith
  have root := Real.sqrt_pos.mpr h
  have root' := Real.sqrt_pos.mpr (h.trans_le hg)
  have hq := Real.sq_sqrt h.le
  have hq' := Real.sq_sqrt (h.trans_le hg).le
  have small : 1/Real.sqrt M ≤ s.α := by
    have g : 1/s.α ≤ Real.sqrt M := by nlinarith
    rw [div_le_iff₀ root]
    linarith [(div_le_iff₀ A).mp g]
  have z := hL n (hM.trans (Nat.le_add_right _ _)) _ (hi.trans small)
  rw [pow_one] at z
  have z' := z.trans (one_div_le_one_div_of_le h hg)
  have h2 : |logit i-a| ≤ 2/Real.sqrt n := by
    exact hi.trans ((div_le_div_iff₀ root root').mpr (by nlinarith))
  have low := plateau (by linarith : (1:ℝ) ≤ n) (by linarith : (2:ℝ)^2 ≤ n) h2
  rw [show -((2:ℝ)^2)/4 = -1 by norm_num,neg_sub] at low
  have lower : Real.exp (-1) ≤ ‖main a m n (logit i)‖ := by
    rw [main,norm_mul,Complex.norm_natCast]
    exact low.trans (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hm))
  have high : ‖residue a m M d i‖ ≤ 1/M + 1/M := by
    have g := norm_sub_norm_le (residue a m M d i) (-Z s n (logit i-a))
    rw [norm_neg,sub_neg_eq_add] at g
    exact (sub_le_iff_le_add.mp (g.trans (hd i))).trans (add_le_add_right z' _)
  have sum := norm_sub_le (residue a m M d i) (d i)
  rw [show residue a m M d i - d i = main a m n (logit i) by unfold residue n; abel] at sum
  have tiny : 1/(M:ℝ) ≤ Real.exp (-1)/4 := by
    rw [div_le_div_iff₀ h (by norm_num : (0:ℝ)<4)]
    linarith [(div_le_iff₀ (Real.exp_pos _)).mp large]
  linarith

theorem uniform_free (s : Spectrum I) (a : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ M : ℕ in atTop, ∀ d : Fin M → ℂ, model s a m M d →
      ∀ K : ℕ, c * rate M K ≤ Q logit d K ∧ Q logit d K ≤ C * rate M K := by
  obtain ⟨A,hA,mom⟩ := moments s a m
  let B := max A (max (2/weight a) (2/Real.exp (-1)))
  have bw : A ≤ B := le_max_left _ _
  have hb := hA.trans bw
  have wp : 0 < weight a := by unfold weight; positivity
  have ep := Real.exp_pos (-1)
  have w : 2 ≤ B*weight a := (div_le_iff₀ wp).mp ((le_max_left _ _).trans (le_max_right _ _))
  have q : 2 ≤ B*Real.exp (-1) := (div_le_iff₀ ep).mp ((le_max_right _ _).trans (le_max_right _ _))
  have bp : 0 < B := one_pos.trans_le hb
  refine ⟨(8*(B^2)^3*(1+charge (|a|+1)))⁻¹,6*((B^2)^2+B^2),
    by unfold charge; positivity,by positivity,?_⟩
  filter_upwards [mom,signal s a m hm,eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((2*B)^2))]
    with M h g pm big d hd K
  have late : 2 ≤ Real.sqrt M / B := by
    rw [le_div_iff₀ bp]; nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) M),Real.sqrt_nonneg (M:ℝ)]
  have z := mul_le_mul_of_nonneg_right bw (Real.sqrt_nonneg (M:ℝ))
  obtain ⟨p,r⟩ := h d hd
  rw [inv_mul_eq_div]
  refine logistic_block pm hb late w (p.trans z) (r.trans z) ?_ K
  intro i hi
  linarith [mul_le_mul_of_nonneg_left (g d hd i hi) bp.le]
#print axioms signal
#print axioms uniform_free
end OrbMoment
end

noncomputable section
namespace OrbMoment
open OrbProfile Finset Filter
open scoped Classical
set_option maxHeartbeats 1800000
variable {M : ℕ} {I : Type}

/-- Reserve two powers to convert the decay in a bin around a to a
    summable weight on *all* ordinates as measured at a. -/
theorem one_mode {u B : ℝ} (hu : 0 < u) (hb : 0 ≤ B) (t : Fin M → ℝ)
    (S : Finset (Fin M)) (spacing : ∀ i ∈ S, ∀ j ∈ S, (i.val:ℝ) - j.val ≤ B*|t i - t j|)
    (a : ℝ) (ha : ∀ i ∈ S, |t i-a| ≤ 1) (n : Fin M → ℕ)
    (hn : ∀ i, 10 ≤ n i) (hm : ∀ i, u^2 ≤ (n i:ℝ)-2) (y : ℝ) :
    (∑ i ∈ S, ‖H (y-t i)^(n i)‖) ≤ 589824*(1+B/u)/size (y-a)^2 := by
  have g := sample_bound hu hb t S spacing y (fun i => n i - 2)
    (fun i => by have := hn i; omega)
    (fun i => by rw [Nat.cast_sub (by have := hn i; omega : 2 ≤ n i),Nat.cast_ofNat]; exact hm i)
  have w := spos (y-a)
  calc
    _ ≤ ∑ i ∈ S, (36/size (y-a)^2) * ‖H (y-t i)^(n i - 2)‖ := by
      refine sum_le_sum fun i hi => ?_
      have le : size (y-a) ≤ 2 * size (y-t i) := by
        have h := abs_add_le (y-t i) (t i-a)
        rw [sub_add_sub_cancel] at h
        unfold size
        linarith [ha i hi,abs_nonneg (y-t i)]
      have h : ‖H (y-t i)‖ ≤ 6/size (y-a) := by
        refine (envelope _).trans ?_
        rw [div_le_div_iff₀ (by positivity) w]
        unfold size at le ⊢
        linarith
      conv_lhs => rw [show (n i) = 2+(n i-2) by have := hn i; omega,pow_add,norm_mul,norm_pow]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [div_pow,show (6:ℝ)^2 = 36 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left g (by positivity)).trans_eq (by ring)

theorem bin_sum (s : Spectrum I) {u B : ℝ} (hu : 0 < u) (hb : 0 ≤ B) (t : Fin M → ℝ)
    (S : Finset (Fin M)) (spacing : ∀ i ∈ S, ∀ j ∈ S, (i.val:ℝ) - j.val ≤ B*|t i - t j|)
    (a : ℝ) (ha : ∀ i ∈ S, |t i-a| ≤ 1) (n : Fin M → ℕ)
    (hn : ∀ i, 10 ≤ n i) (hm : ∀ i, u^2 ≤ (n i:ℝ)-2) :
    ∑ i ∈ S, ‖Z s (n i) (t i)‖ ≤
      589824*(1+B/u)*(s.C*Real.log (3+|a|)) := by
  let F (i : Fin M) (j : I) := (s.m j:ℂ)*H (s.γ j-t i)^(n i)
  let f (i : Fin M) (j : I) := ‖F i j‖
  let K := 589824*(1+B/u)
  have kp : 0 ≤ K := by unfold K; positivity
  have bound (j) : ∑ i ∈ S, f i j ≤ K*((s.m j:ℝ)/size (s.γ j-a)^2) := by
    calc
      _ = (s.m j:ℝ)*∑ i ∈ S, ‖H (s.γ j-t i)^(n i)‖ := by
        simp only [mul_sum,f,F,norm_mul,Complex.norm_natCast]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (one_mode hu hb t S spacing a ha n hn hm (s.γ j))
        (Nat.cast_nonneg _)).trans_eq (by unfold K; ring)
  have sm : Summable (fun j => ∑ i ∈ S, f i j) :=
    Summable.of_nonneg_of_le (fun j => sum_nonneg fun _ _ => norm_nonneg _) bound
      ((s.summable a).mul_left K)
  have each (i) (hi : i ∈ S) : Summable (f i) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j =>
      single_le_sum (f:=fun i => f i j) (fun _ _ => norm_nonneg _) hi) sm
  calc
    _ ≤ ∑ i ∈ S, ∑' j, f i j := sum_le_sum fun i hi => norm_tsum_le_tsum_norm (each i hi)
    _ ≤ _ := by
      rw [← Summable.tsum_finsetSum each]
      refine (sm.tsum_le_tsum bound ((s.summable a).mul_left K)).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (s.weight a) kp

theorem bin_readings (s : Spectrum I) {u B : ℝ} (hu : 0 < u) (hb : 0 ≤ B) (t : Fin M → ℝ)
    (S : Finset (Fin M)) (spacing : ∀ i ∈ S, ∀ j ∈ S, (i.val:ℝ) - j.val ≤ B*|t i - t j|)
    (a : ℝ) (ha : ∀ i ∈ S, |t i-a| ≤ 1) (n : Fin M → ℕ)
    (hn : ∀ i, 10 ≤ n i) (hm : ∀ i, u^2 ≤ (n i:ℝ)-2)
    (d : Fin M → ℂ) (hd : ∀ i ∈ S,
      ‖d i - (central (n i) (t i) + Z s (n i) (t i))‖ ≤ 1/M) :
    ∑ i ∈ S, ‖d i‖ ≤ 1 + 589824*(1+B/u)*(1+s.C*Real.log (3+|a|)) := by
  have err : ∑ _i ∈ S, (1:ℝ)/M ≤ 1 := by
    rw [sum_const,nsmul_eq_mul,mul_one_div]
    rcases eq_or_ne M 0 with h|h
    · simp [h]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < M),one_mul]
    exact_mod_cast card_le_univ S |>.trans_eq (Fintype.card_fin _)
  have central_sum : ∑ i ∈ S, ‖central (n i) (t i)‖ ≤ 589824*(1+B/u) := by
    refine le_trans ?_ ((one_mode hu hb t S spacing a ha n hn hm 0).trans
      (div_le_self (by positivity) (one_le_pow₀ (sone _))))
    apply sum_le_sum
    intro i _
    rw [central,norm_mul,zero_sub]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  calc
    _ ≤ ∑ i ∈ S, ((1:ℝ)/M + (‖central (n i) (t i)‖+‖Z s (n i) (t i)‖)) := by
      refine sum_le_sum fun i hi => ?_
      linarith [hd i hi,norm_sub_norm_le (d i) (central (n i) (t i)+Z s (n i) (t i)),
        norm_add_le (central (n i) (t i)) (Z s (n i) (t i))]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib]
      linarith [bin_sum s hu hb t S spacing a ha n hn hm]

#print axioms one_mode
#print axioms bin_sum
#print axioms bin_readings
end OrbMoment
end

noncomputable section
namespace OrbMoment
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι]

/-- A weighted quadratic test on ideal transformed readings tolerates
    independent perturbations of the two orientations. -/
theorem support_from_moment (p m v : ι → ℂ) (w e : ι → ℝ) {R : ℝ}
    (hw : ∀ i, 0 ≤ w i) (size : ∀ i, ‖v i‖ ≤ 2)
    (plus : ∀ i, ‖w i • v i-p i‖ ≤ e i)
    (minus : ∀ i, ‖-(w i • v i)-m i‖ ≤ e i)
    (moment : ∀ f : StrongDual ℝ ℂ,
      2*(R+∑ i, e i)*‖f‖^2 ≤ ∑ i, w i*(f (v i))^2)
    (f : StrongDual ℝ ℂ) :
    ‖f‖*R ≤ ∑ i : ι ⊕ ι, max 0 (f (Sum.elim p m i)) := by
  by_cases h : f = 0
  · simp [h]
  have fp := norm_pos_iff.mpr h
  have price (i : ι) : w i*|f (v i)| ≤ max 0 (f (p i)) + max 0 (f (m i)) + ‖f‖*e i := by
    have hp := (le_abs_self _).trans ((f.le_opNorm (w i • v i - p i)).trans
      (mul_le_mul_of_nonneg_left (plus i) fp.le))
    have hm := (le_abs_self _).trans ((f.le_opNorm (-(w i • v i)-m i)).trans
      (mul_le_mul_of_nonneg_left (minus i) fp.le))
    rw [map_sub,map_smul,smul_eq_mul] at hp
    rw [map_sub,map_neg,map_smul,smul_eq_mul] at hm
    rcases le_total 0 (f (v i)) with a|a
    · rw [abs_of_nonneg a]; linarith [le_max_right 0 (f (p i)),le_max_left 0 (f (m i))]
    · rw [abs_of_nonpos a]; linarith [le_max_right 0 (f (m i)),le_max_left 0 (f (p i))]
  have small (i : ι) : w i*(f (v i))^2 ≤ (2*‖f‖)*(w i*|f (v i)|) := by
    have a : |f (v i)| ≤ ‖f‖*2 := (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (size i) fp.le)
    have q := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a (abs_nonneg (f (v i)))) (hw i)
    rw [← sq,sq_abs] at q
    linarith
  have big := (moment f).trans (sum_le_sum (s:=univ) fun i _ => small i)
  rw [← mul_sum] at big
  have claim : (R+∑ i,e i)*‖f‖ ≤ ∑ i, w i*|f (v i)| := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*‖f‖)
    linarith
  have total := claim.trans (sum_le_sum (s:=univ) fun i _ => price i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at total
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  linarith

#print axioms support_from_moment
end OrbMoment
end


