import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous phase selection on a finite cylinder

Test the real parts of all short Fourier sums on a finite set of samples.
One sample works for all coordinates at once. The two factors of the
weight have lengths m and 2m so every short frequency has m^2 witnesses
in the product. No lattice transference theorem enters the estimate.
-/

noncomputable section
open Finset
open scoped ComplexConjugate Classical
namespace FieldTarget.AxisFejer

def turn (x : ℝ) : ℂ := Complex.exp (x * (2 * (Real.pi : ℂ) * Complex.I))

@[simp] lemma turn_zero : turn 0 = 1 := by simp [turn]

theorem turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  simp [turn, add_mul, Complex.exp_add]

lemma turn_neg (x : ℝ) : turn (-x) = conj (turn x) := by
  rw [turn, turn, ← Complex.exp_conj]
  simp [mul_assoc]
  rw [show conj (2:ℂ) = 2 by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]]

theorem turn_int (a : ℤ) : turn a = 1 := by
  simp [turn]

theorem turn_one {x : ℝ} (e : turn x = 1) : ∃ a : ℤ, x = a := by
  obtain ⟨a, ha⟩ := Complex.exp_eq_one_iff.mp e
  have g : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact ⟨a, by exact_mod_cast mul_right_cancel₀ g ha⟩

theorem turn_norm (x : ℝ) : ‖turn x‖ = 1 := by
  rw [show turn x = Complex.exp ((↑(x * (2*Real.pi)) : ℂ) * Complex.I) by
    simp [turn, mul_assoc]]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Distance from the nearest integer on a full turn. -/
theorem chord (x : ℝ) : 4 * |x - round x| ≤ ‖turn x - 1‖ := by
  let t := x - round x
  have e : turn x = turn t := by
    conv => lhs; rw [show x = t + round x from (sub_add_cancel _ _).symm,
      turn_add, turn_int, mul_one]
  have v : |Real.pi * t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    simpa only [t, mul_one_div] using mul_le_mul_of_nonneg_left (abs_sub_round x) Real.pi_pos.le
  have j := Real.mul_abs_le_abs_sin v
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at j
  rw [e, show turn t = Complex.exp (Complex.I * ↑(2 * (Real.pi * t))) by
    unfold turn; push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ two_ne_zero,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change 4 * |t| ≤ _
  linarith only [j]

def kernel (n : ℕ) (x : ℝ) : ℝ := ‖∑ i ∈ range n, turn x ^ i‖ ^ 2

lemma kernel_nonneg (n : ℕ) (x : ℝ) : 0 ≤ kernel n x := sq_nonneg _

theorem cap (n : ℕ) (x : ℝ) : kernel n x * ‖turn x - 1‖ ^ 2 ≤ 4 := by
  rw [kernel, ← mul_pow, ← norm_mul, geom_sum_mul]
  have h := norm_sub_le (turn x ^ n) 1
  rw [norm_one, norm_pow, turn_norm, one_pow] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)

private lemma expand (n : ℕ) (x : ℝ) :
    (kernel n x : ℂ) =
      ∑ a ∈ range n, ∑ b ∈ range n, turn (((a:ℝ) - b) * x) := by
  rw [kernel, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have power (k : ℕ) : turn ((k:ℝ)*x) = turn x ^ k := by
    simp [turn, mul_assoc, Complex.exp_nat_mul]
  rw [sub_mul, sub_eq_add_neg, turn_add, turn_neg, power, power]

variable {C I : Type} [Fintype C] [Fintype I]

def reading (f x : C → ℝ) : ℝ := (∑ c, (f c : ℂ) * turn (x c)).re

lemma plain (f : C → ℝ) : reading f (fun _ => 0) = ∑ c, f c := by
  simp [reading, Complex.re_sum]

private theorem split (f t x : C → ℝ) (n : ℕ) :
    reading (fun c => f c * kernel n (t c)) x =
      ∑ a ∈ range n, ∑ b ∈ range n, reading f
        (fun c => x c + ((a:ℝ) - b) * t c) := by
  unfold reading
  simp only [Complex.ofReal_mul, expand, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [turn_add]
  congr 1
  ring

def weight (m : ℕ) (x : ℝ) := kernel m x * kernel (2*m) x

private def pair (a b u v : ℕ) : ℤ := (a:ℤ) - b + u - v

private theorem double (f t x : C → ℝ) (m : ℕ) :
    reading (fun c => f c * weight m (t c)) x =
      ∑ a ∈ range m, ∑ b ∈ range m, ∑ u ∈ range (2*m), ∑ v ∈ range (2*m),
        reading f (fun c => x c + (pair a b u v : ℝ) * t c) := by
  simp only [weight, mul_comm (kernel m _) (kernel (2*m) _), ← mul_assoc]
  rw [split]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [split]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  congr 1
  funext c
  unfold pair
  push_cast
  ring

private lemma bounded {a b u v m : ℕ} (ha : a ∈ range m) (hb : b ∈ range m)
    (hu : u ∈ range (2*m)) (hv : v ∈ range (2*m)) : |pair a b u v| ≤ 3 * (m:ℤ) := by
  simp only [mem_range] at *
  unfold pair
  rw [abs_le]
  omega

private lemma shift_sum {m a : ℕ} (ha : a ∈ range m)
    (f : ℕ → ℝ) (hf : ∀ i ∈ range (2*m), 0 ≤ f i) :
    ∑ k ∈ range m, f (k+a) ≤ ∑ i ∈ range (2*m), f i := by
  refine sum_le_sum_of_injOn (fun k => k+a) (fun i _ j _ e => Nat.add_right_cancel e)
    ?_ (fun _ _ => le_rfl) (fun i hi _ => hf i hi)
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  simp only [mem_range] at *
  omega

/-- For each pair a,b, keep the subrectangle (u+b,v+a) in the second factor.
These terms have frequency u-v. All omitted terms have nonnegative readings. -/
theorem gain {m : ℕ} (f t : C → ℝ)
    (pos : ∀ k : ℤ, |k| ≤ 3*(m:ℤ) → 0 ≤ reading f (fun c => (k:ℝ) * t c)) :
    (m:ℝ)^2 * (∑ c, f c * kernel m (t c)) ≤ ∑ c, f c * weight m (t c) := by
  rw [← plain, ← plain (fun c => f c * weight m (t c)), double, split]
  simp only [zero_add]
  let S := ∑ u ∈ range m, ∑ v ∈ range m, reading f (fun c => ((u:ℝ)-v) * t c)
  rw [show (m:ℝ)^2 * S = ∑ _ ∈ range m, ∑ _ ∈ range m, S by simp; ring]
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  let F (u v : ℕ) := reading f (fun c => (pair a b u v : ℝ) * t c)
  have nn (u) (hu : u ∈ range (2*m)) (v) (hv : v ∈ range (2*m)) : 0 ≤ F u v :=
    pos _ (bounded ha hb hu hv)
  refine le_trans ?_ (shift_sum hb (fun u => ∑ v ∈ range (2*m), F u v)
    (fun u hu => sum_nonneg (nn u hu)))
  refine sum_le_sum fun u hu => ?_
  have hu' : u+b ∈ range (2*m) := by simp only [mem_range] at *; omega
  refine le_trans ?_ (shift_sum ha (F (u+b)) (nn _ hu'))
  refine sum_le_sum fun v _ => le_of_eq ?_
  unfold F pair
  push_cast
  congr 1
  funext c
  ring

def mode (t : I → C → ℝ) (k : I → ℤ) (c : C) : ℝ := ∑ i, (k i : ℝ) * t i c

def table (m : ℕ) (t : I → C → ℝ) (s : Finset I) (c : C) : ℝ :=
  ∏ i ∈ s, weight m (t i c)

omit [Fintype C] [Fintype I] in
theorem table_nonneg (m : ℕ) (t : I → C → ℝ) (s : Finset I) (c : C) :
    0 ≤ table m t s c :=
  prod_nonneg (fun _ _ => mul_nonneg (kernel_nonneg _ _) (kernel_nonneg _ _))

omit [Fintype C] in
private lemma bump (t : I → C → ℝ) (k : I → ℤ) (i : I) (z : ℤ) :
    mode t (k + Pi.single i z) = fun c => mode t k c + (z:ℝ) * t i c := by
  funext c
  simp [mode, Pi.single_apply, add_mul, sum_add_distrib, ite_mul]

variable {m : ℕ} {t : I → C → ℝ}

/-- The short modes have nonnegative real parts on the sample set. -/
def Positive (m : ℕ) (t : I → C → ℝ) : Prop :=
  ∀ k : I → ℤ, (∀ i, |k i| ≤ 3*(m:ℤ)) →
    0 ≤ reading (fun _ => 1) (mode t k)

private lemma first {n : ℕ} (hn : 0 < n) {f : ℕ → ℝ} (hf : ∀ i ∈ range n, 0 ≤ f i) :
    f 0 ≤ ∑ i ∈ range n, f i :=
  single_le_sum hf (mem_range.mpr hn)

theorem layers (pos : Positive m t) (hm : 0 < m)
    (s : Finset I) (k : I → ℤ) (hk : ∀ i, |k i| ≤ 3*(m:ℤ)) (hz : ∀ i ∈ s, k i = 0) :
    0 ≤ reading (table m t s) (mode t k) ∧
      reading (fun _ => 1) (mode t k) ≤ reading (table m t s) (mode t k) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [show table m t ∅ = fun _ => 1 by funext c; simp [table]]
    exact ⟨pos k hk, le_rfl⟩
  | @insert i s hi ih =>
    have eq : table m t (insert i s) = fun c => table m t s c * weight m (t i c) := by
      funext c
      rw [table, prod_insert hi, mul_comm]
      rfl
    rw [eq, double]
    have nn (a) (ha : a ∈ range m) (b) (hb : b ∈ range m)
        (u) (hu : u ∈ range (2*m)) (v) (hv : v ∈ range (2*m)) :
        0 ≤ reading (table m t s) (fun c => mode t k c + (pair a b u v:ℝ) * t i c) := by
      rw [← bump]
      refine (ih _ (fun j => ?_) (fun j hj => ?_)).1
      · by_cases h : j = i
        · subst j
          simpa [hz i (mem_insert_self ..)] using bounded ha hb hu hv
        · simpa [Pi.single_apply, h] using hk j
      · have h : j ≠ i := by rintro rfl; contradiction
        simp [h, hz j (mem_insert_of_mem hj)]
    have one := ih k hk (fun j h => hz j (mem_insert_of_mem h))
    refine (fun h => And.intro ((pos k hk).trans h) h) ?_
    have h₀ : 0 ∈ range m := mem_range.mpr hm
    have h₂ : 0 < 2*m := by omega
    have h₁ := mem_range.mpr h₂
    refine le_trans ?_ (first hm (fun a ha => sum_nonneg fun b hb =>
      sum_nonneg fun u hu => sum_nonneg (nn a ha b hb u hu)))
    refine le_trans ?_ (first hm (fun b hb =>
      sum_nonneg fun u hu => sum_nonneg (nn 0 h₀ b hb u hu)))
    refine le_trans ?_ (first h₂ (fun u hu => sum_nonneg (nn 0 h₀ 0 h₀ u hu)))
    refine le_trans ?_ (first h₂ (nn 0 h₀ 0 h₀ 0 h₁))
    simpa [pair] using one.2

omit [Fintype C] in
private theorem zero_mode (t : I → C → ℝ) : mode t 0 = fun _ => 0 := by
  funext c
  simp [mode]

theorem total (pos : Positive m t) (hm : 0 < m) :
    (Fintype.card C : ℝ) ≤ ∑ c, table m t univ c := by
  have h := (layers pos hm univ 0 (by simp) (by simp)).2
  rw [zero_mode, plain, plain] at h
  simpa using h

def loss (t : I → C → ℝ) (c : C) : ℝ := ∑ i, ‖turn (t i c) - 1‖ ^ 2

private theorem coordinate (pos : Positive m t) (hm : 0 < m) (i : I) :
    (m:ℝ)^2 * (∑ c, table m t univ c * ‖turn (t i c) - 1‖ ^ 2) ≤
      4 * ∑ c, table m t univ c := by
  let s := (univ : Finset I).erase i
  let f := table m t s
  have eq (c) : table m t univ c = f c * weight m (t i c) :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  have nn (k : ℤ) (hk : |k| ≤ 3*(m:ℤ)) :
      0 ≤ reading f (fun c => (k:ℝ) * t i c) := by
    have h := layers pos hm s (Pi.single i k) (by
      intro j
      by_cases hj : j = i
      · simpa [hj] using hk
      · simp [hj]) (by
      intro j hj
      simp [(mem_erase.mp hj).1])
    have h' := bump t 0 i k
    simp only [zero_add, zero_mode] at h'
    rw [← h']
    exact h.1
  have g := gain f (t i) nn
  simp_rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_left_comm (4:ℝ)]
  gcongr
  rw [Finset.mul_sum]
  refine sum_le_sum fun c _ => ?_
  have h := mul_le_mul_of_nonneg_left (cap (2*m) (t i c))
    (mul_nonneg (table_nonneg m t s c) (kernel_nonneg m (t i c)))
  unfold f weight
  linarith only [h]

/-- A single sample controls the sum of squared chord lengths. -/
theorem select [Nonempty C] (pos : Positive m t) (hm : 0 < m) :
    ∃ c, (m:ℝ)^2 * loss t c ≤ 4 * Fintype.card I := by
  have hp : 0 < ∑ c, table m t univ c :=
    lt_of_lt_of_le (by exact_mod_cast Fintype.card_pos) (total pos hm)
  have hi := sum_le_sum (s := univ) (fun i _ => coordinate pos hm i)
  rw [← Finset.mul_sum, sum_comm] at hi
  simp only [← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul] at hi
  have hh : ∑ c, table m t univ c * ((m:ℝ)^2 * loss t c) ≤
      ∑ c, table m t univ c * (4 * Fintype.card I) := by
    simp_rw [mul_left_comm (table m t univ _) ((m:ℝ)^2), ← Finset.mul_sum,
      ← Finset.sum_mul]
    unfold loss
    linarith only [hi]
  by_contra! h
  obtain ⟨b,pb⟩ : ∃ b, 0 < table m t univ b := by
    by_contra! bad
    exact hp.not_ge (sum_nonpos (fun c _ => bad c))
  have hb := mem_univ b
  apply hh.not_gt
  refine sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (h c).le
    (table_nonneg _ _ _ _)) ⟨b,hb,mul_lt_mul_of_pos_left (h b) pb⟩

/-- A height budget and a dimension bound suffice for simultaneous rounding. -/
theorem rounding [Nonempty C] (pos : Positive m t) (hm : 0 < m) {R : ℝ}
    (hr : 0 ≤ R) (size : (Fintype.card I:ℝ) ≤ (2 * m * R)^2) :
    ∃ c, ∀ i, ∃ a : ℤ, |t i c - a| ≤ R := by
  obtain ⟨c,hc⟩ := select pos hm
  refine ⟨c, fun i => ⟨round (t i c), ?_⟩⟩
  have x : ‖turn (t i c) - 1‖^2 ≤ loss t c :=
    single_le_sum (f := fun j => ‖turn (t j c) - 1‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  have y := (pow_le_pow_left₀ (by positivity) (chord (t i c)) 2).trans x
  have z := (mul_le_mul_of_nonneg_left y (sq_nonneg (m:ℝ))).trans hc
  apply (sq_le_sq₀ (abs_nonneg _) hr).mp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16 * (m:ℝ)^2)
  linarith only [z,size]

end FieldTarget.AxisFejer

#print axioms FieldTarget.AxisFejer.chord
#print axioms FieldTarget.AxisFejer.cap
#print axioms FieldTarget.AxisFejer.gain
#print axioms FieldTarget.AxisFejer.layers
#print axioms FieldTarget.AxisFejer.total
#print axioms FieldTarget.AxisFejer.select
#print axioms FieldTarget.AxisFejer.rounding
