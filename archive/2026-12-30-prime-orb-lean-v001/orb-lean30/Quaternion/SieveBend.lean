import Sieve
import Mean
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset OrbSieve30
noncomputable section
namespace OrbBend30

/-- The unnormalized contribution U(Y) in Rows.tex, evaluated at Y/p. -/
def tent (u : ℝ) := max 0 (min (u - 15/16) (1 - 15/16*u))
def slope (u : ℝ) : ℝ :=
  if u < 15/16 then 0 else if u < 1 then 1 else if u < 16/15 then -(15/16) else 0

theorem slope_bound (u : ℝ) : |slope u| ≤ 1 := by
  unfold slope
  split_ifs <;> norm_num

theorem lip {u v : ℝ} (huv : u ≤ v) : |tent v - tent u| ≤ v-u := by
  unfold tent
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simpa using sub_nonneg.mpr huv
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_) <;>
      rw [abs_le] <;> constructor <;> linarith

theorem exact_piece {u v : ℝ} (huv : u ≤ v)
    (ha : ¬(u ≤ 15/16 ∧ 15/16 ≤ v)) (hb : ¬(u ≤ 1 ∧ 1 ≤ v))
    (hc : ¬(u ≤ 16/15 ∧ 16/15 ≤ v)) :
    tent v - tent u = slope u * (v-u) := by
  by_cases h : u < 15/16
  · have hv : v < 15/16 := lt_of_not_ge (fun t => ha ⟨h.le,t⟩)
    have he (x : ℝ) (hx : x < 15/16) : tent x = 0 := by
      unfold tent; rw [max_eq_left (le_trans (min_le_left _ _) (by linarith))]
    simp [he v hv,he u h,slope,h]
  by_cases h' : u < 1
  · have hv : v < 1 := lt_of_not_ge (fun t => hb ⟨h'.le,t⟩)
    have he (x : ℝ) (hl : 15/16 ≤ x) (hr : x ≤ 1) : tent x = x-15/16 := by
      unfold tent; rw [min_eq_left (by linarith),max_eq_right (by linarith)]
    rw [he v (by linarith) hv.le,he u (by linarith) h'.le]
    simp [slope,h,h']
  by_cases h'' : u < 16/15
  · have hv : v < 16/15 := lt_of_not_ge (fun t => hc ⟨h''.le,t⟩)
    have he (x : ℝ) (hl : 1 ≤ x) (hr : x ≤ 16/15) : tent x = 1-15/16*x := by
      unfold tent; rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    rw [he v (by linarith) hv.le,he u (by linarith) h''.le]
    simp [slope,h,h',h'']; ring
  · have he (x : ℝ) (hr : 16/15 ≤ x) : tent x = 0 := by
      unfold tent; rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
    rw [he v (by linarith),he u (by linarith)]
    simp [slope,h,h',h'']

def U (s : Finset ℕ) (Y : ℝ) := ∑ p ∈ s, Real.log p * tent (Y / p)
def B (s : Finset ℕ) (X : ℝ) := ∑ p ∈ s, Real.log p * (slope (X / p) / p)
def edge (X Y p : ℝ) := (X/p ≤ 15/16 ∧ 15/16 ≤ Y/p) ∨
    (X/p ≤ 1 ∧ 1 ≤ Y/p) ∨ (X/p ≤ 16/15 ∧ 16/15 ≤ Y/p)

open scoped Classical
theorem edge_mass {s : Finset ℕ} {X Y H ν : ℝ}
    (hx : 4 ≤ X) (hy : Y ≤ 2*X) (hv : 0 < ν)
    (hH : X^ν ≤ H) (hw : 2*(Y-X) ≤ H) (hp : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s.filter (fun p : ℕ => edge X Y p), Real.log (p:ℝ) ≤ 3*((40*(1+3)/ν)*H) := by
  let a : Fin 3 → ℝ := fun i => if i = 0 then 16/15*X else if i = 1 then X else 15/16*X
  have h1 := Real.one_le_rpow (show 1 ≤ X by linarith) hv.le
  apply corners (K := 1) a (by linarith : 1 < X) hv le_rfl (h1.trans hH) (by simpa using hH)
  intro p hm
  obtain ⟨hmem,he⟩ := mem_filter.mp hm
  have hpp := hp p hmem
  have hpr : (0:ℝ) < p := by exact_mod_cast hpp.pos
  unfold edge at he
  simp only [div_le_iff₀ hpr,le_div_iff₀ hpr] at he
  refine ⟨hpp,?_,?_⟩
  · rcases he with h|h|h <;> nlinarith
  · rcases he with h|h|h
    · exact ⟨0,by norm_num [a]; constructor <;> linarith⟩
    · exact ⟨1,by norm_num [a]; constructor <;> linarith⟩
    · exact ⟨2,by norm_num [a]; constructor <;> linarith⟩

/-- Only the primes which cross a corner can change the initial affine piece. -/
theorem local_fit {s : Finset ℕ} {X Y : ℝ}
    (hx : 0 < X) (hy : X ≤ Y) (hp : ∀ p ∈ s, p.Prime) :
    |U s Y - U s X - B s X * (Y-X)| ≤
      (4*(Y-X)/X) * ∑ p ∈ s.filter (fun p : ℕ => edge X Y p), Real.log (p:ℝ) := by
  unfold U B
  rw [sum_mul,← sum_sub_distrib,← sum_sub_distrib,mul_sum,sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p hm
  have hpr : (0:ℝ) < p := by exact_mod_cast (hp p hm).pos
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hp p hm).one_le)
  have huv := div_le_div_of_nonneg_right hy hpr.le
  rw [show Real.log p * tent (Y/p) - Real.log p * tent (X/p) -
      Real.log p * (slope (X/p) / p) * (Y-X) =
      Real.log p * (tent (Y/p) - tent (X/p) - slope (X/p) * (Y/p-X/p)) by ring]
  split
  next hed =>
    have ht : X ≤ 2*(p:ℝ) := by
      unfold edge at hed
      simp only [div_le_iff₀ hpr] at hed
      rcases hed with h|h|h <;> linarith
    rw [abs_mul,abs_of_nonneg hl,mul_comm (4*(Y-X)/X)]
    apply mul_le_mul_of_nonneg_left _ hl
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr huv)]
    calc
      _ ≤ (Y/p-X/p) + 1*(Y/p-X/p) := add_le_add (lip huv)
        (mul_le_mul_of_nonneg_right (slope_bound _) (sub_nonneg.mpr huv))
      _ ≤ _ := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hy)]
  next hed =>
    unfold edge at hed
    have he := exact_piece huv (fun h => hed (.inl h)) (fun h => hed (.inr (.inl h))) (fun h => hed (.inr (.inr h)))
    simp [he]

theorem mass {s : Finset ℕ} {X : ℝ} (hx : 4 ≤ X) (hp : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s.filter (fun p : ℕ => (p:ℝ) ≤ 4*X), Real.log (p:ℝ) ≤ 640*X := by
  have h := rows_sieve (s := s.filter (fun p => (p:ℝ) ≤ 4*X))
    (X := X) (x := 0) (H := 4*X) (ν := 1) (K := 1) (by linarith)
    (by norm_num) le_rfl (by linarith) (by rw [Real.rpow_one]; linarith)
    (by
      intro p hm
      obtain ⟨hs,hl⟩ := mem_filter.mp hm
      exact ⟨hp p hs,by positivity,by linarith,by nlinarith⟩)
  linarith

theorem global_fit {s : Finset ℕ} {X : ℝ} (hx : 4 ≤ X) (hp : ∀ p ∈ s, p.Prime) :
    |U s X| ≤ 640*X ∧ |B s X| ≤ 1280 := by
  have h0 : 0 < X := by linarith
  have bd (p : ℕ) (hm : p ∈ s) : |tent (X / p)| ≤ (if (p:ℝ) ≤ 4*X then 1 else 0) ∧
      |slope (X / p) / p| ≤ (if (p:ℝ) ≤ 4*X then 2/X else 0) := by
    have hp' : (0:ℝ) < p := by exact_mod_cast (hp p hm).pos
    split
    · constructor
      · unfold tent
        have hu := div_pos h0 hp'
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one ((min_le_right _ _).trans (by linarith))
      · by_cases hl : X ≤ 2*(p:ℝ)
        · rw [abs_div,Nat.abs_cast]
          exact (div_le_div_of_nonneg_right (slope_bound _) hp'.le).trans (by
            field_simp; linarith)
        · have hu : 16/15 ≤ X / p := (le_div_iff₀ hp').mpr (by linarith)
          simp only [slope]
          split_ifs <;> first | linarith | (simp; positivity)
    · have hu : X / p < 15/16 := (div_lt_iff₀ hp').mpr (by linarith)
      have he : tent (X / p) = 0 := max_eq_left (le_trans (min_le_left _ _) (by linarith))
      simp [he,slope,hu]
  constructor
  · refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mass hx hp))
    rw [sum_filter]
    apply sum_le_sum
    intro p hm
    have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hp p hm).one_le)
    rw [abs_mul,abs_of_nonneg hl]
    simpa [mul_ite] using mul_le_mul_of_nonneg_left (bd p hm).1 hl
  · have hv := mul_le_mul_of_nonneg_right (mass hx hp) (show 0 ≤ 2/X by positivity)
    rw [show 640*X*(2/X) = 1280 by field_simp; ring] at hv
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hv)
    rw [sum_mul,sum_filter]
    apply sum_le_sum
    intro p hm
    have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hp p hm).one_le)
    rw [abs_mul,abs_of_nonneg hl]
    simpa [mul_ite] using mul_le_mul_of_nonneg_left (bd p hm).2 hl

/-- Unnormalized U, valid even for an incomplete finite set of primes. -/
theorem local_bound {s : Finset ℕ} {X Y ν : ℝ}
    (hx : 4 ≤ X) (hy : X ≤ Y) (hy' : Y ≤ 2*X) (hv : 0 < ν)
    (hp : ∀ p ∈ s, p.Prime) :
    |U s Y - U s X - B s X * (Y-X)| ≤
      4*(Y-X)/X * (3*((40*(1+3)/ν)*(2*(Y-X)+X^ν))) := by
  have h0 : 0 < X := by linarith
  have hh := Real.rpow_pos_of_pos h0 ν
  exact (local_fit h0 hy hp).trans (mul_le_mul_of_nonneg_left
    (edge_mass hx hy' hv (by linarith) (by linarith) hp)
    (div_nonneg (by linarith) h0.le))

/-- Cells-local. The enlarged interval with ν = 1/2 covers both regimes. -/
theorem cell {s : Finset ℕ} {X δ : ℝ} (b : ℝ) (hx : 4 ≤ X)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hp : ∀ p ∈ s, p.Prime) :
    ∃ a₀ a₁ : ℝ, ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      |(U s (X*Real.exp (δ*y)) - b*(X*Real.exp (δ*y)))/Real.sqrt X - (a₀+a₁*y)| ≤
        (32000+|b|)*Real.sqrt X*δ^2 + 7680*δ := by
  refine ⟨(U s X - b*X)/Real.sqrt X,(B s X - b)*X*δ/Real.sqrt X,?_⟩
  intro y hy hy'
  let Y := X*Real.exp (δ*y)
  have h0 : 0 < X := by linarith
  have hr := Real.sqrt_pos.mpr h0
  have ht : δ*y ≤ δ := by nlinarith
  have ht' : 0 ≤ δ*y := by positivity
  have he := Real.abs_exp_sub_one_sub_id_le (x := δ*y) (by rw [abs_of_nonneg ht']; linarith)
  have he' : |Y-X-X*(δ*y)| ≤ X*δ^2 := by
    rw [show Y-X-X*(δ*y) = X*(Real.exp (δ*y)-1-δ*y) by unfold Y; ring,abs_mul,abs_of_pos h0]
    exact mul_le_mul_of_nonneg_left (he.trans (by gcongr)) h0.le
  have hY : X ≤ Y := by
    exact le_mul_of_one_le_right h0.le (by linarith [Real.add_one_le_exp (δ*y)])
  have hu : Y-X ≤ 2*δ*X := by
    nlinarith [(abs_le.mp he').2,mul_le_mul_of_nonneg_left ht h0.le,
      mul_le_mul_of_nonneg_left (show δ^2 ≤ δ by nlinarith) h0.le]
  have hy' : Y ≤ 2*X := by nlinarith
  have hl := local_bound hx hY hy' (show (0:ℝ)<1/2 by norm_num) hp
  rw [← Real.sqrt_eq_rpow] at hl
  have ha : |U s Y-U s X-B s X*(Y-X)| ≤ 8*δ*(960*(4*δ*X+Real.sqrt X)) := by
    refine hl.trans (mul_le_mul ?_ ?_ (by have := sub_nonneg.mpr hY; positivity) (by positivity))
    · rw [div_le_iff₀ h0]; linarith
    · linarith
  have hb := (abs_sub (B s X) b).trans (add_le_add (global_fit hx hp).2 (le_refl |b|))
  have hc := mul_le_mul hb he' (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hc
  change |(U s Y - b*Y)/Real.sqrt X - _| ≤ _
  rw [show (U s Y - b*Y)/Real.sqrt X -
      ((U s X - b*X)/Real.sqrt X + (B s X - b)*X*δ/Real.sqrt X*y) =
      ((U s Y-U s X-B s X*(Y-X)) + (B s X-b)*(Y-X-X*(δ*y)))/Real.sqrt X by ring,
      abs_div,abs_of_pos hr,div_le_iff₀ hr]
  refine (abs_add_le _ _).trans ((add_le_add ha hc).trans ?_)
  apply le_of_eq
  linear_combination -(32000+|b|)*δ^2 * (Real.sq_sqrt h0.le)

#print axioms edge_mass
#print axioms local_fit
#print axioms global_fit
#print axioms local_bound
#print axioms cell

open OrbMean30.Crossing
def centered (P : Finset ℕ) (x b δ y : ℝ) :=
  (U P (x*Real.exp (δ*y)) - b*(x*Real.exp (δ*y)))/Real.sqrt x
def cellError (x b δ : ℝ) := (32000+|b|)*Real.sqrt x*δ^2 + 7680*δ

/-- In normalized coordinates the same two moments control the strict crossing,
now with the affine approximation constructed from the prime sum. -/
theorem crossing_prime {P : Finset ℕ} {x b δ d : ℝ}
    (hx : 4 ≤ x) (hd : 0 < δ) (hu : δ ≤ 1/2) (hd' : 1 ≤ d) (hp : ∀ p ∈ P, p.Prime) :
    let g := centered P x b δ
    let E := cellError x b δ
    |δ*mean (fun y => (1-OrbMean30.Crossing.weight (d*Real.exp (-(δ*y))))*g y)| ≤
      4*δ^4*(|mean g| + 2*E +
      (|mean (fun v => OrbMean30.Crossing.w δ v*g v)| + 2*|mean g| + 4*E)/(Real.exp (-2)/6)) := by
  obtain ⟨a₀,a₁,ha⟩ := cell b hx hd.le hu hp
  have hc : Continuous (centered P x b δ) := by
    unfold centered U tent
    fun_prop
  apply crossing (a := a₀+a₁/2) (b := a₁) hd (by linarith)
    (centered P x b δ) (fun y => d*Real.exp (-(δ*y))) hc
  · intro y hy
    have hd0 : 0 < d := by linarith
    refine ⟨by positivity,?_⟩
    have h := Real.add_one_le_exp (-(δ*y))
    nlinarith [hy.2,Real.exp_pos (-(δ*y))]
  · intro y hy
    unfold X
    rw [show centered P x b δ y - (a₀+a₁/2) - a₁*(y-1/2) =
      centered P x b δ y - (a₀+a₁*y) by ring]
    exact ha y hy.1 hy.2
#print axioms crossing_prime


theorem pow_control {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s*t ≤ 1/2) :
    1 ≤ (1+t)^s ∧ (1+t)^s - 1 ≤ 2*s*t ∧
    |((1+t)^s)⁻¹ - 1 + s*t| ≤ (s^2+s)*t^2 := by
  have h1 : 0 < 1+t := by linarith
  have hl := Real.log_nonneg (show 1 ≤ 1+t by linarith)
  have hu : Real.log (1+t) ≤ t := by linarith [Real.log_le_sub_one_of_pos h1]
  have hu' : t-Real.log (1+t) ≤ t^2 := by
    have ha := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
    rw [Real.log_inv] at ha
    have hb : (1+t)⁻¹ ≤ 1-t+t^2 := by
      rw [inv_le_iff_one_le_mul₀ h1]
      nlinarith [show 0 ≤ t^3 by positivity]
    linarith
  let u := Real.log (1+t)*s
  have h0 : 0 ≤ u := by unfold u; positivity
  have h2 : u ≤ s*t := by unfold u; nlinarith
  have h3 : u ≤ 1/2 := h2.trans hst
  rw [Real.rpow_def_of_pos h1]
  change 1 ≤ Real.exp u ∧ Real.exp u - 1 ≤ 2*s*t ∧
    |(Real.exp u)⁻¹ - 1 + s*t| ≤ (s^2+s)*t^2
  refine ⟨by linarith [Real.add_one_le_exp u],?_,?_⟩
  · have h := Real.abs_exp_sub_one_sub_id_le (x := u) (by rw [abs_of_nonneg h0]; linarith)
    nlinarith [(abs_le.mp h).2]
  · have h := Real.abs_exp_sub_one_sub_id_le (x := -u) (by rw [abs_neg,abs_of_nonneg h0]; linarith)
    rw [← Real.exp_neg]
    have h4 : s*t-u ≤ s*t^2 := by unfold u; nlinarith
    have h5 : u^2 ≤ (s*t)^2 := by gcongr
    rw [abs_le]
    constructor <;> nlinarith [(abs_le.mp h).1,(abs_le.mp h).2]

def Z (P : Finset ℕ) (X : ℝ) := U P X / X

theorem z_bound {P : Finset ℕ} {X : ℝ} (hx : 4 ≤ X) (hp : ∀ p ∈ P, p.Prime) :
    |Z P X| ≤ 640 := by
  have hx' : 0 < X := by linarith
  rw [Z,abs_div,abs_of_pos hx',div_le_iff₀ hx']
  exact (global_fit hx hp).1

def error (s ν X t : ℝ) :=
  1920*(s^2+s)*t^2 + 8*s*t*(3*(160/ν)*(4*s*t+X^ν/X))

/-- First-order model in the relative displacement t, uniform over all prime subsets. -/
theorem row_fit {P : Finset ℕ} {X t s ν : ℝ} (hx : 4 ≤ X)
    (hs : 0 < s) (ht : 0 ≤ t) (hst : s*t ≤ 1/2) (hv : 0 < ν)
    (hp : ∀ p ∈ P, p.Prime) :
    |Z P (X*(1+t)^s) - (Z P X - (Z P X-B P X)*s*t)| ≤ error s ν X t := by
  obtain ⟨hl,hu,he⟩ := pow_control hs ht hst
  let Y := X*(1+t)^s
  have h0 : 0 < X := by linarith
  have hy : X ≤ Y := le_mul_of_one_le_right h0.le hl
  have hy0 : 0 < Y := h0.trans_le hy
  have hd : Y-X ≤ 2*s*t*X := by unfold Y; nlinarith
  have hy' : Y ≤ 2*X := by nlinarith
  have hk := local_bound hx hy hy' hv hp
  have he1 : |Z P X-B P X| ≤ 1920 :=
    (abs_sub _ _).trans (by linarith [z_bound hx hp,(global_fit hx hp).2])
  have he2 := mul_le_mul he1 he (abs_nonneg _) (by norm_num)
  rw [← abs_mul,← mul_assoc 1920] at he2
  have he3 : |(U P Y-U P X-B P X*(Y-X))/Y| ≤ 8*s*t*(3*(160/ν)*(4*s*t+X^ν/X)) := by
    rw [abs_div,abs_of_pos hy0]
    refine (div_le_div₀ ((abs_nonneg _).trans hk) hk h0 hy).trans ?_
    rw [mul_div_assoc _ _ X, mul_div_assoc 3 _ X, mul_div_assoc (40*(1+3)/ν) _ X]
    have he' : (2*(Y-X)+X^ν)/X ≤ 4*s*t+X^ν/X := by
      rw [add_div]
      gcongr
      rw [div_le_iff₀ h0]
      linarith
    norm_num
    rw [← mul_assoc 3 (160/ν)]
    gcongr
    rw [div_le_iff₀ h0]
    linarith
  change |Z P Y - _| ≤ _
  have hpow : 0 < (1+t)^s := by positivity
  rw [show Z P Y - (Z P X - (Z P X-B P X)*s*t) =
      (Z P X-B P X)*(((1+t)^s)⁻¹ - 1 + s*t) + (U P Y-U P X-B P X*(Y-X))/Y by
    unfold Z Y; field_simp; ring]
  exact (abs_add_le _ _).trans (add_le_add he2 he3)

/-- Interpolation and extrapolation with bounded affine coefficients. -/
theorem bend {P : Finset ℕ} {X s ν T t₀ t₁ t a K : ℝ} (hx : 4 ≤ X)
    (hs : 0 < s) (hT : s*T ≤ 1/2) (hv : 0 < ν)
    (hp : ∀ p ∈ P, p.Prime)
    (h₀ : t₀ ∈ Set.Icc 0 T) (h₁ : t₁ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T)
    (ht' : t = (1-a)*t₀ + a*t₁) (hk : |1-a| ≤ K) (hk' : |a| ≤ K) :
    |Z P (X*(1+t)^s) - ((1-a)*Z P (X*(1+t₀)^s)+a*Z P (X*(1+t₁)^s))| ≤
      (1+2*K)*error s ν X T := by
  let f (u : ℝ) := Z P (X*(1+u)^s)
  let d (u : ℝ) := f u - (Z P X - (Z P X-B P X)*s*u)
  have hpos : 0 < X := by linarith
  have hm (u : ℝ) (hu : u ∈ Set.Icc 0 T) : |d u| ≤ error s ν X T := by
    have hu0 := hu.1
    have huT := hu.2
    have hT0 := hu0.trans huT
    refine (row_fit hx hs hu0 (by nlinarith) hv hp).trans ?_
    unfold error
    gcongr
  have hk0 : 0 ≤ K := (abs_nonneg _).trans hk
  have h₀' := mul_le_mul hk (hm t₀ h₀) (abs_nonneg _) hk0
  have h₁' := mul_le_mul hk' (hm t₁ h₁) (abs_nonneg _) hk0
  rw [← abs_mul] at h₀' h₁'
  change |f t - ((1-a)*f t₀+a*f t₁)| ≤ _
  rw [show f t - ((1-a)*f t₀+a*f t₁) = d t - ((1-a)*d t₀+a*d t₁) by unfold d; rw [ht']; ring]
  refine (abs_sub _ _).trans ((add_le_add (hm t ht)
    ((abs_add_le _ _).trans (add_le_add h₀' h₁'))).trans ?_)
  exact le_of_eq (by ring)

#print axioms z_bound
#print axioms pow_control
#print axioms row_fit
#print axioms bend

/-- Exact scaling of the two errors for X = a R^s and relative span g/R. -/
theorem error_scale {a R : ℝ} (ha : 0 < a) (hr : 0 < R) (s ν g : ℝ) :
    error s ν (a*R^s) (g/R) =
      (1920*(s^2+s)+15360*s^2/ν)*g^2/R^2 +
      (3840*s/ν*a^(ν-1))*g*R^(-1+s*(ν-1)) := by
  have h : (a*R^s)^ν/(a*R^s) = a^(ν-1)*R^(s*(ν-1)) := by
    rw [← Real.rpow_sub_one (by positivity),Real.mul_rpow ha.le (by positivity),Real.rpow_mul hr.le]
  unfold error
  rw [h,show -1+s*(ν-1) = s*(ν-1)-1 by ring,Real.rpow_sub_one hr.ne']
  ring

theorem error_general {a R : ℝ} (ha : 0 < a) (hr : 0 < R) (s g : ℝ) :
    error s (3/4) (a*R^s) (g/R) =
      (1920*(s^2+s)+20480*s^2)*g^2/R^2 +
      (5120*s*a^(-(1:ℝ)/4))*g*R^(-1-s/4) := by
  rw [error_scale ha hr,show (3:ℝ)/4-1 = -1/4 by ring,show -1+s*(-1/4) = -1-s/4 by ring]
  ring

theorem error_fast {a R s g : ℝ} (ha : 0 < a) (hr : 0 < R) (hs : 1 < s) (hg : 1 ≤ g) :
    error s (1-1/s) (a*R^s) (g/R) ≤
      (1920*(s^2+s)+15360*s^2/(1-1/s)+3840*s/(1-1/s)*a^(-1/s))*g^2/R^2 := by
  have hs0 : 0 < s := by linarith
  have hv : 0 < 1-1/s := by rw [sub_pos,div_lt_iff₀ hs0]; linarith
  rw [error_scale ha hr,show 1-1/s-1 = -1/s by ring,show -1+s*(-1/s) = -(2:ℝ) by field_simp; ring,
    Real.rpow_neg hr.le,Real.rpow_two]
  have h := mul_le_mul_of_nonneg_left (show g ≤ g^2 by nlinarith)
    (show 0 ≤ (3840*s/(1-1/s)*a^(-1/s))*(R^2)⁻¹ by positivity)
  simp only [div_eq_mul_inv] at h ⊢
  linarith

#print axioms error_general
#print axioms error_fast

/-- A single finite support works for every Y in the doubled window, even
if the chosen splitting predicate selects infinitely many primes. -/
theorem support (split : ℕ → Prop) (X : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ ∀ Y : ℝ, Y ≤ 2*X →
      (∑' p : ℕ, if p.Prime ∧ 23 < p ∧ split p then
        Real.log p * tent (Y/p) else 0) = U P Y := by
  let P := (Icc 1 ⌊4*X⌋₊).filter (fun p => p.Prime ∧ 23 < p ∧ split p)
  refine ⟨P,fun p hm => (mem_filter.mp hm).2.1,?_⟩
  intro Y hy
  rw [tsum_eq_sum (s := P)]
  · apply sum_congr rfl
    intro p hm
    rw [ite_eq_left (mem_filter.mp hm).2]
  · intro p hn
    split
    next hp =>
      have hp' : (0:ℝ) < p := by exact_mod_cast hp.1.pos
      have h : 4*X < p := by
        by_contra! h
        exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.1.pos,Nat.le_floor h⟩,hp⟩)
      have hu : Y/p ≤ 15/16 := (div_le_iff₀ hp').mpr (by linarith)
      have he : tent (Y/p) = 0 := max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr hu))
      simp [he]
    next => rfl
#print axioms support

/-- Larger spans follow from the uniform ordinate bound. -/
theorem bend_all {P : Finset ℕ} {X s ν T t₀ t₁ t a K : ℝ} (hx : 4 ≤ X)
    (hs : 0 < s) (hv : 0 < ν) (hv' : ν ≤ 1)
    (hp : ∀ p ∈ P, p.Prime)
    (h₀ : t₀ ∈ Set.Icc 0 T) (h₁ : t₁ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T)
    (ht' : t = (1-a)*t₀ + a*t₁) (hk : |1-a| ≤ K) (hk' : |a| ≤ K) :
    |Z P (X*(1+t)^s) - ((1-a)*Z P (X*(1+t₀)^s)+a*Z P (X*(1+t₁)^s))| ≤
      (1+2*K)*error s ν X T := by
  by_cases hT : s*T ≤ 1/2
  · exact bend hx hs hT hv hp h₀ h₁ ht ht' hk hk'
  have hpos : 0 < X := by linarith
  have ht0 := ht.1.trans ht.2
  have herr : 640 ≤ error s ν X T := by
    have hv0 : 160 ≤ 160/ν := by rw [le_div_iff₀ hv]; linarith
    have h' : 640 ≤ 8*s*T*(3*160*(4*s*T)) := by
      nlinarith [show (1/2:ℝ)^2 ≤ (s*T)^2 by gcongr; linarith]
    unfold error
    refine h'.trans (le_add_of_nonneg_of_le (by positivity) ?_)
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hz (u : ℝ) (hu : 0 ≤ u) : |Z P (X*(1+u)^s)| ≤ error s ν X T := by
    have h := Real.one_le_rpow (show 1 ≤ 1+u by linarith) hs.le
    exact (z_bound (hx.trans (le_mul_of_one_le_right hpos.le h)) hp).trans herr
  have hk0 : 0 ≤ K := (abs_nonneg _).trans hk
  have h₀' := mul_le_mul hk (hz t₀ h₀.1) (abs_nonneg _) hk0
  have h₁' := mul_le_mul hk' (hz t₁ h₁.1) (abs_nonneg _) hk0
  rw [← abs_mul] at h₀' h₁'
  refine (abs_sub _ _).trans ((add_le_add (hz t ht.1)
    ((abs_add_le _ _).trans (add_le_add h₀' h₁'))).trans ?_)
  exact le_of_eq (by ring)
#print axioms bend_all

end OrbBend30
