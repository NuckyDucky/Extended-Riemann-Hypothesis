import Mathlib

/-!
Minimum energy subject to a single complex observation. In diagonal coordinates
the observation has entries a. The final coordinate is a unit. Every gap gives
one additional squared entry, bounded in terms of its log length and frequency.
-/
noncomputable section
namespace GrandRH.Capacity
open Finset Complex
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι]

def energy (v : ι → ℂ) : ℝ := ∑ i, normSq (v i)
def read (a v : ι → ℂ) : ℂ := ∑ i, a i * v i
def chosen (a : ι → ℂ) (b : ℂ) : ι → ℂ := fun i => conj (a i) * b

theorem positive (v : ι → ℂ) : 0 ≤ energy v :=
  Finset.sum_nonneg (fun _ _ => normSq_nonneg _)

theorem measure (a : ι → ℂ) (b : ℂ) :
    read a (chosen a b) = (energy a : ℂ) * b := by
  unfold read energy chosen
  rw [ofReal_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc, Complex.mul_conj]

theorem price (a : ι → ℂ) (b : ℂ) :
    energy (chosen a b) = energy a * normSq b := by
  simp [chosen,energy,Finset.sum_mul]

theorem split (a v : ι → ℂ) (b : ℂ) :
    energy (v - chosen a b) =
      energy v + energy a * normSq b - 2 * (read a v * conj b).re := by
  unfold energy read chosen
  rw [Finset.sum_mul,Finset.sum_mul,Complex.re_sum,Finset.mul_sum,← sum_add_distrib,
      ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp [normSq_apply]
  ring

theorem exact_bill (a v : ι → ℂ) (h : 0 < energy a) :
    energy v = normSq (read a v) / energy a +
      energy (v - chosen a (read a v / energy a)) := by
  rw [split]
  have hx (y : ℂ) (r : ℝ) (hr : 0 < r) :
      normSq y / r + (energy v + r * normSq (y / r) - 2 * (y * conj (y / r)).re) =
        energy v := by
    simp [normSq_apply,Complex.div_re,Complex.div_im]
    field_simp
    ring
  exact (hx _ _ h).symm

theorem minimum (a : ι → ℂ) (h : 0 < energy a) (y : ℂ) :
    IsLeast {p : ℝ | ∃ v, read a v = y ∧ energy v = p} (normSq y / energy a) := by
  constructor
  · refine ⟨chosen a (y / energy a),?_,?_⟩
    · rw [measure, mul_div_cancel₀]
      exact_mod_cast h.ne'
    · rw [price,map_div₀,normSq_ofReal]
      field_simp
  · rintro p ⟨v,rfl,rfl⟩
    rw [exact_bill a v h]
    exact le_add_of_nonneg_right (positive _)

/-- Eliminate one running prefix from the energy and the measurement. -/
theorem pivot (x u φ ψ : ℂ) (r : ℝ) :
    (1-r^2)*normSq x + normSq (r*x+u) =
      normSq x + normSq u + 2*r*(x * conj u).re ∧
    φ*x+ψ*u = (φ-r*ψ)*x + ψ*(r*x+u) := by
  constructor
  · simp [normSq_apply]
    ring
  · ring

def extra (h t : ℝ) : ℝ :=
  (1+Real.exp (-h)^2-2*Real.exp (-h)*Real.cos (t*h))/(1-Real.exp (-h)^2)

theorem entry (h t : ℝ) (hh : 0 < h) (φ ψ : ℂ)
    (hφ : normSq φ = 1) (hψ : normSq ψ = 1)
    (he : (φ*conj ψ).re = Real.cos (t*h)) :
    normSq ((φ - Real.exp (-h)*ψ) / (Real.sqrt (1-Real.exp (-h)^2) : ℝ)) =
      extra h t := by
  have hr : Real.exp (-h) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hn : 0 ≤ 1-Real.exp (-h)^2 := by nlinarith [Real.exp_pos (-h)]
  rw [map_div₀,normSq_ofReal,← pow_two,Real.sq_sqrt hn]
  unfold extra
  congr 1
  rw [← he]
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
    conj_re, conj_im] at *
  linear_combination hφ + Real.exp (-h)^2 * hψ

theorem dc_bound {h : ℝ} (hh : 0 < h) :
    (1-Real.exp (-h))/(1+Real.exp (-h)) ≤ h/2 := by
  have hp := Real.exp_pos (-h)
  have he := Real.exp_lt_one_iff.mpr (show -h < 0 by linarith)
  let x := (1-Real.exp (-h))/(1+Real.exp (-h))
  have xp : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have xl : x < 1 := (div_lt_iff₀ (by linarith : 0 < 1+Real.exp (-h))).2 (by linarith)
  have eq : (1+x)/(1-x) = Real.exp h := by
    have ee : Real.exp h = (Real.exp (-h))⁻¹ := by rw [Real.exp_neg,inv_inv]
    rw [ee]
    dsimp [x]
    field_simp
    ring
  have hu := Real.sum_range_le_log_div xp xl 1
  rw [eq,Real.log_exp] at hu
  simp at hu
  exact hu.trans_eq (by ring)

theorem gap_bound {h : ℝ} (hh : 0 < h) (t : ℝ) :
    extra h t ≤ (1+t^2)*h/2 := by
  let r := Real.exp (-h)
  have rp : 0 < r := Real.exp_pos _
  have rl : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1-r^2 := by nlinarith
  have dc : (1-r)/(1+r) ≤ h/2 := dc_bound hh
  have h₁ := (div_le_iff₀ (by linarith : 0 < 1+r)).mp dc
  have h₂ : 1-Real.cos (t*h) ≤ (t*h)^2/2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x:=t*h)]
  have h₃ : 2*r*h ≤ 1-r^2 := by
    have h₄ := Real.self_le_sinh_iff.mpr hh.le
    rw [Real.sinh_eq] at h₄
    have e : r * Real.exp h = 1 := by rw [show r = _ from rfl, ← Real.exp_add,neg_add_cancel, Real.exp_zero]
    change h ≤ (Real.exp h-r)/2 at h₄
    nlinarith [mul_le_mul_of_nonneg_left h₄ rp.le]
  change (1+r^2-2*r*Real.cos (t*h))/(1-r^2) ≤ _
  apply (div_le_iff₀ hden).mpr
  linear_combination (1-r) * h₁ + (2*r) * h₂ + (t^2*h/2) * h₃

theorem budget {d : ι → ℝ} (hd : ∀ i, 0 < d i) (t : ℝ) :
    1 + ∑ i, extra (d i) t ≤ 1 + (1+t^2)*(∑ i, d i)/2 := by
  rw [Finset.mul_sum, Finset.sum_div]
  exact add_le_add_right (Finset.sum_le_sum fun i _ => gap_bound (hd i) t) _

theorem priced_window {κ : Type*} (a v : ι → ℂ) (d : κ → ℝ) [Fintype κ]
    (hd : ∀ i, 0 < d i) (t : ℝ) (h : 0 < energy a)
    (hc : energy a = 1 + ∑ i, extra (d i) t) :
    normSq (read a v) ≤ (1 + (1+t^2)*(∑ i, d i)/2) * energy v := by
  have hl : normSq (read a v) / energy a ≤ energy v := by
    rw [exact_bill a v h]
    exact le_add_of_nonneg_right (positive _)
  have hu := budget hd t
  rw [← hc] at hu
  rw [div_le_iff₀ h,mul_comm] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right hu (positive v))

theorem total {κ : Type*} (s : Finset κ) (a v : κ → ι → ℂ)
    (h : ∀ k ∈ s, 0 < energy (a k)) (w : κ → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k) :
    ∑ k ∈ s, w k * (normSq (read (a k) (v k)) / energy (a k)) ≤
      ∑ k ∈ s, w k * energy (v k) := by
  apply sum_le_sum
  intro k hk
  refine mul_le_mul_of_nonneg_left ?_ (hw k hk)
  rw [exact_bill (a k) (v k) (h k hk)]
  exact le_add_of_nonneg_right (positive _)

#print axioms priced_window
#print axioms total
#print axioms positive
#print axioms measure
#print axioms price
#print axioms split
#print axioms exact_bill
#print axioms minimum
#print axioms pivot
#print axioms entry
#print axioms dc_bound
#print axioms gap_bound
#print axioms budget
end GrandRH.Capacity
