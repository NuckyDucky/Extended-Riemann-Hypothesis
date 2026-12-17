import SquareSelect

/-! One shifted Hankel test for the logarithmic derivative of an entire
function. Only local coefficients at one positive real point are used. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Filter Topology
open scoped ComplexConjugate

open Metric

theorem tested {a d : ℝ} {b : ℕ → ℂ} {s : Finset ℂ} {w : ℂ → ℕ}
    (hd : 0 < d)
    (hw : ∀ x ∈ s, 0 < w x)
    (ht : Tendsto (fun m => (d:ℂ)^(m+1) * (b m - terms a s w m)) atTop (𝓝 0))
    (hl : Late a b) {x : ℂ} (hx : x ∈ s) (hz : ‖(d:ℂ) * node a x‖ = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (conj (node a x) = node a x → u = 1) ∧
      ∀ c : ℂ, 0 ≤ (weight a (node a x) * u * mark (node a x) c ^ 2).re := by
  classical
  let z := node a x
  obtain ⟨N,hN⟩ := select_pair (s.image (node a)) z
  choose n hn hwin using hl N
  obtain ⟨u,f,hu,hu1,hf,hph⟩ := phase hz n
  refine ⟨u,hu,fun e => hu1 (by rw [map_mul,e,Complex.conj_ofReal]),fun c => ?_⟩
  obtain ⟨v,hv⟩ := hN c
  let m := fun j => 2 * n (f j)
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun j => (hn (f j)).trans (by unfold m; omega)) hf.tendsto_atTop
  have err := (Complex.continuous_re.tendsto _).comp ((row_error hd ht N v).comp hm)
  have good := ((Complex.continuous_re.tendsto _).comp ((hph.const_mul (weight a z)).mul_const (mark z c ^ 2))).const_mul
    (mass s a z w)
  have goal : Tendsto (fun j => ((d:ℂ)^(m j) * block a b N v (m j)).re) atTop
      (𝓝 (mass s a z w * (weight a z * u * mark z c ^ 2).re)) := by
    have hb := err.add good
    rw [Complex.zero_re,zero_add] at hb
    apply hb.congr' (.of_forall fun j => ?_)
    simp only [Function.comp_def,Complex.sub_re]
    rw [isolated s w a d z c (m j) N v hv]
    exact sub_add_cancel _ _
  have hh : 0 ≤ mass s a z w * (weight a z * u * mark z c ^ 2).re := by
    apply ge_of_tendsto goal
    filter_upwards with j
    rw [← Complex.ofReal_pow,Complex.re_ofReal_mul]
    exact mul_nonneg (pow_nonneg hd.le _) (hwin (f j) v)
  exact nonneg_of_mul_nonneg_right hh (mass_pos a hw hx)

theorem real_and_sign {a : ℝ} {z u : ℂ} (hz : z ≠ 0) (hu : ‖u‖ = 1)
    (h1 : conj z = z → u = 1)
    (hp : ∀ c : ℂ, 0 ≤ (weight a z * u * mark z c ^ 2).re) :
    conj z = z ∧ 0 ≤ (weight a z).re := by
  have he : conj z = z := by
    by_contra h
    have hzero := probe_zero (w:=weight a z * u) (by simpa [mark,h] using hp)
    have hu0 : u ≠ 0 := by intro e; simp [e] at hu
    have hh := (mul_eq_zero.mp hzero).resolve_right hu0
    have he : z * (1 - a*z) = 0 := by unfold weight at hh; linear_combination hh
    have ha : (a:ℂ) * z = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hz)).symm
    have ha0 : (a:ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one ha
    apply h
    apply mul_left_cancel₀ ha0
    rw [ha,← Complex.conj_ofReal a,← map_mul,ha,map_one]
  refine ⟨he,?_⟩
  have t := hp 1
  rw [h1 he,mark,ite_eq_left he,map_one,mul_one] at t
  norm_num [Complex.mul_re,pow_two] at t
  linarith

end FieldTarget.NewtonReview.SquareTest
end

#print axioms FieldTarget.NewtonReview.SquareTest.tested
#print axioms FieldTarget.NewtonReview.SquareTest.real_and_sign
