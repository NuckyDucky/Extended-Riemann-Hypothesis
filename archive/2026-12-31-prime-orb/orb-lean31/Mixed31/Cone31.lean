import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- ConeArc31/ConeArc31.lean -/
namespace PrimeOrb.ConeArc31
open Real

private theorem chord {a x : ℝ} (ha : 0 ≤ a) (h : a ≤ x) (h' : x ≤ π-a) :
    0.63*a ≤ sin x := by
  have hc : 0.63 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_d2])
  have hl (u : ℝ) (hu : a ≤ u) (hu' : u ≤ π/2) : 0.63*a ≤ sin u :=
    (mul_le_mul hc hu ha (by positivity)).trans (Real.mul_le_sin (ha.trans hu) hu')
  rcases le_total x (π/2) with hx|hx
  · exact hl x h hx
  · rw [← sin_pi_sub x]
    exact hl _ (by linarith) (by linarith)

private theorem reflect (x : ℝ) : sin (14*π-x) = -sin x := by
  rw [show 14*π = (7:ℕ)*(2*π) by push_cast; ring]
  exact sin_nat_mul_two_pi_sub x 7

theorem arc {k r h t v : ℝ} (hk : 13.84 ≤ k ∧ k ≤ 13.85) (hr : 8.99 ≤ r)
    (hh : h ≤ 0.01) (hv : π ≤ v ∧ k*v ≤ 14*π) (he : h ≤ r*sin v - sin (k*v))
    (ht : 0.18 ≤ t ∧ t ≤ v) : h ≤ r*sin t - sin (k*t) := by
  have hk0 : 0 ≤ k := by linarith [hk.1]
  have hr0 : 0 ≤ r := by linarith
  have hp := pi_gt_d2
  rcases le_total t (π-0.18) with h1|h1
  · have hx := chord (by norm_num : (0:ℝ) ≤ 0.18) ht.1 h1
    have hprod := mul_le_mul hr hx (by norm_num) hr0
    linarith [Real.sin_le_one (k*t)]
  rcases le_total t π with h2|h2
  · have lo : 13*π+0.1 ≤ k*t := by
      linarith [mul_le_mul hk.1 h1 (by linarith) hk0]
    have hi : k*t ≤ 14*π-0.1 := by
      linarith [mul_le_mul hk.2 h2 (by linarith [ht.1]) (by norm_num)]
    have hx := chord (a := 0.1) (x := 14*π-k*t) (by norm_num) (by linarith) (by linarith)
    rw [reflect] at hx
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1] : 0 ≤ t) h2
    linarith [mul_nonneg hr0 hs]
  · have h3 : v ≤ π+π/2 := by
      linarith [mul_le_mul_of_nonneg_right hk.1 (by linarith [hv.1] : 0 ≤ v),hv.2]
    have hs : sin v ≤ sin t := by
      rw [← sin_pi_sub v,← sin_pi_sub t]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [ht.2])
    have hk' : 14*π-k*t ≤ π/2 := by
      linarith [mul_le_mul hk.1 h2 pi_pos.le hk0]
    have hy := sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2) ≤ 14*π-k*v by linarith [hv.2]) hk'
      (by linarith [mul_le_mul_of_nonneg_left ht.2 hk0])
    rw [reflect,reflect] at hy
    linarith [mul_le_mul_of_nonneg_left hs hr0]

#print axioms arc
end PrimeOrb.ConeArc31

/- Mixed31/Cone.lean.in -/
noncomputable section
namespace PrimeOrb.Cone31
open Real Finset
set_option maxHeartbeats 900000

def dot (k r t : ℝ) := r*sin t - sin (k*t)
def det (k u v : ℝ) := sin u*sin (k*v) - sin (k*u)*sin v
def chord (k u v : ℝ) := (sin (k*u)-sin (k*v))/(sin u-sin v)

theorem chord_eq (k u v : ℝ) (hne : sin u ≠ sin v) :
    dot k (chord k u v) u = dot k (chord k u v) v := by
  unfold dot chord
  have h := sub_ne_zero.mpr hne
  field_simp
  ring

/-- Only the adjacent upper endpoints and the first two phases have to
be certified. No summation up to the cutoff is used. -/
theorem support {k r h : ℝ} {N : ℕ} (t : ℕ → ℝ) (hs : StrictMono t)
    (hk : 13.84 ≤ k ∧ k ≤ 13.85) (hr : 8.99 ≤ r) (hh : h ≤ 0.01)
    (h0 : h ≤ dot k r (t 0)) (h1 : 0.18 ≤ t 1)
    (hv : π ≤ t (N-1) ∧ k*t (N-1) ≤ 14*π) (he : h ≤ dot k r (t (N-1))) :
    ∀ i < N, h ≤ dot k r (t i) := by
  intro i hi
  by_cases e : i=0
  · exact e.symm ▸ h0
  exact PrimeOrb.ConeArc31.arc hk hr hh hv he
    ⟨h1.trans (hs.monotone (by omega)),hs.monotone (by omega)⟩

theorem distance (r h m A B : ℝ) (hh : 0 ≤ h) (hm : 0 ≤ m)
    (hp : h*m ≤ r*(A-B) + (A+B)) :
    h^2/(2*(1+r^2))*m^2 ≤ A^2+B^2 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ (mul_nonneg hh hm) hp 2
  nlinarith only [he,sq_nonneg (r*(A+B)-(A-B))]

theorem aggregate {N : ℕ} (t c : ℕ → ℝ) (k r h A B : ℝ) (hh : 0 ≤ h)
    (hc : ∀ i < N, 0 ≤ c i) (hs : ∀ i < N, h ≤ dot k r (t i))
    (hm : A-B = ∑ i ∈ range N, c i*sin (t i))
    (hp : A+B = -(∑ i ∈ range N, c i*sin (k*t i))) :
    h^2/(2*(1+r^2))*(∑ i ∈ range N, c i)^2 ≤ A^2+B^2 := by
  apply distance _ _ _ _ _ hh (sum_nonneg fun i hi => hc i (mem_range.mp hi))
  rw [hm,hp,← sub_eq_add_neg,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have e := mul_le_mul_of_nonneg_left (hs i (mem_range.mp hi)) (hc i (mem_range.mp hi))
  unfold dot at e
  linarith

def chordWeight (r h u v : ℝ) := (r*h/(1+r^2)-sin v)/(sin u-sin v)
theorem equality {k r h u v : ℝ} (hu : dot k r u=h) (hv : dot k r v=h)
    (hne : sin u ≠ sin v) :
    let x := chordWeight r h u v
    ((x*sin u+(1-x)*sin v)^2+(x*sin (k*u)+(1-x)*sin (k*v))^2)/2 =
      h^2/(2*(1+r^2)) := by
  let x := chordWeight r h u v
  have e : x*sin u+(1-x)*sin v = r*h/(1+r^2) := by
    unfold x chordWeight
    have hn := sub_ne_zero.mpr hne
    have hd : 0 < 1+r^2 := by positivity
    field_simp
    ring
  have f : x*sin (k*u)+(1-x)*sin (k*v) = -(h/(1+r^2)) := by
    unfold dot at hu hv
    calc
      _ = r*(x*sin u+(1-x)*sin v) - h := by
        linear_combination -x*hu-(1-x)*hv
      _ = _ := by rw [e]; field_simp; ring
  change ((x*sin u+(1-x)*sin v)^2+(x*sin (k*u)+(1-x)*sin (k*v))^2)/2 = _
  rw [e,f]
  field_simp
  ring

/-- The positive coefficients are the three opposite signed minors,
divided by their sum. This supplies an exact zero, without rounding. -/
theorem cancel {k u w t : ℝ} (ha : det k w t < 0)
    (hb : det k t u < 0) (hc : det k u w < 0) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=1 ∧
      a*sin u+b*sin w+c*sin t=0 ∧ a*sin (k*u)+b*sin (k*w)+c*sin (k*t)=0 := by
  let d := det k w t + det k t u + det k u w
  have hd : d < 0 := by unfold d; linarith
  refine ⟨_,_,_,div_pos_of_neg_of_neg ha hd,div_pos_of_neg_of_neg hb hd,
    div_pos_of_neg_of_neg hc hd,?_,?_,?_⟩
  · rw [← add_div,← add_div]
    exact div_self hd.ne
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div]
    apply div_eq_zero_iff.mpr
    left
    unfold det; ring
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div]
    apply div_eq_zero_iff.mpr
    left
    unfold det; ring

#print axioms chord_eq
#print axioms support
#print axioms distance
#print axioms aggregate
#print axioms equality
#print axioms cancel
end PrimeOrb.Cone31
end
