import GreenErrorScalar
import GreenJoin

/-! Correct the nonlinear smaller-side price on a finite window.
The direction is a right derivative. The correction is exact at unit scale. -/
noncomputable section
namespace GreenErrorWindow
open Finset Filter Topology GreenErrorScalar

variable {ι : Type*} (S : Finset ι) (b e : ι → ℝ)
def path (t : ℝ) (i : ι) := b i + t * e i
def slope : ℝ :=
  ((∑ i ∈ S, s (b i) (e i) * e i) - s (∑ i ∈ S, b i) (∑ i ∈ S, e i) * ∑ i ∈ S, e i)/2
def turns := ∑ i ∈ S, rem (b i) (e i)
def rebate := rem (∑ i ∈ S, b i) (∑ i ∈ S, e i)

def tangent := GreenJoin.cost S b + slope S b e - rebate S b e
def hinge (x y : ℝ) := if x = 0 then 0 else max (|y|-|x|) 0
def envelope := ∑ i ∈ S, hinge (b i) (e i)
def energy := ∑ i ∈ S, (e i)^2/(4*|b i|)

theorem exact_price :
    GreenJoin.cost S (fun i => b i + e i) = tangent S b e + turns S b e := by
  have hh : (∑ i ∈ S, |b i + e i|) = (∑ i ∈ S, |b i|) +
      (∑ i ∈ S, s (b i) (e i) * e i) + 2*turns S b e := by
    simp only [exact_abs, sum_add_distrib, turns, mul_sum]
  unfold tangent slope rebate GreenJoin.cost
  rw [hh, sum_add_distrib, exact_abs]
  ring

theorem scalar (x y : ℝ) : rem x y ≤ hinge x y ∧ hinge x y ≤ y^2/(4*|x|) := by
  by_cases h : x = 0
  · simp [h,hinge,GreenErrorScalar.zero]
  rw [hinge, ite_eq_right h]
  have hp := abs_pos.mpr h
  refine ⟨linear x y, max_le ((le_div_iff₀ (by positivity : 0 < 4*|x|)).mpr ?_) (by positivity)⟩
  nlinarith [sq_nonneg (|y|-2*|x|),sq_abs y]

theorem estimates :
    tangent S b e ≤ GreenJoin.cost S (fun i => b i + e i) ∧
    GreenJoin.cost S (fun i => b i + e i) ≤ tangent S b e + envelope S b e ∧
    tangent S b e + envelope S b e ≤ tangent S b e + energy S b e := by
  rw [exact_price]
  exact ⟨le_add_of_nonneg_right (sum_nonneg fun i _ => le_max_right _ _),
    add_le_add le_rfl (sum_le_sum fun i _ => (scalar (b i) (e i)).1),
    add_le_add le_rfl (sum_le_sum fun i _ => (scalar (b i) (e i)).2)⟩

theorem local_price :
    ∀ᶠ t in 𝓝[>] (0:ℝ), GreenJoin.cost S (path b e t) =
      GreenJoin.cost S b + t * slope S b e := by
  have hc : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ S,
      |b i + t * e i| = |b i| + t*(s (b i) (e i) * e i) :=
    (eventually_all_finset S).mpr fun i _ => local_abs _ _
  filter_upwards [hc,local_abs (∑ i ∈ S, b i) (∑ i ∈ S, e i)] with t h ht
  unfold GreenJoin.cost path slope
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ht]
  ring

theorem limit :
    Tendsto (fun t => (GreenJoin.cost S (path b e t) - GreenJoin.cost S b)/t)
      (𝓝[>] (0:ℝ)) (𝓝 (slope S b e)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [local_price S b e, self_mem_nhdsWithin] with t he ht
  have hn : t ≠ 0 := (show 0 < t from ht).ne'
  rw [he,add_sub_cancel_left, mul_div_cancel_left₀ _ hn]

theorem sharp : rem 1 (-2) = (-2:ℝ)^2/(4*|1|) := by norm_num [rem,s]

/-- Arithmetic correction equals quadratic error minus magnitude error.
At a tie both quotients are defined as zero. -/
theorem lost_square (x y : ℝ) :
    rem x y = (y^2 - (|x+y|-|x|)^2)/(4*|x|) := by
  by_cases hx : x = 0
  · simp [hx,GreenErrorScalar.zero]
  have hp := abs_pos.mpr hx
  have hs : s x y * x = |x| := by
    unfold s
    split_ifs <;> simp_all [abs_of_nonneg,abs_of_neg]
  apply (eq_div_iff (by positivity : 4*|x| ≠ 0)).mpr
  have he := congrArg (fun z : ℝ => z*|x|) (exact_abs x y)
  have aux : s x y * y * |x| = y*x := by
    rw [← hs, mul_mul_mul_comm, show s x y * s x y = 1 by unfold s; split_ifs <;> norm_num,one_mul]
  nlinarith only [he,aux,sq_abs (x+y),sq_abs x]

#print axioms exact_price
#print axioms scalar
#print axioms estimates
#print axioms local_price
#print axioms limit
#print axioms sharp
#print axioms lost_square
end GreenErrorWindow
