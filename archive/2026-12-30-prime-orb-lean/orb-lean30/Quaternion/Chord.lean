import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
noncomputable section
namespace OrbChord30
variable {ι : Type*} (s : Finset ι) (w x y : ι → ℝ)
def mass := ∑ i ∈ s, w i * x i ^ 2
def mixed := ∑ i ∈ s, w i * x i * y i
def fit := mixed s w x y / mass s w x
def minimum := mass s w y - mixed s w x y ^ 2 / mass s w x
def point (D B b : ℝ) (i : ι) := Real.sqrt (D*w i/B) * (y i - b*x i)

variable {D B : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hd : 0 < D) (hb : 0 < B)
  (hm : 0 < mass s w x)
include hw hd hb hm
theorem size (b : ℝ) :
    (∑ i ∈ s, point w x y D B b i ^ 2) =
    D/B * (minimum s w x y + mass s w x * (b - fit s w x y)^2) := by
  calc
    _ = D/B * (mass s w y - (2*b)*mixed s w x y + b^2*mass s w x) := by
      unfold mass mixed
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine sum_congr rfl (fun i hi => ?_)
      unfold point
      rw [mul_pow, Real.sq_sqrt (by have := hw i hi; positivity)]
      ring
    _ = _ := by unfold minimum fit; field_simp; ring

theorem sphere_iff :
    (∃ b, (∑ i ∈ s, point w x y D B b i ^ 2) = D) ↔ minimum s w x y ≤ B := by
  constructor
  · rintro ⟨b,h⟩
    rw [size s w x y hw hd hb hm] at h
    field_simp at h
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hm.le (sq_nonneg _))) h.le
  · intro h
    refine ⟨fit s w x y + Real.sqrt ((B-minimum s w x y)/mass s w x), ?_⟩
    rw [size s w x y hw hd hb hm, add_sub_cancel_left,
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr h) hm.le)]
    field_simp
    <;> ring

theorem chord (hv : minimum s w x y ≤ B) :
    let m := fit s w x y
    let v := minimum s w x y
    let r := Real.sqrt (mass s w x * (B-v)) / mass s w x
    let p := point w x y D B (m+r)
    let q := point w x y D B (m-r)
    (∑ i ∈ s, p i ^ 2) = D ∧ (∑ i ∈ s, q i ^ 2) = D ∧
    (∀ i, (p i + q i)/2 = point w x y D B m i) ∧
    (∑ i ∈ s, (p i - q i)^2)/(4*D) = 1 - v/B ∧
    (∑ i ∈ s, p i*q i)/D = 2*v/B - 1 := by
  intro m v r p q
  have hr : mass s w x * r^2 = B-v := by
    unfold r
    rw [div_pow, Real.sq_sqrt (mul_nonneg hm.le (sub_nonneg.mpr hv))]
    field_simp
    rfl
  have hp : (∑ i ∈ s, p i ^ 2) = D := by
    unfold p m
    rw [size s w x y hw hd hb hm, add_sub_cancel_left, hr]
    change D/B * (v + (B-v)) = D
    field_simp
    <;> ring
  have hq : (∑ i ∈ s, q i ^ 2) = D := by
    unfold q m
    rw [size s w x y hw hd hb hm, sub_right_comm, sub_self, zero_sub, neg_sq, hr]
    change D/B * (v + (B-v)) = D
    field_simp
    <;> ring
  have mid (i : ι) : (p i + q i)/2 = point w x y D B m i := by
    unfold p q point
    ring
  have hc : (∑ i ∈ s, point w x y D B m i ^ 2) = D/B*v := by
    unfold m v
    rw [size s w x y hw hd hb hm]
    ring
  have hdif : (∑ i ∈ s, (p i - q i)^2) =
      2*(∑ i ∈ s, p i ^ 2) + 2*(∑ i ∈ s, q i ^ 2) -
      4*(∑ i ∈ s, point w x y D B m i ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← mid]
    ring
  have hdot : (∑ i ∈ s, p i * q i) =
      2*(∑ i ∈ s, point w x y D B m i ^ 2) -
      ((∑ i ∈ s, p i ^ 2) + (∑ i ∈ s, q i ^ 2))/2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← mid]
    ring
  refine ⟨hp,hq,mid,?_,?_⟩
  · rw [hdif,hp,hq,hc]
    field_simp
    <;> ring
  · rw [hdot,hp,hq,hc]
    field_simp
    <;> ring

#print axioms size
#print axioms sphere_iff
#print axioms chord
end OrbChord30

