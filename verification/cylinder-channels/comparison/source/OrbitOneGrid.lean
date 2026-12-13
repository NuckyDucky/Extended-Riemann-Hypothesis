import OrbitOneRead
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Choose

/-!
# Finite quadrature for every translated Gaussian reading

Discretize offsets once, independently of the prime, shift, and weight.
The probability of each cell is its Gaussian mass. Add any omitted
probability to the zero cell. The enlarged trim pays for the mesh error.
The kernel and normalization are from OpenAI math, Primes/Gaussian/Kernel,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.OrbitOneGrid
open Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

theorem grid {B v δ R : ℝ} (hv : 1 ≤ v) (hδ : 0 < δ) (hB : 4*δ ≤ B)
    (hR : 0 ≤ R) :
    ∃ (J : Finset ℤ) (a : ℤ → ℝ), 0 ∈ J ∧
      (∀ n ∈ J, -R-B-δ ≤ n*δ ∧ n*δ ≤ R ∧ 0 ≤ a n) ∧ (∑ n ∈ J, a n) = 1 ∧
      ∀ x : ℝ, |x| ≤ R →
        weight B v x ≤ (∑ n ∈ J, if n*δ+δ ≤ x ∧ x ≤ n*δ+B-δ then a n else 0) + 4*δ := by
  let J := Finset.Icc ⌊(-R-B)/δ⌋ ⌊R/δ⌋
  let cell (n : ℤ) := Set.Ico ((n:ℝ)*δ) (((n:ℝ)+1)*δ)
  let f (n : ℤ) := ∫ y in cell n, density v y
  have hv0 := zero_lt_one.trans_le hv
  have hi := integrable_density hv0
  have hd {i j : ℤ} (h : i < j) : Disjoint (cell i) (cell j) := by
    have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    exact Set.disjoint_left.mpr fun _ h₁ h₂ =>
      h₁.2.not_ge ((mul_le_mul_of_nonneg_right h' hδ.le).trans h₂.1)
  have integral (K : Finset ℤ) : (∑ i ∈ K, f i) =
      ∫ y in (⋃ i ∈ K, cell i), density v y := by
    refine (integral_biUnion_finset (s := cell) K (fun _ _ => measurableSet_Ico) ?_
      (fun _ _ => hi.integrableOn)).symm
    intro i _ j _ h
    exact (lt_or_gt_of_ne h).elim hd fun hh => (hd hh).symm
  have one : (∑ i ∈ J, f i) ≤ 1 := by
    rw [integral,← integral_density hv0]
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall (density_nonneg v))
  have mem (y : ℝ) (hl : -R-B ≤ y) (hr : y ≤ R) : ⌊y/δ⌋ ∈ J :=
    mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right hl hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right hr hδ.le)⟩
  have zero : (0:ℤ) ∈ J := by simpa using mem 0 (by linarith) hR
  let a (n : ℤ) := f n + if n = 0 then 1 - ∑ i ∈ J, f i else 0
  have le (n : ℤ) : f n ≤ a n :=
    le_add_of_nonneg_right (by split <;> [exact sub_nonneg.mpr one; exact le_rfl])
  refine ⟨J,a,zero,?_,?_,?_⟩
  · intro n hn
    obtain ⟨hl,hr⟩ := mem_Icc.mp hn
    have e : (-R-B)/δ < (n:ℝ)+1 := (Int.lt_floor_add_one _).trans_le
      (add_le_add_left (by exact_mod_cast hl) _)
    have h : (n:ℝ) ≤ R/δ := (show (n:ℝ) ≤ ⌊R/δ⌋ by exact_mod_cast hr).trans (Int.floor_le _)
    exact ⟨by linarith only [(div_lt_iff₀ hδ).mp e],(le_div_iff₀ hδ).mp h,
      (integral_nonneg (density_nonneg _)).trans (le n)⟩
  · simp only [a,sum_add_distrib,sum_ite_eq',ite_eq_left zero]
    ring
  intro x hx
  have h := OrbitOneAverage.trim hv (by positivity : 0 ≤ 2*δ) (by linarith : 2*(2*δ) ≤ B) x
  rw [show 2*(2*δ) = 4*δ by ring] at h
  refine h.trans (add_le_add ?_ le_rfl)
  rw [← sum_filter]
  refine le_trans ?_ (sum_le_sum (fun n _ => le n))
  rw [integral]
  apply setIntegral_mono_set hi.integrableOn (Filter.Eventually.of_forall (density_nonneg v))
  refine Filter.Eventually.of_forall fun y hy => ?_
  change y ∈ OrbitOneAverage.cut B (2*δ) x at hy
  obtain ⟨hl,hr⟩ := hy
  obtain ⟨xl,xr⟩ := abs_le.mp hx
  have m := mem y (by linarith) (by linarith)
  have e := (le_div_iff₀ hδ).mp (Int.floor_le (y/δ))
  have e' := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (y/δ))
  exact Set.mem_iUnion₂.mpr ⟨⌊y/δ⌋, mem_filter.mpr ⟨m,by constructor <;> linarith⟩,e,e'⟩

open Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open scoped Classical

theorem family {b q : ℕ} {R v δ : ℝ} (hq : 1 < (q:ℝ)) (hb : 1 < (b:ℝ))
    (hv : 1 ≤ v) (hR : 0 ≤ R) (hw : R+log q+δ ≤ log b)
    (hδ : 0 < δ) (hs : 4*δ ≤ log q) (hbuf : 1/(b:ℝ)^100 < δ*(1/(b:ℝ)))
    (hloss : 2*δ ≤ 1/(b:ℝ)^3) :
    ∃ (J : Finset ℤ) (a : ℤ → ℝ) (L C : ℤ → Band), (∑ i ∈ J, a i) = 1 ∧
      (∀ i ∈ J, 0 ≤ a i ∧ RegularL b b q (L i) (C i) ∧ (L i).card = 1 ∧ (C i).card = 1) ∧
      ∀ z : ℝ, 0 < z → |log z| ≤ R →
        weight (log q) v (log z) ≤ (∑ i ∈ J, if z ∈ (C i).carrier then a i else 0) + 4*δ := by
  classical
  obtain ⟨J,a,h0,hj,h1,read⟩ := grid hv hδ hs hR
  have make (i : ℤ) (hi : i ∈ J) :=
    OrbitOneBand.pair (y := i*δ) hq hb
      (by linarith only [hw,(hj i hi).1]) (by linarith only [hw,(hj i hi).2.1,hδ])
      hδ (by linarith only [hs,hδ]) hbuf hloss
  have : Nonempty Band := ⟨(make 0 h0).choose⟩
  choose! L C reg lc cc hit using (fun i hi => make i hi)
  refine ⟨J,a,L,C,h1,fun i hi => ⟨(hj i hi).2.2,reg i hi,lc i hi,cc i hi⟩,?_⟩
  intro z hz hr
  refine (read _ hr).trans (add_le_add (sum_le_sum fun i hi => ?_) le_rfl)
  split
  · next h => rw [ite_eq_left (hit i hi z hz h.1 h.2)]
  · split <;> [exact (hj i hi).2.2; exact le_rfl]

end FieldTarget.OrbitOneGrid

#print axioms FieldTarget.OrbitOneGrid.grid
#print axioms FieldTarget.OrbitOneGrid.family

