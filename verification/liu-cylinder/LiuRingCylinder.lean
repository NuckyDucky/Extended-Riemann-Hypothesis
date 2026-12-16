import LiuRingRates
import LiuRingChord
import DedekindIntegralGenerator

/-! One polynomial, one real component of the ordered square-zero paint,
and one Gaussian test. The color decision is integer divisibility. -/
noncomputable section
namespace FieldTarget.RingPaint
open Real NumberField Spire LiuAverage LiuDifference LiuPrime Filter Topology
open scoped NumberField Classical

theorem tuned {r : ℝ} (hr : r ∈ Set.Ioo (π/4) (π/2)) :
    let x := (level r)⁻¹ * rise r
    let R := (level r)⁻¹ * √(r^2-rise r^2)
    0 < R ∧ ∀ v ∈ ({(R,0),splitLabel R} : Set Vec),
      step (param (level r)) (state x v) = state x v := by
  intro x R
  have he : square (R,0) = (r^2-rise r^2)/(level r)^2 := by
    simp [R,square,mul_pow,Real.sq_sqrt (radius_pos hr).le,div_eq_inv_mul]
  refine ⟨(live_points hr True).1,?_⟩
  intro v hv
  apply on_circle hr
  rcases hv with rfl|h
  · exact he
  · rw [Set.mem_singleton_iff] at h
    rw [h,equal_radius,he]

def masked (L : H) (x R : ℝ) (D : ℕ) (δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes) : ℝ :=
  (∑ p ∈ P, term δ T i p *
    (signed L x (if p.val ∣ D then splitLabel R else (R,0))).1) / R

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

theorem masked_eq (a : 𝓞 K) (ha : 0 < RingOfIntegers.exponent a)
    {δ T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16) (hT : 128+4*(exceptions K a:ℝ) ≤ T)
    {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T) {P : Finset Nat.Primes} (hs : support δ T i P)
    (L : H) (x : ℝ) {R : ℝ} (hr : R ≠ 0) :
    masked L x R (productAt K a T) δ T i P - center K = measure K L x R δ T i P := by
  rw [exact K L x hr,← single_read K L x hr]
  unfold center masked taggedSum
  rw [Prod.fst_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro p hp
  rw [all_shifts K a ha hd hδ hT hi hs p hp]
  by_cases h : p.val ∣ productAt K a T <;> simp [h]

def OneChannel (L : H) (x R : ℝ) (c : ℝ) (D : ℝ → ℕ) : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∃ C : ℝ, ∃ᶠ T : ℝ in atTop,
    ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
    ∃ P : Finset Nat.Primes, support δ T i P ∧
      masked L x R (D T) δ T i P - c ≤ C * tolerance δ T

theorem one_iff (a : 𝓞 K) (ha : 0 < RingOfIntegers.exponent a)
    (L : H) (x : ℝ) {R : ℝ} (hr : R ≠ 0) :
    OneChannel L x R (center K) (productAt K a) ↔ LiuPrime.Test K := by
  rw [← same_target K L x hr]
  have near : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1/16 :=
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16)
  have late := eventually_ge_atTop (128+4*(exceptions K a:ℝ))
  constructor
  · intro h
    apply (h.and_eventually near).mono
    rintro δ ⟨⟨C,hC⟩,hd,hδ⟩
    refine ⟨C,(hC.and_eventually late).mono ?_⟩
    rintro T ⟨ht,hT⟩ i hi
    obtain ⟨P,hP,hm⟩ := ht i hi
    rw [masked_eq K a ha hd hδ.le hT hi hP L x hr] at hm
    exact ⟨P,hP,hm⟩
  · intro h
    apply (h.and_eventually near).mono
    rintro δ ⟨⟨C,hC⟩,hd,hδ⟩
    refine ⟨C,(hC.and_eventually late).mono ?_⟩
    rintro T ⟨ht,hT⟩ i hi
    obtain ⟨P,hP,hm⟩ := ht i hi
    exact ⟨P,hP,by rw [masked_eq K a ha hd hδ.le hT hi hP L x hr]; exact hm⟩

theorem fixed_polynomial (L : H) (x : ℝ) {R : ℝ} (hr : R ≠ 0) :
    ∃ a : 𝓞 K, 0 < RingOfIntegers.exponent a ∧
      (OneChannel L x R (center K) (productAt K a) ↔ LiuPrime.Test K) := by
  obtain ⟨a,ha⟩ := exists_integral_element_exponent_pos K
  exact ⟨a,ha,one_iff K a ha L x hr⟩

local instance : Algebra.IsQuadraticExtension ℚ Base23 :=
  ⟨discriminant23QuadraticSubfield_finrank⟩

theorem masked23_multiple {A : ℝ} (ha : 0 < A) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ P : Finset Nat.Primes, support δ T i P →
      ∀ (L : H) (x R : ℝ), R ≠ 0 →
        masked L x R (productAt Base23 integer23 T) δ T i P - center Base23 ≤
          C*exp (-(A*δ^2*T)) := by
  filter_upwards [painted23_multiple ha,Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16)] with δ h hd
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (128+4*(exceptions Base23 integer23:ℝ))] with T ht hT
  intro i hi P hs L x R hr
  rw [masked_eq Base23 integer23 integer23_pos hd.1 hd.2.le hT hi hs L x hr]
  exact ht i hi P hs L x R hr

end FieldTarget.RingPaint
end
#print axioms FieldTarget.RingPaint.tuned
#print axioms FieldTarget.RingPaint.fixed_polynomial
#print axioms FieldTarget.RingPaint.masked23_multiple
