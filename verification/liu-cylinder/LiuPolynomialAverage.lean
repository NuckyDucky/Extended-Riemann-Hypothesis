import LiuAverage
import LiuMask
import LiuTagged

/-!
A polynomial chosen before the widths and heights supplies the same gcd
selector for every permitted shift. Every allowed start can be used.
The assertion that the resulting positive averages satisfy the upper
estimate is exactly the remaining arithmetic input.
-/
noncomputable section
namespace FieldTarget.LiuPolynomialAverage
open Filter Topology NumberField LiuAverage LiuReading
open scoped NumberField

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- No tests of field splitting occur inside the sums or the quantifiers. -/
def Fixed (d : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, ∃ᶠ T : ℝ in atTop,
    ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
    ∃ P : Finset Nat.Primes, support δ T i P ∧
      ∀ n ≤ length T, meanRow d (f (cutoff δ T)) δ T i P n ≤
        1/2 + C * tolerance δ T

theorem field_iff (a : 𝓞 K) (ha : 0 < RingOfIntegers.exponent a) :
    Fixed (Module.finrank ℚ K) (LiuMask.mask K a) ↔ LiuPrime.Test K := by
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1/16 :=
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16)
  let late := max (128:ℝ) (100 + 4*(LiuMask.threshold K a:ℝ))
  have good (δ T : ℝ) (hd : δ < 1/16) (hT : late ≤ T) (i : ℕ) (hi : (i:ℝ)/T ≤ δ*T)
      (P : Finset Nat.Primes) (hs : support δ T i P) :
      ∀ p ∈ P, LiuPrime.Split K p ↔ p.val ∣ LiuMask.mask K a (cutoff δ T) :=
    fun p hp => LiuMask.mesh K a ha (by linarith) (max_le_iff.mp hT).2 i hi p ((hs p).mp hp)
  constructor
  · intro h
    apply (h.and_eventually hsmall).mono
    rintro δ ⟨⟨C,hC⟩,hd,hδ⟩
    refine ⟨inflate C, (hC.and_eventually (eventually_ge_atTop late)).mono ?_⟩
    rintro T ⟨hw,hT⟩ i hi
    obtain ⟨P,hs,hp⟩ := hw i hi
    exact ⟨P,hs,(compare K hd hδ.le (max_le_iff.mp hT).1 hi hs (good δ T hδ hT i hi P hs)
      (Nat.zero_le _)).1 (hp 0 (Nat.zero_le _))⟩
  · intro h
    apply (h.and_eventually hsmall).mono
    rintro δ ⟨⟨C,hC⟩,hd,hδ⟩
    refine ⟨inflate C, (hC.and_eventually (eventually_ge_atTop late)).mono ?_⟩
    rintro T ⟨hw,hT⟩ i hi
    obtain ⟨P,hs,hp⟩ := hw i hi
    refine ⟨P,hs,fun n hn => ?_⟩
    exact (compare K hd hδ.le (max_le_iff.mp hT).1 hi hs (good δ T hδ hT i hi P hs) hn).2 hp

def All : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
  ∃ a : 𝓞 L, 0 < RingOfIntegers.exponent a ∧ Fixed (Module.finrank ℚ L) (LiuMask.mask L a)

theorem iff_bound : All ↔ LiuPrime.Bound := by
  constructor
  · intro h L _ _ _
    obtain ⟨a,ha,hb⟩ := h L
    exact (field_iff L a ha).mp hb
  · intro h L _ _ _
    obtain ⟨a,ha⟩ := exists_integral_element_exponent_pos L
    exact ⟨a,ha,(field_iff L a ha).mpr (h L)⟩

theorem iff_jumps : All ↔ LiuMask.All := iff_bound.trans LiuMask.all_iff.symm

end FieldTarget.LiuPolynomialAverage
end

#print axioms FieldTarget.LiuPolynomialAverage.field_iff
#print axioms FieldTarget.LiuPolynomialAverage.iff_bound
#print axioms FieldTarget.LiuPolynomialAverage.iff_jumps
