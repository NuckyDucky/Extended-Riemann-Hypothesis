import CylinderRankCarry
import DedekindDiscriminant23Field

/-! The exact fields, starts and windows in AllFieldGreenRanks.
For one late window all subsets use one cutoff, and when a generator
is supplied they all use one polynomial product. -/
noncomputable section
namespace FieldTarget.RankPaint
open Finset NumberField Newton DyadicPrimeWindow
open scoped Classical

/-- This is the input of the historical descent theorem. -/
def AllWindows : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
    ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧
      fieldGreenRankArea L U ((1+δ)*U) ≤ Real.exp (κ*U)

def WindowTest (f : ℝ → Nat.Primes → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧
    ∀ S ⊆ cells U ((1+δ)*U), reference S U ((1+δ)*U) ≤ Real.exp (κ*U) +
      ∑ p ∈ primes ((1+δ)*U), f ((1+δ)*U) p * kernel S U ((1+δ)*U) p

theorem no_prefix {U V : ℝ} {S : Finset ℕ} (hs : S ⊆ cells U V)
    {M : ℕ} (hu : 2 * (M:ℝ) ≤ U) {p : Nat.Primes} (hp : p.val ≤ M) :
    kernel S U V p = 0 := by
  have hm : 2 * M ≤ ⌊Real.exp U⌋₊ := Nat.le_floor (by
    push_cast
    linarith [Real.add_one_le_exp U])
  refine sum_eq_zero fun m h => ?_
  have hf := (mem_Ico.mp (hs h)).1
  have hn : ¬ (p.val ≤ m ∧ m < 2 * p.val) := by omega
  simp [pulse,hn]

theorem cofinal_replace (P Q : ℝ → ℝ → ℝ → Prop) (M : ℝ)
    (he : ∀ κ, ∀ U ≥ M, ∀ V, P κ U V ↔ Q κ U V) :
    (∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧ P κ U ((1+δ)*U)) ↔
    (∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧ Q κ U ((1+δ)*U)) := by
  constructor <;> intro h κ hκ hκ'
  · obtain ⟨δ,hδ,h⟩ := h κ hκ hκ'
    refine ⟨δ,hδ,fun U₀ => ?_⟩
    obtain ⟨U,hU,hu,hp⟩ := h (max U₀ M)
    exact ⟨U,(le_max_left _ _).trans hU,hu,(he κ U ((le_max_right _ _).trans hU) _).mp hp⟩
  · obtain ⟨δ,hδ,h⟩ := h κ hκ hκ'
    refine ⟨δ,hδ,fun U₀ => ?_⟩
    obtain ⟨U,hU,hu,hp⟩ := h (max U₀ M)
    exact ⟨U,(le_max_left _ _).trans hU,hu,(he κ U ((le_max_right _ _).trans hU) _).mpr hp⟩

variable (L : Type) [Field L] [NumberField L]

theorem window_replace (f : ℝ → Nat.Primes → ℝ) (M : ℕ)
    (hf : ∀ V, ∀ p ∈ primes V, M < p.val →
      f V p = if LiuPrime.Split L p then (Module.finrank ℚ L : ℝ) else 0)
    {U V : ℝ} (hu : 2*(M:ℝ) ≤ U) (E : ℝ) :
    fieldGreenRankArea L U V ≤ E ↔ ∀ S ⊆ cells U V,
      reference S U V ≤ E + ∑ p ∈ primes V, f V p * kernel S U V p := by
  rw [window_iff_split]
  refine forall_congr' fun S => forall_congr' fun hs => ?_
  rw [LiuDifference.splitMass,mul_sum]
  suffices h : (∑ p ∈ primes V, (Module.finrank ℚ L : ℝ) *
      (if LiuPrime.Split L p then kernel S U V p else 0)) =
      ∑ p ∈ primes V, f V p * kernel S U V p by rw [h]
  refine sum_congr rfl fun p hp => ?_
  rcases le_or_gt p.val M with he|he
  · simp [no_prefix hs hu he]
  rw [hf V p hp he]
  split <;> simp

theorem cofinal_test (f : ℝ → Nat.Primes → ℝ) (M : ℕ)
    (hf : ∀ V, ∀ p ∈ primes V, M < p.val →
      f V p = if LiuPrime.Split L p then (Module.finrank ℚ L : ℝ) else 0) :
    Cofinal L ↔ WindowTest f := by
  let P := fun κ U V : ℝ => fieldGreenRankArea L U V ≤ Real.exp (κ*U)
  let Q := fun κ U V : ℝ => ∀ S ⊆ cells U V, reference S U V ≤ Real.exp (κ*U) +
    ∑ p ∈ primes V, f V p * kernel S U V p
  have he (κ U : ℝ) (hu : 2*(M:ℝ) ≤ U) (V : ℝ) : P κ U V ↔ Q κ U V :=
    window_replace L f M hf hu _
  exact cofinal_replace P Q (2*(M:ℝ)) he

variable [IsGalois ℚ L]

theorem cofinal_iff_singles : Cofinal L ↔ WindowTest (fun _ p => (singles L p:ℝ)) := by
  refine cofinal_test L _ (discr L).natAbs fun V p _ hp => ?_
  have hd : ¬ (p.val:ℤ) ∣ discr L := fun h => by
    have hi : p.val ∣ (discr L).natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero L)) hi)
  rw [singles_split L p hd]
  split <;> simp

theorem cofinal_iff_product (α : 𝓞 L) (hα : 0 < NumberField.RingOfIntegers.exponent α) :
    Cofinal L ↔ WindowTest (fun V p =>
      if p.val ∣ LiuAverage.valueProduct (minpoly ℤ α) ⌈Real.exp V⌉₊ then
        (Module.finrank ℚ L : ℝ) else 0) := by
  refine cofinal_test L _ (LiuAverage.exceptions L α) fun V p hp h => ?_
  rw [LiuAverage.split_iff_dvd L α hα p h (mem_through.mp hp)]
  split <;> simp_all only

theorem all_iff_singles : AllWindows ↔
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      (∃ ζ : K, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] K) →
      WindowTest (fun _ p => (singles K p:ℝ)) := by
  constructor <;> intro h K _ _ _ hζ ι
  · exact (cofinal_iff_singles K).mp (h K hζ ι)
  · exact (cofinal_iff_singles K).mpr (h K hζ ι)

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms cofinal_iff_singles
#print axioms cofinal_iff_product
#print axioms all_iff_singles
