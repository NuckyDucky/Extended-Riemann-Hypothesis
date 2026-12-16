import CylinderRankDecode

/-! Recover the coefficient in the original cylinder exactly at every
prime from the degree-one counts. No discriminant exception, embedding
assumption or Galois hypothesis enters the coefficient identity. -/
noncomputable section
namespace FieldTarget.RankPaint
open Newton Finset IsDedekindDomain NumberField
open scoped Classical

variable (L : Type) [Field L] [NumberField L]

theorem singles_iff (p : Nat.Primes) :
    singles L p = Module.finrank ℚ L ↔ rationalPrimeSplitsCompletely L p.val := by
  let _ := below_max p
  have card : (∑ _P : RationalPrimeFiber L p, (1:ℕ)) =
      ((below p).primesOver (𝓞 L)).ncard := by
    rw [← coe_primesOverFinset (below_ne p) (𝓞 L), Set.ncard_coe_finset]
    simp [RationalPrimeFiber,below]
  have h₁ : singles L p ≤ ∑ _P : RationalPrimeFiber L p, (1:ℕ) := by
    unfold singles
    refine sum_le_sum fun _ _ => ?_
    split <;> omega
  have h₂ (P : RationalPrimeFiber L p) (_ : P ∈ Finset.univ) :
      1 ≤ P.val.ramificationIdx ℤ * degree L ⟨p,P⟩ := by
    let _ := (fiber_over L P).1
    exact Nat.mul_pos (P.val.ramificationIdx_pos ℤ) (degree_pos L ⟨p,P⟩)
  change _ ↔ ((below p).primesOver (𝓞 L)).ncard = Module.finrank ℚ L
  rw [← card,← degree_sum L p]
  constructor
  · intro hs
    exact (sum_le_sum h₂).antisymm (hs.symm.trans_le h₁)
  · intro he
    rw [← he,singles]
    have h := (sum_eq_sum_iff_of_le h₂).mp he
    refine sum_congr rfl fun P hp => ?_
    exact ite_eq_left (Nat.eq_one_of_mul_eq_one_left (h P hp).symm)

def fromMoments (t : ℕ) (V : ℝ) (p : Nat.Primes) :=
  if decoded L t ⌈Real.exp V⌉₊ p = Module.finrank ℚ L then (Module.finrank ℚ L:ℝ) else 0

theorem exact_mark {t : ℕ} (ht : 0 < t) (V : ℝ) (p : Nat.Primes) (hp : p ∈ primes V) :
    fromMoments L t V p = if LiuPrime.Split L p then (Module.finrank ℚ L : ℝ) else 0 := by
  rw [fromMoments,decode_singles L ht (mem_through.mp hp)]
  simp only [singles_iff,old_split_iff]

theorem window_iff_moments {t : ℕ} (ht : 0 < t) {U : ℝ} (hu : 0 ≤ U) (V E : ℝ) :
    fieldGreenRankArea L U V ≤ E ↔ ∀ S ⊆ cells U V,
      reference S U V ≤ E + ∑ p ∈ primes V, fromMoments L t V p * kernel S U V p :=
  window_replace L _ 0 (fun _ _ hp _ => exact_mark L ht _ _ hp) (by simpa using hu) _

theorem cofinal_iff_moments {t : ℕ} (ht : 0 < t) :
    Cofinal L ↔ WindowTest (fromMoments L t) :=
  cofinal_test L _ 0 (fun _ _ hp _ => exact_mark L ht _ _ hp)

theorem all_iff_moments {t : ℕ} (ht : 0 < t) : AllWindows ↔
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      (∃ ζ : K, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] K) →
      WindowTest (fromMoments K t) := by
  constructor <;> intro h K _ _ _ hζ ι
  · exact (cofinal_iff_moments K ht).mp (h K hζ ι)
  · exact (cofinal_iff_moments K ht).mpr (h K hζ ι)

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms singles_iff
#print axioms exact_mark
#print axioms window_iff_moments
#print axioms all_iff_moments
