import LiuNewtonGram
import LiuTurnCrescent

/-! Connect the finite comparison to the original polynomial selector
and to the reversal criterion. The unconditional theorem supplies the
same finite comparisons for a local choice of radius. -/
noncomputable section
namespace FieldTarget.Newton
open NumberField ArtinPrimitiveRootsConjecture MeasureTheory Filter Metric
open PaintBlock.Motion.Turn
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

/-- At every centre a>1, there really is a radius beyond a-1 which
works for every finite prefix rule, using the very same inequalities. -/
theorem local_gram {a : ℝ} (ha : 1 < a) :
    ∃ R : ℝ, a-1 < R ∧ R < a-1/2 ∧ ∀ B : ℕ → ℕ, GramLists K B a R := by
  obtain ⟨F,hf,hm⟩ := PaintBlock.entire_solution K
  have hc : ∀ s ∈ closedBall (a:ℂ) (a-1), F s ≠ 0 := by
    intro s hs
    apply PrimeEdge.closed_right K hf hm
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hs
    have h := (Complex.re_le_norm ((a:ℂ)-s)).trans hs
    rw [Complex.sub_re,Complex.ofReal_re] at h
    linarith
  obtain ⟨T,hT,h⟩ := expand_closed hf.continuous (sub_pos.mpr ha) hc
  obtain ⟨R,h₁,h₂⟩ := exists_between (show a-1 < min T (a-1/2) from lt_min hT (by linarith))
  obtain ⟨hr,he⟩ := lt_min_iff.mp h₂
  have hp := (sub_pos.mpr ha).trans h₁
  exact ⟨R,h₁,he,fun B => (lists_iff_gram K B ha hp).mp
    (lists_of_closed K B hf hm ha hp (by linarith) fun _ hs => h _ (closedBall_subset_ball hr hs))⟩

theorem gram_iff_recovering (B : ℕ → ℕ) :
    (∀ (L : Type) [Field L] [NumberField L], ∃ᶠ j : ℕ in atTop,
      GramLists L B (center j) (radius j)) ↔
    ∀ (L : Type) [Field L] [NumberField L], ∀ N : ℕ, ∃ n ≥ N, ∃ C : ℝ, (N:ℝ)+1 ≤ C ∧
      ∃ᶠ j : ℕ in atTop, volume (recovering L n C j) ≤ ENNReal.ofReal (Real.pi/(16*C^2)) :=
  (statement_iff_gram B).symm.trans statement_iff_recovering

/-- Compare the quantifiers directly with local_gram. Here the improvement
over a−1 is prescribed first and can approach 1/2. Centres may be sparse. -/
theorem field_iff_width (B : ℕ → ℕ) : DedekindZetaRH K ↔
    ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      ∃ᶠ j : ℕ in atTop, GramLists K B (center j) (center j - 1 + δ) := by
  constructor
  · intro h δ hδ hu
    obtain ⟨F,hf,hm,hz⟩ := (PaintBlock.entire_iff_field K).mpr h
    apply Eventually.frequently
    filter_upwards with j
    have ha := (geometry j).1
    have hp : 0 < center j - 1 + δ := by linarith
    apply (lists_iff_gram K B ha hp).mp
    apply lists_of_closed K B hf hm ha hp (by linarith)
    intro s hs h0
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hs
    have hr := (Complex.re_le_norm _).trans hs
    rw [Complex.sub_re,Complex.ofReal_re] at hr
    have hh := hz s (by linarith) h0
    linarith
  · intro h
    obtain ⟨F,hf,hm⟩ := PaintBlock.entire_solution K
    apply of_right K hf hm
    intro s hs
    let b := (s.re-1/2)/2
    have hb : 0 < b := by unfold b; linarith
    let δ := 1/2 - min b (1/4)
    have hd : 0 < δ := by unfold δ; linarith [min_le_right b (1/4)]
    have hd' : δ < 1/2 := by unfold δ; linarith [lt_min hb (by norm_num : (0:ℝ) < 1/4)]
    have he : 1-δ < s.re := by unfold δ; linarith [min_le_left b (1/4),show b = (s.re-1/2)/2 from rfl]
    obtain ⟨L,hL⟩ := exists_nat_gt (s.re+s.im^2/(s.re-(1-δ)))
    obtain ⟨j,hj,hj'⟩ := ((h δ hd hd').and_eventually (eventually_ge_atTop L)).exists
    have ha := (geometry j).1
    have hp : 0 < center j-1+δ := by linarith
    have hl : (L:ℝ) ≤ j := by exact_mod_cast hj'
    have hh : s.im^2/(s.re-(1-δ)) < 2*center j - s.re - (1-δ) := by
      unfold center
      linarith
    have hv := (div_lt_iff₀ (sub_pos.mpr he)).mp hh
    have hm' := (lists_iff_gram K B ha hp).mpr hj
    apply NewtonReview.disk_of_batches hf (PrimeEdge.closed_right K hf hm (s:=center j) ha.le)
      (expansion K hf hm ha) (batches_of_lists K ha hm') s
    rw [mem_ball,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) hp.le,Complex.sq_norm,
      Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      sub_zero]
    nlinarith only [hv]

/-- Only rational primes dividing one integer contribute. The integer
depends on the prime cutoff, and is shared by the entire list. -/
def polynomialGram (d D B U : ℕ) (a : ℝ) (j : ℕ) : ℝ :=
  ∑ p ∈ through U, if B < p.val ∧ p.val ∣ D then (d:ℝ) * energy (reading a j p) else 0

def productAt (α : 𝓞 K) (U : ℕ) := LiuAverage.valueProduct (minpoly ℤ α) U

def polynomialLists (α : 𝓞 K) (a R : ℝ) : Prop :=
  ∀ N : ℕ, let B := N + LiuAverage.exceptions K α
    ∃ t : ℕ, N < t ∧ ∃ U : ℕ, B < U ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ N →
        let j := 3*k*t-1
        continuousGram (a-1) j - continuousGram R j <
          polynomialGram (Module.finrank ℚ K) (productAt K α U) B U a j

variable [IsGalois ℚ K]

theorem polynomial_eq (α : 𝓞 K) (hα : 0 < NumberField.RingOfIntegers.exponent α)
    (B U : ℕ) (hB : LiuAverage.exceptions K α ≤ B) (a : ℝ) (j : ℕ) :
    discreteGram K B U a j = polynomialGram (Module.finrank ℚ K) (productAt K α U) B U a j := by
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hb : B < p.val
  · have he := hB.trans_lt hb
    have hd : ¬ (p.val:ℤ) ∣ discr K := by
      intro hh
      have hd' : p.val ∣ (discr K).natAbs := by
        simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hh
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) hd'
      unfold LiuAverage.exceptions at he
      omega
    have hs : LiuPrime.Split K p ↔ p.val ∣ productAt K α U :=
      LiuAverage.split_iff_dvd K α hα p he (mem_through.mp hp)
    rw [ite_eq_left hb,singles_split K p hd]
    by_cases h : LiuPrime.Split K p
    · simp [h,hb,hs.mp h]
    · simp [h,hb,mt hs.mpr h]
  · simp [hb]

theorem gram_iff_polynomial (α : 𝓞 K) (hα : 0 < NumberField.RingOfIntegers.exponent α) (a R : ℝ) :
    GramLists K (fun N => N + LiuAverage.exceptions K α) a R ↔ polynomialLists K α a R := by
  unfold polynomialLists GramLists
  simp_rw [polynomial_eq K α hα _ _ (Nat.le_add_left _ _)]

theorem field_iff_polynomial (α : 𝓞 K) (hα : 0 < NumberField.RingOfIntegers.exponent α) :
    DedekindZetaRH K ↔ ∃ᶠ j : ℕ in atTop, polynomialLists K α (center j) (radius j) := by
  rw [field_iff_finite K (fun N => N + LiuAverage.exceptions K α)]
  refine ⟨fun h => h.mono fun j => ?_,fun h => h.mono fun j => ?_⟩
  · exact ((lists_iff_gram K _ (geometry j).1 (geometry j).2.1).trans
      (gram_iff_polynomial K α hα _ _)).mp
  · exact ((lists_iff_gram K _ (geometry j).1 (geometry j).2.1).trans
      (gram_iff_polynomial K α hα _ _)).mpr

theorem local_polynomial (α : 𝓞 K) (hα : 0 < NumberField.RingOfIntegers.exponent α)
    {a : ℝ} (ha : 1 < a) :
    ∃ R : ℝ, a-1 < R ∧ R < a-1/2 ∧ polynomialLists K α a R := by
  obtain ⟨R,hr,he,h⟩ := local_gram K ha
  exact ⟨R,hr,he,(gram_iff_polynomial K α hα a R).mp (h _)⟩

end FieldTarget.Newton
end
#print axioms FieldTarget.Newton.field_iff_width
#print axioms FieldTarget.Newton.local_gram
#print axioms FieldTarget.Newton.gram_iff_recovering
#print axioms FieldTarget.Newton.field_iff_polynomial
#print axioms FieldTarget.Newton.local_polynomial
