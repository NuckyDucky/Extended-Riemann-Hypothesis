import LiuRingPairs

/-! A local review of the one-sided mesh estimate. Distribute the centre over
    the actual prime weights before taking the two-mark product. -/
noncomputable section
namespace FieldTarget.RingPaint.Centered
open Real Finset Filter Topology LiuAverage LiuDifference LiuPrime
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

def mark (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) (p : Nat.Primes) :=
  factor K p - center K / total P a

def signed (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) (p : Nat.Primes) :=
  a p * mark K P a p

def pairs (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) : ℝ :=
  (∏ p ∈ P, sheet (signed K P a p) 0).snd.snd

theorem off_diagonal (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) :
    pairs K P a = ∑ p ∈ P, ∑ q ∈ P.erase p, signed K P a p * signed K P a q :=
  distinct _ _

theorem decompose {P : Finset Nat.Primes} {a : Nat.Primes → ℝ}
    (h : total P a ≠ 0) :
    (∑ p ∈ P, signed K P a p) = discrepancy K P a ∧
    discrepancy K P a ^ 2 = pairs K P a + ∑ p ∈ P, (signed K P a p)^2 := by
  have s : (∑ p ∈ P, signed K P a p) = discrepancy K P a := by
    have aux : ∑ p ∈ P, a p * factor K p = total P a - theta * splitMass K P a := by
      rw [total,splitMass,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      unfold factor
      split <;> ring
    simp only [signed,mark,mul_sub,sum_sub_distrib,← sum_mul,aux]
    change total P a - theta * splitMass K P a - total P a * (center K / total P a) = _
    rw [mul_div_cancel₀ _ h, discrepancy, center]
    ring
  refine ⟨s,?_⟩
  rw [pairs, product_formula,s]
  exact (sub_add_cancel _ _).symm

theorem estimate {δ T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (ht : 100 ≤ δ^2/10^12*T) {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T)
    {P : Finset Nat.Primes} (hs : support δ T i P)
    (hD : 0 < discrepancy K P (term δ T i)) :
    let a := term δ T i
    pairs K P a ≤ discrepancy K P a ^ 2 ∧
      discrepancy K P a ^ 2 ≤ pairs K P a + 2 * (small δ T)^2 := by
  let a := term δ T i
  have hw : discrepancy K P a + center K ≤ total P a := by
    rw [← sum_value K δ T i P, total]
    apply sum_le_sum
    exact fun p hp => mul_le_of_le_one_right (atom hd hδ ht hi hs hp).1 (factor_range K p).2
  have hc : 0 < center K := lt_of_lt_of_le (by norm_num) (center_range K).1
  have he : center K < total P a := (lt_add_of_pos_left _ hD).trans_le hw
  have ha := hc.trans he
  have hb : ∀ p ∈ P, |mark K P a p| ≤ 1 := by
    intro p _
    have h1 := div_nonneg hc.le ha.le
    have h2 := (div_le_one ha).mpr he.le
    rw [mark,abs_le]
    constructor <;> linarith [(factor_range K p).1,(factor_range K p).2]
  have di : ∑ p ∈ P, (signed K P a p)^2 ≤ 2 * (small δ T)^2 :=
    diagonal hd hδ ht hi hs _ hb
  dsimp only
  rw [(decompose K ha.ne').2]
  exact ⟨le_add_of_nonneg_right (sum_nonneg fun p _ => sq_nonneg _),add_le_add_right di _⟩

/-- Only the upper side is tested. The pair coefficient is centered at zero. -/
def Test : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∃ C : ℝ, ∃ᶠ T : ℝ in atTop,
    ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
    ∃ P : Finset Nat.Primes, support δ T i P ∧
      (0 < discrepancy K P (term δ T i) →
        pairs K P (term δ T i) ≤ C * (tolerance δ T)^2)

theorem iff_test : Test K ↔ LiuPrime.Test K := by
  rw [← LiuDifference.iff_test]
  have near : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1/16 :=
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16)
  have late (δ : ℝ) (hd : 0 < δ) : ∀ᶠ T : ℝ in atTop, 0 < T ∧ 100 ≤ δ^2/10^12*T := by
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (100 / (δ^2/10^12))]
      with T hT ht
    exact ⟨hT,by rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp ht⟩
  constructor
  · intro h
    apply (h.and_eventually near).mono
    rintro δ ⟨⟨C,hC⟩,hd,hδ⟩
    refine ⟨√(|C|+2),(hC.and_eventually (late δ hd)).mono ?_⟩
    rintro T ⟨h,hT,ht⟩ i hi
    obtain ⟨P,hp,hm⟩ := h i hi
    refine ⟨P,hp,?_⟩
    have ht0 := (tolerance_bounds hδ.le hT.le).1
    change discrepancy K P (term δ T i) ≤ √(|C|+2) * tolerance δ T
    by_cases hz : 0 < discrepancy K P (term δ T i)
    · have b := (estimate K hd hδ.le ht hi hp hz).2
      have u := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg (tolerance δ T))
      have v := pow_le_pow_left₀ (show 0 ≤ small δ T from (exp_pos _).le) (small_le hd hT) 2
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      linarith only [b,u,v,hm hz]
    · exact (le_of_not_gt hz).trans (by positivity)
  · intro h
    apply (h.and_eventually near).mono
    rintro δ ⟨⟨C,hC⟩,hd,hδ⟩
    refine ⟨C^2,(hC.and_eventually (late δ hd)).mono ?_⟩
    rintro T ⟨h,hT,ht⟩ i hi
    obtain ⟨P,hp,hm⟩ := h i hi
    refine ⟨P,hp,fun hz => ?_⟩
    rw [← mul_pow]
    exact (estimate K hd hδ.le ht hi hp hz).1.trans (pow_le_pow_left₀ hz.le hm 2)

end FieldTarget.RingPaint.Centered
end
open FieldTarget.RingPaint.Centered
#print axioms decompose
#print axioms off_diagonal
#print axioms estimate
#print axioms iff_test
