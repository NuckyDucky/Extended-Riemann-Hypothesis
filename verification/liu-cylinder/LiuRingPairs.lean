import LiuRingDiagonal

/-! Each prime receives two distinct square-zero directions. Multiplying
the factors selects ordered pairs of different primes for the mixed
coefficient. The diagonal is controlled unconditionally. -/
noncomputable section
namespace FieldTarget.RingPaint
open Real Finset Filter Topology NumberField LiuAverage LiuDifference LiuPrime Spire
open scoped Classical

abbrev Fields := DualNumber (DualNumber ℝ)

def sheet (u v : ℝ) : Fields := ⟨⟨1,u⟩,⟨u,v⟩⟩

theorem combine (u v t : ℝ) :
    sheet t 0 * sheet u v = sheet (t+u) (v+2*t*u) := by
  apply TrivSqZeroExt.ext
  · apply TrivSqZeroExt.ext
    · exact one_mul (1:ℝ)
    · change 1*u+t*1=t+u
      ring
  · rw [DualNumber.snd_mul]
    apply TrivSqZeroExt.ext
    · change 1*u+t*1=t+u
      ring
    · change (1*v+t*u)+(t*u+0*1) = v+2*t*u
      ring

theorem product_formula {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, sheet (f i) 0 =
      sheet (∑ i ∈ s, f i) ((∑ i ∈ s, f i)^2 - ∑ i ∈ s, (f i)^2) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; norm_num; rfl
  | @insert i s hi ih =>
    rw [prod_insert hi,ih,combine,sum_insert hi,sum_insert hi]
    congr 1
    ring

theorem distinct {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, sheet (f i) 0).snd.snd =
      ∑ i ∈ s, ∑ j ∈ s.erase i, f i*f j := by
  rw [product_formula]
  change (∑ i ∈ s, f i)^2 - ∑ i ∈ s, (f i)^2 = _
  rw [sq,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum,← add_sum_erase _ (fun j => f i*f j) hi,sq]
  ring

def onlyTag (a : ℝ) : DualNumber ℝ := ⟨0,a⟩

theorem single_blind (a b : ℝ) :
    onlyTag a * onlyTag b = 0 := by
  apply TrivSqZeroExt.ext
  · exact zero_mul _
  · rw [DualNumber.snd_mul]
    change (0:ℝ)*b+a*0=0
    ring

variable (K : Type) [Field K] [NumberField K]

def factor (p : Nat.Primes) : ℝ := 1-theta*(if Split K p then 1 else 0)
def value (δ T : ℝ) (i : ℕ) (p : Nat.Primes) := term δ T i p * factor K p
def center := 1-theta/Module.finrank ℚ K

omit [NumberField K] in
theorem from_mark (L : H) (x : ℝ) {R : ℝ} (hR : R ≠ 0) (p : Nat.Primes) :
    let m := read L x R (Split K p)
    (m.1 + (1-theta)*m.2)/R = factor K p := by
  simp only [read_eq,factor]
  split <;> simp [hR]

omit [NumberField K] in
theorem factor_range (p : Nat.Primes) : 0 ≤ factor K p ∧ factor K p ≤ 1 := by
  unfold factor
  split <;> constructor <;> linarith [theta_range.1,theta_range.2]

theorem center_range : 1/2 ≤ center K ∧ center K ≤ 1 := by
  have hd : (1:ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  unfold center
  constructor
  · linarith [div_le_self theta_range.1.le hd,theta_range.2]
  · exact sub_le_self _ (div_nonneg theta_range.1.le (by positivity))

theorem sum_value (δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes) :
    ∑ p ∈ P, value K δ T i p = discrepancy K P (term δ T i) + center K := by
  rw [discrepancy,center]
  have he : (∑ p ∈ P, value K δ T i p) =
      total P (term δ T i) - theta * splitMass K P (term δ T i) := by
    rw [total,splitMass,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by unfold value factor;split <;> ring
  rw [he]
  ring

def mixed (δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes) : ℝ :=
  (∏ p ∈ P, sheet (value K δ T i p) 0).snd.snd

theorem mixed_estimate {δ T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (ht : 100 ≤ δ^2/10^12*T) {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T)
    {P : Finset Nat.Primes} (hs : support δ T i P) :
    let W := discrepancy K P (term δ T i) + center K
    0 ≤ W ∧ mixed K δ T i P ≤ W^2 ∧
      W^2 ≤ mixed K δ T i P + 2*small δ T^2 := by
  have he := diagonal hd hδ ht hi hs (factor K) (fun p _ =>
    by rw [abs_of_nonneg (factor_range K p).1];exact (factor_range K p).2)
  rw [← sum_value]
  refine ⟨sum_nonneg fun p hp => mul_nonneg (atom hd hδ ht hi hs hp).1 (factor_range K p).1,?_⟩
  unfold mixed
  rw [product_formula]
  change _ - _ ≤ _ ∧ _ ≤ _ - _ + _
  constructor
  · exact sub_le_self _ (sum_nonneg fun p _ => sq_nonneg _)
  · unfold value
    linarith

/-- Bounding the signed average and bounding only its distinct-prime
term are equivalent at the same exponential scale. -/
theorem cost_transfer {c D m s E C : ℝ} (hc : 1/2 ≤ c) (hc' : c ≤ 1)
    (hw : 0 ≤ D+c) (h₁ : m ≤ (D+c)^2) (h₂ : (D+c)^2 ≤ m + 2*s^2)
    (hs : 0 ≤ s) (hs' : s ≤ E) (he : E ≤ 1) :
    (D ≤ C*E → m ≤ c^2 + (2*|C| + |C|^2)*E) ∧
    (m ≤ c^2 + C*E → D ≤ (|C|+2)*E) := by
  have h0 := hs.trans hs'
  have hA := mul_le_mul_of_nonneg_right (le_abs_self C) h0
  constructor
  · intro hd
    have hl : D+c ≤ c+|C| * E := by linarith
    have hsq := pow_le_pow_left₀ hw hl 2
    have hb : E^2 ≤ E := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg |C|),
      mul_le_mul_of_nonneg_right hc' (mul_nonneg (abs_nonneg C) h0)]
  · intro hm
    by_cases h : D ≤ 0
    · exact h.trans (by positivity)
    have hb : s^2 ≤ E := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hc (le_of_not_ge h),sq_nonneg D]

def PairTest : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∃ C : ℝ, ∃ᶠ T : ℝ in atTop,
    ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
    ∃ P : Finset Nat.Primes, support δ T i P ∧
      mixed K δ T i P ≤ center K ^ 2 + C * tolerance δ T

theorem pair_iff : PairTest K ↔ LiuPrime.Test K := by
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
    refine ⟨|C|+2,(hC.and_eventually (late δ hd)).mono ?_⟩
    rintro T ⟨h,hT,ht⟩ i hi
    obtain ⟨P,hp,hm⟩ := h i hi
    obtain ⟨hw,h₁,h₂⟩ := mixed_estimate K hd hδ.le ht hi hp
    exact ⟨P,hp,(cost_transfer (C := C) (center_range K).1 (center_range K).2 hw h₁ h₂
      (exp_pos _).le (small_le hd hT) (tolerance_bounds hδ.le hT.le).2).2 hm⟩
  · intro h
    apply (h.and_eventually near).mono
    rintro δ ⟨⟨C,hC⟩,hd,hδ⟩
    refine ⟨2*|C|+|C|^2,(hC.and_eventually (late δ hd)).mono ?_⟩
    rintro T ⟨h,hT,ht⟩ i hi
    obtain ⟨P,hp,hm⟩ := h i hi
    obtain ⟨hw,h₁,h₂⟩ := mixed_estimate K hd hδ.le ht hi hp
    exact ⟨P,hp,(cost_transfer (C := C) (center_range K).1 (center_range K).2 hw h₁ h₂
      (exp_pos _).le (small_le hd hT) (tolerance_bounds hδ.le hT.le).2).1 hm⟩

end FieldTarget.RingPaint
end
#print axioms FieldTarget.RingPaint.single_blind
#print axioms FieldTarget.RingPaint.distinct
#print axioms FieldTarget.RingPaint.mixed_estimate
#print axioms FieldTarget.RingPaint.pair_iff
