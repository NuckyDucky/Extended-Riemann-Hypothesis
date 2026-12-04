import PrimeHornAllRanks
import PrimeHornSexticWindow
import CylinderPrimePairArithmetic

/-! Cancellation between overlapping prime pulses on a whole sextic window.
A prime's log weight can be divided among several partners. Row and column
capacities prevent the same weight from being subtracted twice. -/
namespace PrimeHorn.PrimePair

open FieldTarget Finset MeasureTheory Set SuperZetaResearch.LiuComparison
open private exactTrace_eq_pulses from PrimeHornSexticWindow
open private primePulse_integrableOn from PrimeHornWindowBounds

noncomputable section

private abbrev entry (p : ℕ) := Real.log (p : ℝ)
private abbrev leave (p : ℕ) := Real.log (2 * (p : ℝ))

def positiveWeight (p : ℕ) := max (discriminant23PrimeLogWeight p) 0
def negativeWeight (p : ℕ) := max (-discriminant23PrimeLogWeight p) 0

/-- Units of log weight assigned from a positive prime to a negative prime. -/
structure Allocation (N : ℕ) where
  amount : ℕ → ℕ → ℝ
  nonneg : ∀ p ∈ range N, ∀ q ∈ range N, 0 ≤ amount p q
  rows : ∀ p ∈ range N, ∑ q ∈ range N, amount p q ≤ positiveWeight p
  cols : ∀ q ∈ range N, ∑ p ∈ range N, amount p q ≤ negativeWeight q

def gross (N : ℕ) (w : ℕ → ℝ) (a b : ℝ) :=
  ∑ p ∈ range N, w p * pulseVolume a b (entry p) (leave p)

/-- Integrate each paired amount only where both primes are in the box. -/
def overlap {N : ℕ} (A : Allocation N) (a b : ℝ) :=
  ∑ p ∈ range N, ∑ q ∈ range N, A.amount p q *
    pulseVolume a b (max (entry p) (entry q)) (min (leave p) (leave q))

/-- Deduct one shared amount from one positive row and one negative column. -/
def single {N p q : ℕ} (hp : p ∈ range N) (hq : q ∈ range N)
    {v : ℝ} (hv : 0 ≤ v) (hr : v ≤ positiveWeight p) (hc : v ≤ negativeWeight q) :
    Allocation N where
  amount i j := if i = p then (if j = q then v else 0) else 0
  nonneg i _ j _ := by split_ifs <;> simp_all
  rows i _ := by
    by_cases hi : i = p
    · subst i
      simpa [hq] using hr
    · simp [hi, positiveWeight]
  cols j _ := by
    by_cases hj : j = q
    · subst j
      simpa [hp] using hc
    · simp [hj, negativeWeight]

theorem single_overlap {N p q : ℕ} (hp : p ∈ range N) (hq : q ∈ range N)
    {v : ℝ} (hv : 0 ≤ v) (hr : v ≤ positiveWeight p) (hc : v ≤ negativeWeight q)
    (a b : ℝ) :
    overlap (single hp hq hv hr hc) a b =
      v * pulseVolume a b (max (Real.log p) (Real.log q))
        (min (Real.log (2*(p:ℝ))) (Real.log (2*(q:ℝ)))) := by
  classical
  simp [overlap, single, ite_mul, hp, hq, entry, leave]

private def kernel (l r u : ℝ) := primePulse l r 1 u

private theorem weighted (l r w u : ℝ) : primePulse l r w u = w * kernel l r u := by
  by_cases h : u ∈ Ioc l r <;> simp [kernel, primePulse, h]

private theorem kernel_nonneg (l r u : ℝ) : 0 ≤ kernel l r u := by
  by_cases h : u ∈ Ioc l r <;> simp [kernel, primePulse, h, (Real.exp_pos _).le]

private theorem kernel_mono {l r L R : ℝ} (hl : L ≤ l) (hr : r ≤ R) (u : ℝ) :
    kernel l r u ≤ kernel L R u := by
  by_cases h : u ∈ Ioc l r
  · have h' : u ∈ Ioc L R := ⟨hl.trans_lt h.1, h.2.trans hr⟩
    simp [kernel, primePulse, h, h']
  · simpa [kernel, primePulse, h] using kernel_nonneg L R u

private def raw (N : ℕ) (w : ℕ → ℝ) (u : ℝ) :=
  ∑ p ∈ range N, primePulse (entry p) (leave p) (w p) u

private def both {N : ℕ} (A : Allocation N) (u : ℝ) :=
  ∑ p ∈ range N, ∑ q ∈ range N,
    primePulse (max (entry p) (entry q)) (min (leave p) (leave q)) (A.amount p q) u

private theorem both_le_raw {N : ℕ} (A : Allocation N) (u : ℝ) :
    both A u ≤ raw N positiveWeight u ∧ both A u ≤ raw N negativeWeight u := by
  simp only [both, raw, weighted]
  constructor
  · apply sum_le_sum
    intro p hp
    calc
      _ ≤ ∑ q ∈ range N, A.amount p q * kernel (entry p) (leave p) u :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
          (kernel_mono (le_max_left _ _) (min_le_left _ _) u) (A.nonneg p hp q hq)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (A.rows p hp) (kernel_nonneg ..)
  · rw [sum_comm]
    apply sum_le_sum
    intro q hq
    calc
      _ ≤ ∑ p ∈ range N, A.amount p q * kernel (entry q) (leave q) u :=
        sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
          (kernel_mono (le_max_right _ _) (min_le_right _ _) u) (A.nonneg p hp q hq)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (A.cols q hq) (kernel_nonneg ..)

private theorem exact_raw {u b : ℝ} {N : ℕ} (hub : u ≤ b) (hN : Real.exp b < N) :
    exactTraceReading u = raw N positiveWeight u - raw N negativeWeight u := by
  rw [exactTrace_eq_pulses hub hN]
  simp only [raw, ← sum_sub_distrib, weighted]
  apply sum_congr rfl
  intro p _
  rw [← sub_mul]
  by_cases hw : 0 ≤ discriminant23PrimeLogWeight p
  · simp [positiveWeight, negativeWeight, hw, neg_nonpos.mpr hw]
  · have hn := le_of_not_ge hw
    simp [positiveWeight, negativeWeight, hn, neg_nonneg.mpr hn]

private theorem raw_int (N : ℕ) (w : ℕ → ℝ) (a b : ℝ) :
    IntegrableOn (raw N w) (Ioc a b) :=
  integrable_finsetSum _ fun _ _ => primePulse_integrableOn ..

private theorem both_int {N : ℕ} (A : Allocation N) (a b : ℝ) :
    IntegrableOn (both A) (Ioc a b) :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => primePulse_integrableOn ..

private theorem both_integral {N : ℕ} (A : Allocation N) (a b : ℝ) :
    (∫ u in Ioc a b, both A u) = overlap A a b := by
  unfold both overlap
  rw [integral_finsetSum _ (fun _ _ =>
    integrable_finsetSum _ fun _ _ => primePulse_integrableOn ..)]
  exact sum_congr rfl fun p _ => pulse_sum_integral_eq (range N) a b _ _ _

/-- Unconditional bound for the joined area across all green ranks on any
finite window. It deducts the integrated overlap from both gross sides. -/
theorem area_add_overlap_le {N : ℕ} (A : Allocation N) (places : PlaceChoices)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hN : Real.exp b < N) :
    AllRanks.area places a b + overlap A a b ≤
      min (gross N positiveWeight a b) (gross N negativeWeight a b) := by
  have side (g : ℝ → ℝ) (w : ℕ → ℝ) (sg : ℝ) (hg : Measurable g)
      (hgabs : ∀ u, |g u| = |exactTraceReading u|)
      (hh : ∀ u ∈ Ioc a b, max (g u) 0 + both A u ≤ raw N w u) :
      signedDiskVolume sg g a b + overlap A a b ≤ gross N w a b := by
    rw [signed_disk_volume_eq hg, integral_Icc_eq_integral_Ioc, ← both_integral,
      ← integral_add (sextic_side_integrable hg hgabs ha) (both_int A a b)]
    change _ ≤ ∑ p ∈ range N, w p * pulseVolume a b (entry p) (leave p)
    rw [← pulse_sum_integral_eq]
    exact integral_mono_ae ((sextic_side_integrable hg hgabs ha).add (both_int A a b))
      (raw_int N w a b) ((ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall hh))
  rw [AllRanks.area_eq_full_window places ha hab, ← min_add_add_right]
  apply min_le_min
  · apply side _ _ _ sextic_reading_measurable (fun _ => rfl)
    intro u hu
    rw [exact_raw hu.2 hN, ← max_add_add_right, zero_add]
    exact max_le (by linarith [(both_le_raw A u).2]) (both_le_raw A u).1
  · apply side _ _ _ sextic_reading_measurable.neg (fun u => abs_neg _)
    intro u hu
    change max (-exactTraceReading u) 0 + both A u ≤ _
    rw [exact_raw hu.2 hN, ← max_add_add_right, zero_add]
    exact max_le (by linarith [(both_le_raw A u).1]) (both_le_raw A u).2

/-- The first critical overlap in the example uses two actual Frobenius
classes. On this interval it strictly improves the gross bound. -/
theorem strict_saving_47_59 (P : PlaceChoices) :
    ∃ A : Allocation 95,
      overlap A (Real.log 59) (Real.log 94) =
        2 * Real.log 47 * (Real.exp (-(1/2) * Real.log 59) -
          Real.exp (-(1/2) * Real.log 94)) ∧
      AllRanks.area P (Real.log 59) (Real.log 94) <
        min (gross 95 positiveWeight (Real.log 59) (Real.log 94))
            (gross 95 negativeWeight (Real.log 59) (Real.log 94)) := by
  have weight (p : ℕ) (hp : p.Prime) (hr : p ≠ 23) :
      discriminant23PrimeLogWeight p = (1 - (cubicRootCount p : ℝ)) * Real.log p := by
    rw [← signedPrimeCoefficient_mul_log P, signedPrimeCoefficient, ite_eq_left ⟨hp,hr⟩,
      CylinderAudit.painted_trace_eq_displayed_roots_sub_one P hp hr]
    ring
  have w47 := weight 47 (by decide +kernel) (by decide)
  have w59 := weight 59 (by decide +kernel) (by decide)
  rw [show cubicRootCount 47 = 0 by decide +kernel] at w47
  rw [show cubicRootCount 59 = 3 by decide +kernel] at w59
  norm_num at w47
  have l47 : 0 < Real.log 47 := Real.log_pos (by norm_num)
  have l59 : 0 < Real.log 59 := Real.log_pos (by norm_num)
  have l₁ : Real.log 47 ≤ Real.log 59 := Real.log_le_log (by norm_num) (by norm_num)
  have l₂ : Real.log 94 ≤ Real.log 118 := Real.log_le_log (by norm_num) (by norm_num)
  have lt : Real.log 59 < Real.log 94 := Real.log_lt_log (by norm_num) (by norm_num)
  have hr : Real.log 47 ≤ positiveWeight 47 := by
    rw [positiveWeight, w47]
    exact le_max_left (Real.log 47) 0
  have hc : Real.log 47 ≤ negativeWeight 59 := by
    apply le_trans _ (le_max_left _ _)
    rw [w59]
    push_cast
    linarith
  let A := single (N := 95) (p := 47) (q := 59) (by decide) (by decide) l47.le hr hc
  have he : overlap A (Real.log 59) (Real.log 94) =
      2 * Real.log 47 * (Real.exp (-(1/2) * Real.log 59) -
        Real.exp (-(1/2) * Real.log 94)) := by
    rw [single_overlap]
    norm_num only [Nat.cast_ofNat, show (2:ℝ)*47=94 by norm_num, show (2:ℝ)*59=118 by norm_num]
    simp only [pulseVolume, max_eq_right l₁, min_eq_left l₂, max_self, min_self, ite_eq_left lt]
    ring
  have hpos : 0 < overlap A (Real.log 59) (Real.log 94) := by
    rw [he]
    apply mul_pos (mul_pos (by norm_num) l47)
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hb : Real.exp (Real.log 94) < (95:ℕ) := by rw [Real.exp_log (by norm_num)]; norm_num
  exact ⟨A,he,by linarith [area_add_overlap_le A P l59.le lt.le hb]⟩

end
end PrimeHorn.PrimePair

#print axioms PrimeHorn.PrimePair.area_add_overlap_le
#print axioms PrimeHorn.PrimePair.single_overlap
#print axioms PrimeHorn.PrimePair.strict_saving_47_59
