import LiuRingPairs
import LiuRingChord

/-! A lower bound on cross-color mass. The gate requires just the sign
of the difference. For degree at least three, one may ignore the gate
entirely in the sufficient direction. -/
noncomputable section
namespace FieldTarget.RingPaint
open Real Filter Topology LiuAverage LiuDifference LiuPrime Spire NumberField
open scoped Classical

/-- At the desired weighted mass c, the predicted cross product times θ². -/
def baseline (c A : ℝ) := (A-c)*(c-(1-theta)*A)

theorem factor_loss (c N S : ℝ) :
    baseline c (N+S) - theta^2*(N*S) =
    (N+S-theta*S-c) * (N+S-theta*S-c+2*c-(2-theta)*(N+S)) := by
  unfold baseline
  ring

theorem cost_loss {c N S E C : ℝ} (hn : 0 ≤ N) (hs : 0 ≤ S)
    (ha : N+S ≤ 1+1/50) (hc : 1 - theta/3 ≤ c) (hc' : c ≤ 1) (he : 0 ≤ E) :
    let D := N+S-theta*S-c
    let F := baseline c (N+S) - theta^2*(N*S)
    ((N ≥ S → F ≤ C*E) → D ≤ 25*|C| * E) ∧
    (D ≤ C*E → N ≥ S → F ≤ 4*|C| * E) := by
  intro D F
  have ht : 1/4 ≤ theta := by
    unfold theta
    nlinarith [sqrt_nonneg 2,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hb : 1/25 ≤ 2*c-(2-theta)*(N+S) := by
    linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ 2-theta by linarith [theta_range.2])]
  have hf : F = D*(D+2*c-(2-theta)*(N+S)) := factor_loss c N S
  have hg (h : S ≤ N) : 0 ≤ D+2*c-(2-theta)*(N+S) := by
    unfold D
    linarith [mul_le_mul_of_nonneg_left h theta_range.1.le]
  have hC := mul_le_mul_of_nonneg_right (le_abs_self C) he
  constructor
  · intro h
    by_cases hd : D ≤ 0
    · exact hd.trans (by positivity)
    have h' : S ≤ N := by
      by_contra! h'
      unfold D at hd
      linarith [mul_le_mul_of_nonneg_left h'.le theta_range.1.le]
    have hm : 1/25 ≤ D+2*c-(2-theta)*(N+S) := by linarith
    linarith [h h',mul_le_mul_of_nonneg_left hm (le_of_not_ge hd)]
  · intro hd h
    have hu : D+2*c-(2-theta)*(N+S) ≤ 4 := by
      unfold D
      linarith [mul_nonneg theta_range.1.le hs,mul_nonneg
        (by linarith [theta_range.2] : 0 ≤ 2-theta) (add_nonneg hn hs)]
    rw [hf]
    exact (mul_le_mul (hd.trans hC) hu (hg h) (by positivity)).trans (by linarith)

variable (K : Type) [Field K] [NumberField K]

/- Every cross-color pair is automatically a pair of distinct primes. -/
omit [NumberField K] in
theorem cross_from_chord (L : H) (x : ℝ) {u v : Vec} (hs : square u = square v)
    (h : u ≠ v) (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) :
    ((total P a)^2*square u - square (taggedSum K L x u v P a)) / square (u-v) =
      nonsplit K P a * splitMass K P a := by
  rw [lost_square _ _ _ _ _ hs,mul_assoc,mul_div_cancel_left₀ _ (chord_pos h).ne']

omit [NumberField K] in
theorem window_bounds
    {δ T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (ht : 10000 ≤ δ^2/10^12*T) {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T)
    {P : Finset Nat.Primes} (hs : support δ T i P) :
    let a := term δ T i
    let N := nonsplit K P a
    let S := splitMass K P a
    0 ≤ N ∧ 0 ≤ S ∧ N+S ≤ 1+1/50 := by
  intro a N S
  have hT : 0 < T := pos_of_mul_pos_right (by linarith : 0 < δ^2/10^12*T) (by positivity)
  have hv : fluctuation δ T ≤ 1/50 := by
    have hh : 200 ≤ √(2*π*(δ^2/10^12*T)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*π),pi_gt_three]
    rw [fluctuation,div_le_iff₀ (by linarith : 0 < √(2*π*(δ^2/10^12*T)))]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hp (p : Nat.Primes) (h : p ∈ P) : 0 ≤ a p :=
    (atom hd hδ (by linarith) hi hs h).1
  have hn : 0 ≤ N := Finset.sum_nonneg fun p h => by split <;> simp [hp p h]
  have hS : 0 ≤ S := Finset.sum_nonneg fun p h => by split <;> simp [hp p h]
  have he : N+S = total P a := (add_comm N S).trans (partition K P a)
  have ha : N+S ≤ 1+1/50 := by
    rw [he]
    exact (total_upper hd hδ hT hi hs).trans (by linarith)
  exact ⟨hn,hS,ha⟩

theorem window_loss (hk : 3 ≤ Module.finrank ℚ K)
    {δ T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (ht : 10000 ≤ δ^2/10^12*T) {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T)
    {P : Finset Nat.Primes} (hs : support δ T i P) (C : ℝ) :
    let a := term δ T i
    let N := nonsplit K P a
    let S := splitMass K P a
    let F := baseline (center K) (total P a) - theta^2*(N*S)
    let E := tolerance δ T
    ((N ≥ S → F ≤ C*E) → discrepancy K P a ≤ 25*|C| * E) ∧
    (discrepancy K P a ≤ C*E → N ≥ S → F ≤ 4*|C| * E) := by
  intro a N S F E
  obtain ⟨hn,hS,ha⟩ := window_bounds K hd hδ ht hi hs
  have he : N+S = total P a := (add_comm N S).trans (partition K P a)
  have hc : 1-theta/3 ≤ center K := by
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_left theta_range.1.le (by norm_num) (by exact_mod_cast hk)
  have he' : discrepancy K P a = N+S-theta*S-center K := by
    rw [he]
    unfold discrepancy center S
    ring
  unfold F
  rw [he',← he]
  exact cost_loss (C := C) hn hS ha hc (center_range K).2 (exp_pos _).le

def LossTest : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∃ C : ℝ, ∃ᶠ T : ℝ in atTop,
    ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
    ∃ P : Finset Nat.Primes, support δ T i P ∧
      let a := term δ T i
      let N := nonsplit K P a
      let S := splitMass K P a
      (N ≥ S → baseline (center K) (total P a) - theta^2*(N*S) ≤ C * tolerance δ T)

/-- The old polynomial upper bound on total mass already suffices for
both transfers. No target-rate total bound is required. -/
theorem loss_iff (hk : 3 ≤ Module.finrank ℚ K) : LossTest K ↔ LiuPrime.Test K := by
  rw [← LiuDifference.iff_test]
  have near : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1/16 :=
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16)
  have late (δ : ℝ) (hd : 0 < δ) : ∀ᶠ T : ℝ in atTop, 10000 ≤ δ^2/10^12*T := by
    filter_upwards [eventually_ge_atTop (10000 / (δ^2/10^12))] with T ht
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp ht
  constructor
  · intro h
    apply (h.and_eventually near).mono
    rintro δ ⟨⟨C,hC⟩,hd,hδ⟩
    refine ⟨25*|C|,(hC.and_eventually (late δ hd)).mono ?_⟩
    rintro T ⟨h,ht⟩ i hi
    obtain ⟨P,hp,hm⟩ := h i hi
    exact ⟨P,hp,(window_loss K hk hd hδ.le ht hi hp C).1 hm⟩
  · intro h
    apply (h.and_eventually near).mono
    rintro δ ⟨⟨C,hC⟩,hd,hδ⟩
    refine ⟨4*|C|,(hC.and_eventually (late δ hd)).mono ?_⟩
    rintro T ⟨h,ht⟩ i hi
    obtain ⟨P,hp,hm⟩ := h i hi
    exact ⟨P,hp,(window_loss K hk hd hδ.le ht hi hp C).2 hm⟩

/-- At degree two and perfectly centered total mass, the loss starts
at second order. This is the exception to the linear transfer. -/
theorem quadratic_edge (h : ℝ) :
    baseline (1-theta/2) 1 - theta^2*((1/2+h)*(1/2-h)) = (theta*h)^2 := by
  unfold baseline
  ring

end FieldTarget.RingPaint
end
#print axioms FieldTarget.RingPaint.cross_from_chord
#print axioms FieldTarget.RingPaint.loss_iff
#print axioms FieldTarget.RingPaint.quadratic_edge
