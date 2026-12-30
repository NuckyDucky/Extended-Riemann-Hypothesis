import GreenGridCount

/-! Charge the positive deficit of the centered pair response. At any
strict deficit of the prime sum a whole subinterval pays a positive
amount, uniformly at all sufficiently fine depths and for all sparse rows. -/
noncomputable section
namespace GreenGrid.Direct
open Real Filter NumberField Finset FieldTarget FieldTarget.PrimePairs AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

open GreenQuatGuard (price price_join)
open scoped Topology
variable {l r u d ρ : ℝ}

theorem price_floor (f : ℝ → ℝ) (n : ℕ) (hl : l ≤ r)
    (h : ∀ v ∈ Set.Icc l r, d ≤ max (f v) 0) :
    (r-l)*d ≤ price f n l r := by
  induction n generalizing l r with
  | zero =>
    have he := mul_le_mul_of_nonneg_left (h r ⟨hl,le_rfl⟩) (sub_nonneg.mpr hl)
    rwa [mul_max_of_nonneg _ _ (sub_nonneg.mpr hl),mul_zero,← add_zero (max _ _)] at he
  | succ n ih =>
    rw [price_join]
    have ha : l ≤ (l+r)/2 := by linarith
    have hb : (l+r)/2 ≤ r := by linarith
    linarith only [ih ha (fun _ hv => h _ ⟨hv.1,hv.2.trans hb⟩),
       ih hb (fun _ hv => h _ ⟨ha.trans hv.1,hv.2⟩)]

theorem price_pos (f : ℝ → ℝ) (n : ℕ) (hl : l ≤ r) : 0 ≤ price f n l r := by
  simpa only [mul_zero] using price_floor (d := 0) f n hl (fun _ _ => le_max_right _ _)

theorem price_local (f : ℝ → ℝ) (N k : ℕ) (hu : u ∈ Set.Icc l r)
    (hw : (r-l)/2^N < ρ) (h : ∀ v, |v-u| < ρ → d ≤ f v) :
    (r-l)/2^N * d ≤ price f (k+N) l r := by
  induction N generalizing l r with
  | zero =>
    rw [pow_zero,div_one] at hw ⊢
    refine price_floor _ _ (hu.1.trans hu.2) fun v hv => le_trans (h v ?_) (le_max_left _ _)
    rw [abs_lt]
    constructor <;> linarith only [hw,hu.1,hu.2,hv.1,hv.2]
  | succ N ih =>
    rw [← Nat.add_assoc k N 1,price_join]
    have ha : l ≤ (l+r)/2 := by linarith only [hu.1,hu.2]
    have hb : (l+r)/2 ≤ r := by linarith only [hu.1,hu.2]
    rcases le_total u ((l+r)/2) with h₁|h₁
    · rw [show (r-l)/2^(N+1) = ((l+r)/2-l)/2^N by rw [pow_succ]; ring] at hw ⊢
      exact (ih ⟨hu.1,h₁⟩ hw).trans (le_add_of_nonneg_right (price_pos _ _ hb))
    · rw [show (r-l)/2^(N+1) = (r-(l+r)/2)/2^N by rw [pow_succ]; ring] at hw ⊢
      exact (ih ⟨h₁,hu.2⟩ hw).trans (le_add_of_nonneg_left (price_pos _ _ ha))

theorem zero_of_sweep (f : ℝ → ℝ) (n : ℕ) (hl : l ≤ r) (h : d ≤ sweep f n l r) :
    price (fun u => d - f u) n l r = 0 := by
  induction n generalizing l r with
  | zero =>
    rw [sweep,lower_eq] at h
    simp only [price,GreenQuatGuard.read,add_zero]
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl)
      (sub_nonpos.mpr (le_min_iff.mp h).2))
  | succ n ih =>
    rw [sweep,lower_eq,le_min_iff] at h
    rw [price_join,ih (by linarith) h.1,ih (by linarith) h.2,add_zero]

/-- Uniform in sparse choices. L can be anywhere above the tested
square threshold. The tolerance is chosen before depth or deletions. -/
theorem area_certify (s : Scale q P) (g : Gal(K/ℚ)) {T : ℝ} (hT : 0 < T) (hl : l < r) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      ∀ R : Choices, (∀ v, sparse s (exp v) (R v)) → ∀ L : ℝ, T^2 ≤ L →
      price (fun v => L-response s g R v) n l r ≤ τ →
      ∀ u ∈ Set.Icc l r, base K q + T ≤ reading s g (exp u) := by
  by_cases hi : ∀ u ∈ Set.Icc l r, base K q + T ≤ reading s g (exp u)
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ _ _ _ => hi
  push Not at hi
  obtain ⟨u,hu,hlo⟩ := hi
  let B := max (reading s g (exp u)-base K q) 0
  have hb : B < T := max_lt (by linarith only [hlo]) hT
  obtain ⟨t,hbt,ht⟩ := exists_between hb
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) hbt
  have hd := sub_pos.mpr (pow_lt_pow_left₀ ht ht0.le (show (2:ℕ) ≠ 0 by decide))
  obtain ⟨ε,hε,near⟩ := Metric.eventually_nhds_iff.mp (local_upper s g u)
  have hmesh : Tendsto (fun n : ℕ => (r-l)/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨N,hN⟩ := (hmesh.eventually (gt_mem_nhds hε)).exists
  have cost := mul_pos (div_pos (sub_pos.mpr hl) (pow_pos (by norm_num : (0:ℝ)<2) N)) hd
  filter_upwards [(show ∀ᶠ τ : ℝ in 𝓝[>] 0, τ < (r-l)/2^N*(T^2-t^2) from
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds cost))] with τ hτ
  filter_upwards [eventually_ge_atTop N] with n hn R hR L hL he
  have hw (v : ℝ) (hv : |v-u| < ε) : T^2-t^2 ≤ L-response s g R v := by
    have hu' := near (y := v) (by rwa [Real.dist_eq])
    have hs : response s g R v < t^2 := by
      by_contra! h
      have hh := signed ht0 h (hR v)
      have hm := lt_of_le_of_lt (le_max_left _ _) hbt
      linarith only [hm,hh,hu']
    linarith only [hs,hL]
  have hp := price_local (fun v => L-response s g R v) N (n-N) hu hN hw
  rw [Nat.sub_add_cancel hn] at hp
  exact False.elim (hτ.not_ge (hp.trans he))

#print axioms price_floor
#print axioms price_pos
#print axioms price_local
#print axioms zero_of_sweep
#print axioms area_certify
end GreenGrid.Direct
