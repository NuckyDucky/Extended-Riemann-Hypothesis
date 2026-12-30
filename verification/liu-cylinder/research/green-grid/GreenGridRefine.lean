import GreenGridDense

/-! A high recursive minimum certifies a whole interval once the
subdivision is sufficiently fine. Closed endpoints are allowed. -/
noncomputable section
namespace GreenGrid.Direct
open Real Filter NumberField Finset FieldTarget FieldTarget.PrimePairs AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

open scoped Topology

variable {s : Scale q P} {g : Gal(K/ℚ)} {l r u : ℝ}

set_option maxRecDepth 4096 in
/-- At a given point nearby active sets can only lose primes. -/
theorem local_subset (s : Scale q P) (u : ℝ) :
    ∀ᶠ v in 𝓝 u, active s (exp v) ⊆ active s (exp u) := by
  obtain ⟨B,hB⟩ := s.core.isCompact.bddAbove
  have hx : 0 < s.X := Scale.X_pos s
  let a := exp u / s.X / 2
  have ha : 0 < a := by unfold a; positivity
  have hh : a < exp u / s.X := half_lt_self (by positivity)
  have hc : Continuous (fun v : ℝ => exp v / s.X) := by fun_prop
  let hi : {p : Nat.Primes | p.val ≤ ⌊B/a⌋₊}.Finite :=
    (Set.finite_Iic _).preimage Nat.Primes.coe_nat_injective.injOn
  let I := hi.toFinset
  have fin : ∀ᶠ v in 𝓝 u, ∀ p ∈ I, p ∈ active s (exp v) → p ∈ active s (exp u) := by
    refine (eventually_all_finset I).mpr fun p _ => ?_
    by_cases hp : p ∈ active s (exp u)
    · exact Eventually.of_forall fun _ _ => hp
    have h0 : exp u / s.X * p.val ∉ s.core.carrier := fun h => hp (s.core.mem_primes.mpr h)
    have he := (hc.mul (continuous_const (y := (p.val:ℝ)))).continuousAt (x := u)
    filter_upwards [he.eventually (s.core.isCompact.isClosed.isOpen_compl.eventually_mem
      (show exp u / s.X * p.val ∈ s.core.carrierᶜ from h0))] with v hv hv'
    exact False.elim (hv (s.core.mem_primes.mp hv'))
  filter_upwards [fin,hc.continuousAt.eventually (Ioi_mem_nhds hh)] with v hv hge p hp
  apply hv p _ hp
  change a < exp v / s.X at hge
  have hbp : exp v / s.X * p.val ≤ B := hB (s.core.mem_primes.mp hp)
  have hpp : (p.val:ℝ) ≤ B/a := (le_div_iff₀' ha).mpr
    ((mul_le_mul_of_nonneg_right hge.le (Nat.cast_nonneg _)).trans hbp)
  exact hi.mem_toFinset.mpr (Nat.le_floor hpp)

theorem local_upper (s : Scale q P) (g : Gal(K/ℚ)) (u : ℝ) :
    ∀ᶠ v in 𝓝 u, reading s g (exp v) ≤ reading s g (exp u) :=
  (local_subset s u).mono fun _ hv =>
    sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => primeWeight_nonneg _ _)

/-- Descend into the child containing u. -/
theorem probe (f : ℝ → ℝ) (n : ℕ) (h : u ∈ Set.Icc l r) :
    ∃ v ∈ Set.Icc l r, |v-u| ≤ (r-l)/2^n ∧ sweep f n l r ≤ f v := by
  induction n generalizing l r with
  | zero =>
    refine ⟨l,⟨le_rfl,h.1.trans h.2⟩,?_,?_⟩
    · rw [pow_zero,div_one,abs_of_nonpos (sub_nonpos.mpr h.1)]
      linarith only [h.2]
    · rw [sweep,lower_eq]
      exact min_le_left _ _
  | succ n ih =>
    rw [sweep,lower_eq]
    have he : (r-l)/2^(n+1) = ((l+r)/2-l)/2^n := by rw [pow_succ]; ring
    rw [he]
    rcases le_total u ((l+r)/2) with hl|hr
    · obtain ⟨v,hv,hv',hf⟩ := ih (show u ∈ Set.Icc l ((l+r)/2) from ⟨h.1,hl⟩)
      exact ⟨v,⟨hv.1,by linarith only [hv.2,h.1,h.2]⟩,hv',(min_le_left _ _).trans hf⟩
    · obtain ⟨v,hv,hv',hf⟩ := ih (show u ∈ Set.Icc ((l+r)/2) r from ⟨hr,h.2⟩)
      rw [show (l+r)/2-l = r-(l+r)/2 by ring]
      exact ⟨v,⟨by linarith only [hv.1,h.1,h.2],hv.2⟩,hv',(min_le_right _ _).trans hf⟩

/-- At a surviving site, the sign test rules out the negative root. -/
theorem signed {T : ℝ} (hT : 0 < T) {R : Choices}
    (hr : T^2 ≤ response s g R u) (hR : sparse s (exp u) (R u)) :
    base K q + T ≤ reading s g (exp u) := by
  unfold response at hr
  split at hr
  next h =>
    have hn : 0 ≤ selected (active s (exp u)) (R u) (primeWeight g⁻¹) :=
      sum_nonneg fun _ _ => mul_nonneg (primeWeight_nonneg _ _)
        (sum_nonneg fun _ _ => primeWeight_nonneg _ _)
    have he := split_rows (g := g) hR
    by_contra! low
    have lt := pow_lt_pow_left₀ (show reading s g (exp u) - base K q < T by linarith)
      (sub_nonneg.mpr h.le) (show (2:ℕ) ≠ 0 by decide)
    linarith only [lt,hr,he,hn]
  next => exact False.elim ((pow_pos hT 2).not_ge hr)

/-- The depth bound is independent of all sparse selections. -/
theorem certify (s : Scale q P) (g : Gal(K/ℚ)) {T : ℝ} (hT : 0 < T) (l r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ R : Choices, (∀ v, sparse s (exp v) (R v)) →
      T^2 ≤ sweep (response s g R) n l r →
      ∀ u ∈ Set.Icc l r, base K q + T ≤ reading s g (exp u) := by
  by_cases hi : ∀ u ∈ Set.Icc l r, base K q + T ≤ reading s g (exp u)
  · exact Eventually.of_forall fun _ _ _ _ => hi
  push Not at hi
  obtain ⟨u,hu,hlo⟩ := hi
  obtain ⟨ε,hε,near⟩ := Metric.eventually_nhds_iff.mp (local_upper s g u)
  have ht : Tendsto (fun n : ℕ => (r-l)/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn R hR hs
  obtain ⟨v,_,hv,hv'⟩ := probe (response s g R) n hu
  have hh := near (y := v) (by rw [Real.dist_eq]; exact hv.trans_lt hn)
  exact False.elim (hlo.not_ge ((signed hT (hs.trans hv') (hR v)).trans hh))

#print axioms local_subset
#print axioms local_upper
#print axioms probe
#print axioms signed
#print axioms certify
end GreenGrid.Direct
