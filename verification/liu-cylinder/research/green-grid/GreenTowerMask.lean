import GreenFixedVerdict

/-! Motion on any set chosen before the histories. At cutoff zero the
initial identical cutoffs pay for the motion with an extra log factor. -/
noncomputable section
namespace GreenTowerMask
open FieldTarget Finset Real GreenWaveCell GreenFixedMotion GreenFixedRun
open GreenFixedCharge GreenFixedSuffix GreenFixedDrift GreenFixedAverage
open GreenFixedCommon GreenWordWeight
variable (L : Type) [Field L] [NumberField L] {κ δ u : ℝ} {T : Finset ℕ}

/-- The full-window calculation of GreenFixedCharge.small_sum, restricted to T. -/
theorem drift (κ : ℝ) (hd : 0 < δ) (hu : 0 ≤ u) (hT : T ⊆ s (u+1) (stop δ u)) :
    (∑ i ∈ T, weights δ u i *
        (variation L (steps L κ u) i + 2*(steps L κ u:ℝ))) ≤ exp (κ*u)/8 := by
  let Q := steps L κ u
  let S := s (u+1) (stop δ u)
  have hr := rate_pos L
  have hQ : (Q:ℝ) * (100*(rate L+1)) ≤ exp ((1/2+κ)*u) :=
    (le_div_iff₀ (by positivity : (0:ℝ)<100*(rate L+1))).mp (Nat.floor_le (by positivity))
  have hw : ∑ i ∈ S, weights δ u i ≤ 2*exp (-(u+1)/2) := width_total _ _
  have hc : (∑ i ∈ S, weights δ u i * variation L Q i) ≤ charge L Q (u+1) :=
    integrated L Q (by linarith) (by unfold stop; nlinarith)
  have h₁ : charge L Q (u+1) * exp (u/2) ≤ 3 * rate L * Q := by
    have hh := GreenWordInterior.root_lower hu
    have hp := (exp_pos _).trans_le hh
    unfold charge
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3 * rate L * Q / GreenWordWeight.root ⌊exp (u+1)⌋₊)).trans_eq
      (div_mul_cancel₀ _ hp.ne')
  have h₂ : (∑ i ∈ S, weights δ u i) * exp (u/2) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_right hw (exp_pos _).le).trans ?_
    rw [mul_assoc,← exp_add]
    exact mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith))
  have h₃ : (∑ i ∈ S, weights δ u i * (variation L Q i + 2*(Q:ℝ))) ≤ exp (κ*u)/8 := by
    simp only [mul_add,sum_add_distrib,← sum_mul]
    apply le_of_mul_le_mul_right _ (exp_pos (u/2))
    rw [div_mul_eq_mul_div,← exp_add,show κ*u+u/2 = (1/2+κ)*u by ring]
    have h₄ := (mul_le_mul_of_nonneg_right hc (exp_pos (u/2)).le).trans h₁
    have h₅ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) Q)
    nlinarith only [hQ,h₄,h₅,Nat.cast_nonneg (α := ℝ) Q,mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) Q)]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (hT) ?_) h₃
  intro i _ _
  exact mul_nonneg (h_nonneg _ _ _) (add_nonneg (vpos _ _ _) (by positivity))

def permitted (κ u : ℝ) (T : Finset ℕ) (g : ℕ → ℕ) :=
  ∀ i ∈ T, g i ≤ i ∧ i-g i ≤ steps L κ u

theorem prior_index (hk : κ < 1/2) (hd : 0 < δ) (hu : 2 ≤ u)
    (ht : (2+δ)/δ ≤ u) (hT : T ⊆ s (u+1) (stop δ u))
    {g : ℕ → ℕ} (hg : permitted L κ u T g) {i : ℕ} (hi : i ∈ T) :
    ⌊exp u⌋₊ ≤ g i := by
  have hp := (GreenWordInterior.inside hk hd (by linarith : 0 ≤ u) ht (hT hi)).1
  have hq := small L κ u
  have hx := (hg i hi).2
  omega

def initialCount (u : ℝ) := ⌊exp u⌋₊/2+1

theorem zero_cost (hk : κ < 1/2) (hd : 0 < δ) (hu : 2 ≤ u)
    (ht : (2+δ)/δ ≤ u) (hT : T ⊆ s (u+1) (stop δ u))
    {g : ℕ → ℕ} (hg : permitted L κ u T g) :
    log (initialCount u) * ((∑ i ∈ T, weights δ u i * deficit L i 0) -
      ∑ i ∈ T, weights δ u i * deficit L (g i) 0) ≤ exp (κ*u)/8 := by
  rw [← sum_sub_distrib,mul_sum]
  refine (sum_le_sum ?_).trans (drift L κ hd (by linarith) hT)
  intro i hi
  obtain ⟨hji,hq⟩ := hg i hi
  have hj := prior_index L hk hd hu ht hT hg hi
  have hj3 := (floor_three hu).trans hj
  have him : i ≤ top δ u := (mem_Ico.mp (hT hi)).2.le
  have hni : initialCount u ≤ i := by unfold initialCount; omega
  rw [← mul_sub,mul_left_comm,← telescope,sum_mul]
  apply mul_le_mul_of_nonneg_left _ (h_nonneg _ _ _)
  refine le_trans ?_ (weighted L (steps L κ u) (hj3.trans hji) him)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (hni.trans him))
    (fun k _ _ => mul_nonneg (step_nonneg k) (GreenFixedDrift.nonneg _ _ _ _)))
  refine sum_le_sum fun k hm => ?_
  have hkm := mem_range.mp hm
  unfold initialCount at hkm
  rw [← initial L (hj.trans hji) hkm,← initial L hj hkm]
  exact mul_le_mul_of_nonneg_left (GreenFixedDrift.history L k hj3 hji hq) (step_nonneg _)

def adaptive (δ u : ℝ) (T : Finset ℕ) (G : ℕ → ℕ → ℕ) :=
  ∑ k ∈ range (top δ u), step k * ∑ i ∈ T, weights δ u i * deficit L (G k i) k

theorem adaptive_cost (hk : κ < 1/2) (hd : 0 < δ) (hu : 2 ≤ u)
    (ht : (2+δ)/δ ≤ u) (hT : T ⊆ s (u+1) (stop δ u))
    {G : ℕ → ℕ → ℕ} (hg : ∀ k < top δ u, permitted L κ u T (G k)) :
    (∑ i ∈ T, weights δ u i * centeredSplitPrimeCellScore L i) -
      adaptive L δ u T G ≤ exp (κ*u)/8 := by
  have hs (i) (hi : i ∈ T) : 3 ≤ i ∧ i ≤ top δ u := by
    obtain ⟨a,b⟩ := mem_Ico.mp (hT hi)
    exact ⟨(floor_three (u := u+1) (by linarith)).trans a,b.le⟩
  rw [common_eq L T (weights δ u) hs,adaptive,← sum_sub_distrib]
  simp only [← mul_sub,← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  refine (sum_le_sum ?_).trans (drift L κ hd (by linarith) hT)
  intro i hi
  simp_rw [mul_left_comm (step _) (weights δ u i)]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (h_nonneg _ _ _)
  refine le_trans ?_ (weighted L (steps L κ u) (hs i hi).1 (hs i hi).2)
  refine sum_le_sum fun k hm => ?_
  have hkg := hg k (mem_range.mp hm)
  obtain ⟨hji,hq⟩ := hkg i hi
  have hj := (floor_three hu).trans (prior_index L hk hd hu ht hT hkg hi)
  exact mul_le_mul_of_nonneg_left (GreenFixedDrift.history L k hj hji hq) (step_nonneg _)

#print axioms drift
#print axioms prior_index
#print axioms zero_cost
#print axioms adaptive_cost
end GreenTowerMask
