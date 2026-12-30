import GreenFixedCommon
import GreenFieldVerdict

/-! The full signed sum admits a different history at every cutoff. -/
noncomputable section
namespace GreenFixedAverage
open FieldTarget Finset Real GreenFixedRun GreenFixedMany GreenFixedCommon
open GreenFixedCharge GreenFixedSuffix GreenWaveCell GreenFieldEnergy
variable (L : Type) [Field L] [NumberField L] {κ δ u : ℝ}

def Allowed (κ δ u : ℝ) (G : ℕ → ℕ → ℕ) :=
  ∀ k < top δ u, Reach L κ δ u (G k)

def total (κ δ u : ℝ) (G : ℕ → ℕ → ℕ) :=
  ∑ k ∈ range (top δ u), step k * sample L κ δ u k (G k)

theorem step_nonneg (k : ℕ) : 0 ≤ step k := by
  unfold step
  cases k with
  | zero => simp
  | succ j => exact sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _))

theorem lower (hk : 0 < κ) (hk' : κ < 1/2) (hd : 0 < δ) (hu : 2 ≤ u)
    (ht : (2+δ)/δ ≤ u) (hp : Bad L κ δ u)
    (G : ℕ → ℕ → ℕ) (hg : Allowed L κ δ u G) :
    exp (κ*u)/8 < total L κ δ u G := by
  refine (robust L hk hd hu hp).trans_le (sum_le_sum fun k hkm => ?_)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (step_nonneg k)
  obtain ⟨a,b⟩ := hg k (mem_range.mp hkm) i hi
  have hh := ((whole L hk' hd (by linarith) ht hi).2 _ b).1
  rw [show i-(i-G k i) = G k i by omega] at hh
  apply mul_le_mul_of_nonneg_left _ (h_nonneg _ _ _)
  linarith only [GreenFixedDrift.history L k
    ((floor_three hu).trans (mem_Ico.mp hh).1) a b]

theorem now (κ δ : ℝ) (hu : 2 ≤ u) :
    total L κ δ u (fun _ => id) ≤ pos (centeredSplitPrimeCellScore L) (u+1) (stop δ u) := by
  have hs (i) (hi : i ∈ ends L κ δ u) : 3 ≤ i ∧ i ≤ top δ u := by
    obtain ⟨a,b⟩ := mem_Ico.mp (mem_filter.mp hi).1
    exact ⟨(floor_three (u := u+1) (by linarith)).trans a,b.le⟩
  unfold total sample
  simp only [id_eq]
  rw [← common_eq L _ (weights δ u) hs]
  rw [pos,GreenWaveCell.cell_price]
  have he : ends L κ δ u ⊆ s (u+1) (stop δ u) := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => le_max_right _ _))
  exact sum_le_sum fun _ _ => le_max_left _ _

def Plan : Prop := ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ u ≥ t,
  ∃ G : ℕ → ℕ → ℕ, Allowed L κ δ u G ∧ total L κ δ u G ≤ exp (κ*u)/8

theorem eventual_bad (hd : 0 < δ)
    (h : ∀ ε > (0:ℝ), ∃ t : ℝ, ∀ a ≥ t,
      GreenFieldPulse.limit L a ((1+ε)*a) (exp (κ*a)) < GreenFieldPulse.pairs L a ((1+ε)*a)) :
    ∃ t : ℝ, ∀ u ≥ t, 2 ≤ u ∧ (2+δ)/δ ≤ u ∧ Bad L κ δ u := by
  obtain ⟨t,ht⟩ := h (δ/2) (by positivity)
  refine ⟨max t (max 2 ((2+δ)/δ)),fun u hu => ?_⟩
  obtain ⟨hu₁,hu₂⟩ := max_le_iff.mp hu
  obtain ⟨ha,hb⟩ := max_le_iff.mp hu₂
  refine ⟨ha,hb,lt_of_not_ge fun hh => ?_⟩
  exact (ht (u+1) (by linarith)).not_ge ((GreenFieldPulse.test L _ _ (exp_pos _)).mp hh)

theorem criterion : Plan L ↔ GreenFieldPulse.budget L := by
  constructor
  · intro p
    by_contra h
    obtain ⟨κ,hk,hk',h⟩ := (GreenFieldVerdict.persistent_iff L).mpr h
    obtain ⟨δ,hd,q⟩ := p κ hk hk'
    obtain ⟨t,ht⟩ := eventual_bad L hd h
    obtain ⟨u,hu,G,hg,hg'⟩ := q t
    obtain ⟨ha,hb,hp⟩ := ht u hu
    exact (lower L hk hk' hd ha hb hp G hg).not_ge hg'
  · intro p κ hk hk'
    have hn : 0 < κ/2 := by linarith
    obtain ⟨δ,hd,q⟩ := p (κ/2) hn (by linarith)
    refine ⟨2*δ,by positivity,fun t => ?_⟩
    obtain ⟨a,ha,_,hp⟩ := q (max (t+1) (max 3 (2+7/(κ/2))))
    obtain ⟨ht,ha⟩ := max_le_iff.mp ha
    obtain ⟨h₃,h₇⟩ := max_le_iff.mp ha
    refine ⟨a-1,by linarith,fun _ => id,fun _ _ _ _ => by simp,?_⟩
    apply le_trans (now L κ (2*δ) (by linarith))
    unfold stop
    rw [sub_add_cancel,show 2*δ/2 = δ by ring]
    apply le_trans ((GreenFieldPulse.test L _ _ (exp_pos _)).mpr hp)
    have hx : 8 ≤ exp (κ/2*(a-2)) := by
      linarith only [Real.add_one_le_exp (κ/2*(a-2)),
        (div_le_iff₀ hn).mp (show 7/(κ/2) ≤ a-2 by linarith)]
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<8),
      show κ*(a-1) = κ/2*a + κ/2*(a-2) by ring,exp_add]
    exact mul_le_mul_of_nonneg_left hx (exp_pos _).le

#print axioms step_nonneg
#print axioms lower
#print axioms now
#print axioms eventual_bad
#print axioms criterion
end GreenFixedAverage
