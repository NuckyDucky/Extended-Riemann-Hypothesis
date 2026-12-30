import GreenFixedCharge
import GreenFixedDrift

/-! A single cutoff works against every allowed choice of past readings.
The endpoints and their clipped widths stay fixed when the readings move. -/
noncomputable section
namespace GreenFixedCommon
open FieldTarget Finset Real GreenFixedMotion GreenFixedRun GreenFixedMany
open GreenFixedCharge GreenFixedSuffix GreenFixedDrift GreenWaveCell
variable (L : Type) [Field L] [NumberField L] {κ δ u : ℝ}

def Reach (κ δ u : ℝ) (g : ℕ → ℕ) : Prop :=
  ∀ i ∈ ends L κ δ u, g i ≤ i ∧ i - g i ≤ steps L κ u

def sample (κ δ u : ℝ) (k : ℕ) (g : ℕ → ℕ) :=
  ∑ i ∈ ends L κ δ u, weights δ u i * deficit L (g i) k

def retained (κ δ u : ℝ) (k : ℕ) :=
  ∑ i ∈ ends L κ δ u, weights δ u i *
    (deficit L i k - loss L (steps L κ u) i k)

theorem floor_three (hu : 2 ≤ u) : 3 ≤ ⌊exp u⌋₊ :=
  Nat.le_floor (by push_cast; linarith [Real.add_one_le_exp u])

theorem robust (hk : 0 < κ) (hd : 0 < δ) (hu : 2 ≤ u) (hp : Bad L κ δ u) :
    exp (κ*u)/8 < ∑ k ∈ range (top δ u), step k * retained L κ δ u k := by
  have h0 : 0 ≤ u := by linarith
  have hs (i) (hi : i ∈ ends L κ δ u) : 3 ≤ i ∧ i ≤ top δ u := by
    obtain ⟨a,b⟩ := mem_Ico.mp (mem_filter.mp hi).1
    exact ⟨(floor_three (u := u+1) (by linarith)).trans a,b.le⟩
  have he := common_eq L _ (weights δ u) hs
  have hm : exp (κ*u)/4 < ∑ i ∈ ends L κ δ u, weights δ u i *
      centeredSplitPrimeCellScore L i := mass L hk hd h0 hp
  have hl : (∑ k ∈ range (top δ u), step k * ∑ i ∈ ends L κ δ u,
      weights δ u i * loss L (steps L κ u) i k) ≤ exp (κ*u)/8 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine le_trans (sum_le_sum ?_) (small_sum L κ hd h0)
    intro i hi
    simp_rw [mul_left_comm (step _) (weights δ u i)]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (weighted L _ (hs i hi).1 (hs i hi).2)
      (h_nonneg _ _ _)
  simp only [retained,mul_sub,sum_sub_distrib]
  linarith only [hm,he,hl]

theorem common (hk : 0 < κ) (hk' : κ < 1/2) (hd : 0 < δ) (hu : 2 ≤ u)
    (ht : (2+δ)/δ ≤ u) (hp : Bad L κ δ u) :
    ∃ k < top δ u, (k = 0 ∨ ⌊exp u⌋₊/2+1 ≤ k) ∧
      ∀ g : ℕ → ℕ, Reach L κ δ u g →
        exp (κ*u)/8 / log (top δ u) < sample L κ δ u k g := by
  have h0 : 0 ≤ u := by linarith
  have hm : 3 ≤ top δ u :=
    (floor_three (u := stop δ u) (by unfold stop; nlinarith)).trans (Nat.floor_le_ceil _)
  obtain ⟨k,hkM,hv⟩ := GreenFixedSuffix.select hm _ (robust L hk hd hu hp)
  let j := if k < ⌊exp u⌋₊/2+1 then 0 else k
  refine ⟨j, by unfold j; split <;> omega, by unfold j; split <;> omega, ?_⟩
  intro g hg
  refine hv.trans_le (sum_le_sum ?_)
  intro i hi
  obtain ⟨hg₁,hg₂⟩ := hg i hi
  have hh := ((whole L hk' hd h0 ht hi).2 _ hg₂).1
  rw [show i-(i-g i) = g i by omega] at hh
  have hg₃ := (mem_Ico.mp hh).1
  have he : deficit L (g i) j = deficit L (g i) k := by
    unfold j
    split
    · exact (initial L hg₃ (by assumption)).symm
    · rfl
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (h_nonneg _ _ _)
  linarith only [GreenFixedDrift.history L k ((floor_three hu).trans hg₃) hg₁ hg₂]

#print axioms floor_three
#print axioms robust
#print axioms common
end GreenFixedCommon
