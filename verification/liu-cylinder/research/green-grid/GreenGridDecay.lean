import GreenGridPower
import GreenGridScale
import GreenGridStrip
import FieldPolynomial

/-! Transfer from one value of J to the positive part on the progression.
No bound at the critical line or on a family of strips is required. -/
noncomputable section
namespace GreenGrid
open Filter FieldTarget FieldTarget.PrimePairs GreenWordWeight Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Topology

def Decay (F : Type) [Field F] [NumberField F] (r : ℕ) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, tail F n r ≤ C * (n:ℝ)^(-p)

variable {F : Type} [Field F] [NumberField F] {J r : ℕ} {p ε : ℝ}

theorem Decay.tends (hd : Decay F r p) (hp : 0 < p) :
    Tendsto (fun n => tail F n r) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := hd
  have hlim : Tendsto (fun n : ℕ => C * (n:ℝ)^(-p)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ h
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  apply sum_nonneg
  intro i hi
  have hpos : 0 < i := (pow_pos (show 0 < n from hn) 2).trans_le (mem_Ico.mp (mem_filter.mp hi).1).1
  have hw := cap_nonneg hpos i
  rw [cap,max_self] at hw
  exact mul_nonneg hw (le_max_right _ _)

theorem Decay.one (hd : Decay F r p) (hp : 0 < p) : BoundedTail F r 1 := by
  intro N
  exact ((eventually_ge_atTop N).and ((hd.tends hp).eventually (ge_mem_nhds one_pos))).exists

variable [IsGalois ℚ F]

theorem decay_of_pair (hJ : 100000 ≤ J) (guards : Pair F J) (hr : 1 ≤ r)
    (hcut : cutoff J < 1/2+ε) (he : ε < 1/2) :
    Decay F r (1 - (r:ℝ)*ε) := by
  obtain ⟨g,hg,_⟩ := existsContinuation F
  have hε : 0 < ε := by linarith [cutoff_gt J]
  obtain ⟨C,hC,M,hM⟩ := score_bound (cutoff_gt J).le (by linarith : cutoff J < 1)
    (fun {_} h => GreenGrid.clear hJ guards hg h) hg (FieldPolynomial.growth hg) ε hcut he
  refine ⟨C/ε, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (1:ℕ)] with n hn hn'
  rw [neg_sub]
  refine tail_power F hn' hr hC hε (by linarith) (fun i hi => ?_)
  have hni : n ≤ n^2 := by simpa using Nat.pow_le_pow_right hn' (by decide : 1 ≤ 2)
  exact (le_abs_self _).trans (hM i (hn.trans (hni.trans (mem_Ico.mp (mem_filter.mp hi).1).1)))

/-- One fixed pair pays for the cubic tail. -/
theorem cubic_of_pair (guards : Pair F 100000) : Decay F 3 (3920/3923) := by
  have h := decay_of_pair (le_refl _) guards (by decide : 1 ≤ 3)
    (ε := 1/3923) (by norm_num [cutoff]) (by norm_num)
  norm_num at h ⊢
  exact h

#print axioms Decay.tends
#print axioms Decay.one
#print axioms decay_of_pair
#print axioms cubic_of_pair
end GreenGrid
