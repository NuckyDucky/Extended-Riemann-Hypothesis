import GreenFixedPaint
import GreenFixedMotion

/-! A single signed sum selected by the sign at a prior cell. A block may be
kept even when the true sign has changed. The loss is uniform in the partition. -/
noncomputable section
namespace GreenFixedBudget
open FieldTarget GreenWaveCell GreenFixedPaint GreenFixedMotion
open GreenFieldEnergy Finset GreenSquareSampling GreenReverseBudget
open DyadicPrimeWindow ArtinPrimitiveRootsConjecture
open scoped Classical

def linked (Q : ℕ) (g : ℕ → ℕ) (u v : ℝ) : Prop :=
  ∀ i ∈ s u v, g i ≤ i ∧ i - g i ≤ Q

def selected (f : ℕ → ℝ) (u v : ℝ) (g : ℕ → ℕ) :=
  (s u v).filter fun i => 0 < f (g i)
def reading (f : ℕ → ℝ) (u v : ℝ) (g : ℕ → ℕ) :=
  ∑ i ∈ selected f u v g, h u v i * f i

theorem band (f : ℕ → ℝ) (u v : ℝ) (g : ℕ → ℕ) :
    reading f u v g ≤ coarse f u v g ∧ coarse f u v g ≤ pos f u v := by
  have hm : ∀ i ∈ s u v, g i ∈ (s u v).image g := fun _ hi => mem_image_of_mem _ hi
  constructor
  · rw [reading,selected,sum_filter,← sum_fiberwise_of_maps_to hm,coarse]
    refine sum_le_sum fun k hk => ?_
    by_cases hp : 0 < f k
    · refine le_trans ?_ (le_max_left _ _)
      exact le_of_eq (sum_congr rfl fun i hi => ite_eq_left (by rwa [(mem_filter.mp hi).2]))
    · refine le_trans ?_ (le_max_right _ _)
      exact le_of_eq (sum_eq_zero fun i hi => ite_eq_right (by rwa [(mem_filter.mp hi).2]))
  · rw [pos,cell_price,← sum_fiberwise_of_maps_to hm,coarse]
    refine sum_le_sum fun k hk => max_le ?_ ?_
    · exact sum_le_sum fun i _ => le_max_left _ _
    · exact sum_nonneg fun i _ => le_max_right _ _

variable (L : Type) [Field L] [NumberField L]
local notation "f" => centeredSplitPrimeCellScore L

theorem bound {Q : ℕ} {g : ℕ → ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v)
    (hg : linked Q g u v) : pos f u v ≤ reading f u v g + charge L Q u := by
  refine le_trans ?_ (add_le_add le_rfl (integrated L Q hu hv))
  rw [pos,cell_price,reading,selected,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨ha,hb⟩ := hg i hi
  have hm := abs_le.mp (history L ha hb)
  have hw := h_nonneg u v i
  have hp := mul_nonneg hw (vpos L Q i)
  split
  · rename_i h
    exact max_le (le_add_of_nonneg_right hp)
      (by rw [← mul_add]; exact mul_nonneg hw (by linarith only [hm.1,h]))
  · rename_i h
    rw [zero_add]
    exact max_le (mul_le_mul_of_nonneg_left (by linarith only [hm.2,h]) hw) hp

theorem fees {Q : ℕ} {g : ℕ → ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v)
    (hg : linked Q g u v) (t : ℕ → GreenMeanTree.Tree)
    (ht : ∀ k ∈ (s u v).image g, Builds (fun i => h u v i * f i)
      ((s u v).filter (fun i => g i = k)) (t k)) :
    (∑ k ∈ (s u v).image g, GreenMeanTree.cost (t k)) ≤ charge L Q u := by
  linarith only [bound L hu hv hg,(band f u v g).1,fine_fees f u v g t ht]

theorem fixed_price {g : ℕ → ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v)
    (hg : linked (stride u) g u v) :
    pos f u v - 3 * rate L ≤ reading f u v g ∧
    reading f u v g ≤ coarse f u v g ∧ coarse f u v g ≤ pos f u v :=
  ⟨by linarith only [bound L hu hv hg,fixed L hu],band f u v g⟩

def Plan : Prop := ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ u ≥ t,
  0 ≤ u ∧ ∃ g : ℕ → ℕ, linked (stride u) g u ((1+δ)*u) ∧
    reading f u ((1+δ)*u) g ≤ Real.exp (κ*u)

theorem criterion : Plan L ↔ GreenFieldPulse.budget L := by
  rw [GreenFieldPulse.criterion]
  constructor
  · intro hd κ hk hk'
    have hp : 0 < κ/2 := by linarith
    obtain ⟨δ,hδ,h⟩ := hd (κ/2) hp (by linarith)
    refine ⟨δ,hδ,fun t => ?_⟩
    obtain ⟨u,hu,h0,g,hg,hr⟩ := h (max t (max (3*rate L) 2 / (κ/2)))
    obtain ⟨ht,hs⟩ := max_le_iff.mp hu
    have hle : max (3 * rate L) 2 ≤ Real.exp (κ/2*u) := by
      linarith only [(div_le_iff₀ hp).mp hs,Real.add_one_le_exp (κ/2*u)]
    obtain ⟨hc,h₂⟩ := max_le_iff.mp hle
    refine ⟨u,ht,h0,?_⟩
    change pos f u ((1+δ)*u) ≤ _
    rw [show κ*u = κ/2*u + κ/2*u by ring, Real.exp_add]
    have hv : u ≤ (1+δ)*u := by nlinarith
    linarith only [(fixed_price L h0 hv hg).1,hr,hc,
      mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (κ/2*u)).le]
  · intro ha κ hk hk'
    obtain ⟨δ,hδ,h⟩ := ha κ hk hk'
    refine ⟨δ,hδ,fun t => ?_⟩
    obtain ⟨u,hu,h0,hp⟩ := h t
    have hb := band f u ((1+δ)*u) id
    exact ⟨u,hu,h0,id,fun _ _ => by simp,hb.1.trans (hb.2.trans hp)⟩

theorem all_fields
    (hd : ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
      (∃ ζ : M, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] M) → Plan M)
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K :=
  GreenFieldPulse.all_fields (fun M _ _ _ hz hi => (criterion M).mp (hd M hz hi)) K

#print axioms band
#print axioms bound
#print axioms fees
#print axioms fixed_price
#print axioms criterion
#print axioms all_fields
end GreenFixedBudget
