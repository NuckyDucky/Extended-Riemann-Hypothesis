import GreenMixBasic

/-! Exact gain and damage of a signed correction, before clipping. -/
noncomputable section
namespace GreenMix.Balance
open FieldTarget DyadicPrimeWindow GreenFieldEnergy GreenWaveCell Finset

def gain (x d : ℝ) := min (max x 0) (max d 0)
def damage (x d : ℝ) := max (max (-d) 0 - max (-x) 0) 0

theorem cell (x d : ℝ) : max (x-d) 0 = max x 0 - gain x d + damage x d := by
  unfold gain damage
  grind

def total (r : ℝ → ℝ → ℝ) (f D : ℕ → ℝ) (U V : ℝ) :=
  ∑ i ∈ s U V, h U V i * r (f i) (D i)

theorem window (f D : ℕ → ℝ) (U V : ℝ) :
    pos (fun i => f i - D i) U V =
      pos f U V - total gain f D U V + total damage f D U V := by
  simp only [pos,cell_price,total,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e (x : ℝ) : max (h U V i * x) 0 = h U V i * max x 0 := by
    rw [mul_max_of_nonneg _ _ (h_nonneg U V i),mul_zero]
  rw [e,e,cell,mul_add,mul_sub]

def Paid (f D : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, 0 ≤ U ∧
    pos f U ((1+δ)*U) + total damage f D U ((1+δ)*U) ≤
      Real.exp (κ*U) + total gain f D U ((1+δ)*U)

theorem criterion (f D : ℕ → ℝ) :
    CofinalPositiveCellArea (fun i => f i - D i) ↔ Paid f D := by
  have e (U V B : ℝ) : positiveAreaCellSum (fun i => f i-D i) (1/2) U V ≤ B ↔
      pos f U V + total damage f D U V ≤ B + total gain f D U V := by
    change pos _ U V ≤ B ↔ _
    rw [window]
    constructor <;> intro h <;> linarith
  simp only [CofinalPositiveCellArea,Paid,e]

variable (K L M : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Field M] [NumberField M]

def mix (a : ℝ) (i : ℕ) := a * centeredSplitPrimeCellScore L i +
    (1-a) * centeredSplitPrimeCellScore M i

def correction (a : ℝ) (i : ℕ) := centeredSplitPrimeCellScore K i - mix L M a i

theorem fields (a : ℝ) :
    CofinalPositiveCellArea (mix L M a) ↔
    Paid (centeredSplitPrimeCellScore K) (correction K L M a) := by
  simpa only [correction,sub_sub_cancel] using
    criterion (centeredSplitPrimeCellScore K) (correction K L M a)

theorem pair :
    CofinalPositiveCellArea (fun i =>
      (centeredSplitPrimeCellScore L i + centeredSplitPrimeCellScore M i)/2) ↔
    Paid (centeredSplitPrimeCellScore K) (fun i => centeredSplitPrimeCellScore K i -
      (centeredSplitPrimeCellScore L i + centeredSplitPrimeCellScore M i)/2) := by
  simpa only [sub_sub_cancel] using criterion (centeredSplitPrimeCellScore K)
    (fun i => centeredSplitPrimeCellScore K i -
      (centeredSplitPrimeCellScore L i + centeredSplitPrimeCellScore M i)/2)

/-- Four common class masses in order ++, +-, -+, --. -/
theorem classes (i : ℕ) (a b d pp pn np nn : ℝ)
    (hk : centeredSplitPrimeCellScore K i = b - d*(pp+pn+np+nn))
    (hl : centeredSplitPrimeCellScore L i = b - 2*d*(pp+pn))
    (hm : centeredSplitPrimeCellScore M i = b - 2*d*(pp+np)) :
    correction K L M a i = d * (pp - nn + (2*a-1)*(pn-np)) := by
  rw [correction,mix,hk,hl,hm]
  ring

#print axioms cell
#print axioms window
#print axioms criterion
#print axioms fields
#print axioms pair
#print axioms classes
end GreenMix.Balance

