import GreenFieldEnergy

noncomputable section
namespace GreenFixedCylinder
open GreenWaveCell GreenFieldEnergy Real Finset FieldTarget DyadicPrimeWindow
open private clippedLogEndpoint from DyadicCellArea

def z (U u : ℝ) := 1 - exp ((U-u)/2)
def edge (U V : ℝ) (i : ℕ) := z U (clippedLogEndpoint U V i)
def dz (U V : ℝ) (i : ℕ) := edge U V (i+1) - edge U V i

theorem edge_range (U V : ℝ) (i : ℕ) : edge U V i ∈ Set.Ico (0:ℝ) 1 := by
  have he : U ≤ clippedLogEndpoint U V i := le_max_left _ _
  unfold edge z
  exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)), sub_lt_self _ (exp_pos _)⟩

theorem width (U V : ℝ) (i : ℕ) : h U V i = 2 * exp (-U/2) * dz U V i := by
  have e (x : ℝ) : exp (-U/2) * exp ((U-x)/2) = exp (-(1/2:ℝ)*x) := by
    rw [← exp_add]; congr 1; ring
  unfold h dz edge z
  rw [← e,← e (clippedLogEndpoint U V (i+1))]
  ring

theorem nonneg (U V : ℝ) (i : ℕ) : 0 ≤ dz U V i := by
  have hh := h_nonneg U V i
  rw [width] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity)

theorem total (U V : ℝ) : ∑ i ∈ s U V, dz U V i ≤ 1 := by
  rcases le_total ⌊exp U⌋₊ ⌈exp V⌉₊ with hl|hr
  · unfold dz
    rw [s,sum_Ico_eq_sub _ hl,sum_range_sub,sum_range_sub]
    linarith only [(edge_range U V ⌊exp U⌋₊).1,(edge_range U V ⌈exp V⌉₊).2]
  · simp [s,Finset.Ico_eq_empty_of_le hr]

theorem compressed (f : ℕ → ℝ) (U V : ℝ) :
    pos f U V = 2*exp (-U/2) * ∑ i ∈ s U V, dz U V i * max (f i) 0 := by
  rw [pos,cell_price,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,← width,mul_max_of_nonneg _ _ (h_nonneg U V i),mul_zero]

theorem excess (f : ℕ → ℝ) (U V : ℝ) {A : ℝ} (ha : 0 ≤ A) :
    pos f U V ≤ 2*exp (-U/2) * (A + ∑ i ∈ s U V, dz U V i * max (f i-A) 0) := by
  rw [compressed]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb : (∑ i ∈ s U V, dz U V i) * A ≤ A := by
    simpa using mul_le_mul_of_nonneg_right (total U V) ha
  apply le_trans _ (add_le_add_left hb _)
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (nonneg U V i)
  exact max_le (by linarith [le_max_left (f i-A) 0])
    (add_nonneg ha (le_max_right _ _))

theorem above (f : ℕ → ℝ) {A U V : ℝ} (ha : 0 ≤ A)
    (hp : 2*exp (-U/2)*A < pos f U V) :
    ∃ i ∈ s U V, 0 < dz U V i ∧ A < f i := by
  by_contra! bad
  have he := excess f U V ha
  have hz : ∑ i ∈ s U V, dz U V i * max (f i-A) 0 = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rcases (nonneg U V i).eq_or_lt with h0|h0
    · rw [← h0,zero_mul]
    · rw [max_eq_right (sub_nonpos.mpr (bad i hi h0)),mul_zero]
  rw [hz,add_zero] at he
  exact hp.not_ge he

theorem peak (f : ℕ → ℝ) {κ U V : ℝ} (hp : exp (κ*U) < pos f U V) :
    ∃ i ∈ s U V, 0 < dz U V i ∧ exp ((1/2+κ)*U)/2 < f i := by
  apply above f (by positivity)
  rw [show 2*exp (-U/2)*(exp ((1/2+κ)*U)/2) = exp (-U/2)*exp ((1/2+κ)*U) by ring,
    ← exp_add,show -U/2+(1/2+κ)*U = κ*U by ring]
  exact hp

#print axioms edge_range
#print axioms width
#print axioms nonneg
#print axioms total
#print axioms compressed
#print axioms excess
#print axioms above
#print axioms peak
end GreenFixedCylinder
