import GreenWindowTensor

noncomputable section
namespace GreenStationary
open GreenWaveCell GreenWindowTensor PrimeHorn PrimeHorn.AllRanks FieldTarget Finset
open FieldTarget.Spire.Block (ink)
open private clippedLogEndpoint from DyadicCellArea

def T (U V : ℝ) := 2 * (Real.exp (-U/2) - Real.exp (-V/2))
def s (U V : ℝ) (i : ℕ) := T U (clippedLogEndpoint U V i) / T U V
def width (U V : ℝ) (i : ℕ) := s U V (i+1) - s U V i
def avg (U V : ℝ) (f : ℕ → ℝ) :=
  ∑ i ∈ GreenWaveCell.s U V, width U V i * f i

variable {U V : ℝ}

theorem pos (hv : U < V) : 0 < T U V :=
  mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))

theorem inside (hv : U < V) (i : ℕ) : s U V i ∈ Set.Icc (0 : ℝ) 1 := by
  have hl : U ≤ clippedLogEndpoint U V i := le_max_left _ _
  have hr : clippedLogEndpoint U V i ≤ V := max_le hv.le (min_le_left _ _)
  refine ⟨div_nonneg ?_ (pos hv).le, (div_le_one (pos hv)).mpr ?_⟩
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  · unfold T
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (Real.exp_le_exp.mpr (by linarith)) _) (by norm_num)

theorem start (hu : 0 ≤ U) (V : ℝ) : s U V ⌊Real.exp U⌋₊ = 0 := by
  have hp : 1 ≤ ⌊Real.exp U⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hu)
  have hp' : 0 < (⌊Real.exp U⌋₊ : ℝ) := by exact_mod_cast hp
  have he : clippedLogEndpoint U V ⌊Real.exp U⌋₊ = U :=
    max_eq_left ((min_le_right V _).trans
      ((Real.log_le_iff_le_exp hp').mpr (Nat.floor_le (Real.exp_nonneg U))))
  simp [s, he, T]

theorem finish (hv : U < V) : s U V ⌈Real.exp V⌉₊ = 1 := by
  have hp := (Real.exp_pos V).trans_le (Nat.le_ceil (Real.exp V))
  have he : clippedLogEndpoint U V ⌈Real.exp V⌉₊ = V := by
    unfold clippedLogEndpoint
    rw [min_eq_left ((Real.le_log_iff_exp_le hp).mpr (Nat.le_ceil _)), max_eq_right hv.le]
  rw [s, he, div_self (pos hv).ne']

theorem step (U V : ℝ) (i : ℕ) : width U V i = h U V i / T U V := by
  unfold width s
  rw [← sub_div]
  congr 1
  unfold h T
  simp only [show ∀ x : ℝ, -(1/2:ℝ)*x = -x/2 from fun x => by ring]
  ring

theorem nonneg (hv : U < V) (i : ℕ) : 0 ≤ width U V i := by
  rw [step]
  exact div_nonneg (h_nonneg _ _ _) (pos hv).le

theorem total (hu : 0 ≤ U) (hv : U < V) :
    ∑ i ∈ GreenWaveCell.s U V, width U V i = 1 := by
  have hle : ⌊Real.exp U⌋₊ ≤ ⌈Real.exp V⌉₊ := by
    exact_mod_cast (Nat.floor_le (Real.exp_nonneg U)).trans
      ((Real.exp_le_exp.mpr hv.le).trans (Nat.le_ceil (Real.exp V)))
  unfold GreenWaveCell.s width
  rw [sum_Ico_eq_sub _ hle, sum_range_sub, sum_range_sub, start hu, finish hv]
  ring

theorem rescale (hv : U < V) (f : ℕ → ℝ) :
    (∑ i ∈ GreenWaveCell.s U V, h U V i * f i) = T U V * avg U V f := by
  rw [avg, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [step, ← mul_assoc, mul_div_cancel₀ _ (pos hv).ne']

theorem paint (hv : U < V) :
    q U V = T U V • ink (avg U V (fun i => 1 + X i ^ 2))
      (avg U V (fun i => |X i|)) (avg U V X) := by
  unfold q raw mass net GreenSignFit.V GreenSignFit.D
  rw [rescale hv, rescale hv, rescale hv]
  ext <;> simp [ink] <;> ring

theorem price (P : PlaceChoices) (hu : 0 ≤ U) (hv : U < V) :
    area P U V = T U V * ((avg U V (fun i => |X i|) - |avg U V X|)/2) := by
  rw [read_area P hu hv.le]
  unfold mass net GreenSignFit.V GreenSignFit.D
  rw [rescale hv, rescale hv, abs_mul, abs_of_pos (pos hv)]
  ring

#print axioms pos
#print axioms inside
#print axioms start
#print axioms finish
#print axioms step
#print axioms nonneg
#print axioms total
#print axioms rescale
#print axioms paint
#print axioms price
end GreenStationary
