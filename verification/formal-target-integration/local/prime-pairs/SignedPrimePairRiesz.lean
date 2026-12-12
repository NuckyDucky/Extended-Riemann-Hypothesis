import SignedPrimePairReadings

/-! Four endpoint readings recover a normalized signed mean of all the
dyadic shells in [2a,2b). No size estimate on the signed mean is assumed. -/
namespace FieldTarget.PrimePairs
open Finset LiuTauCetiCeiling
open scoped Classical
noncomputable section

def invStep (n : ℕ) : ℝ := 1 / ((n:ℝ) * ((n+1:ℕ):ℝ))

def tauLevel (f : ℕ → ℝ) (n : ℕ) : ℝ := tauReading f (n:ℝ) / n

def tauContrast (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  tauLevel f (2*n) - tauLevel f n / 2

def intervalMass (a b : ℕ) : ℝ := 1/(2*(a:ℝ)) - 1/(2*(b:ℝ))

def blockMean (f : ℕ → ℝ) (a b : ℕ) : ℝ :=
  (tauContrast f b - tauContrast f a) / intervalMass a b

theorem inv_step_pos {n : ℕ} (h : 0 < n) : 0 < invStep n := by
  unfold invStep
  positivity

theorem interval_mass_pos {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    0 < intervalMass a b := by
  have h : (a:ℝ) < b := by exact_mod_cast hab
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))

theorem prefix_step (f : ℕ → ℝ) {n : ℕ} (h : 0 < n) :
    invStep n * tauPrefix f n = tauLevel f (n+1) - tauLevel f n := by
  have hp : (n:ℝ) * ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  unfold invStep tauPrefix tauLevel
  rw [one_div, inv_mul_cancel_left₀ hp]

theorem paired_steps {n : ℕ} (hn : 0 < n) :
    invStep (2*n) + invStep (2*n+1) = invStep n / 2 ∧
    invStep n / 2 = 1/(2*(n:ℝ)) - 1/(2*((n+1:ℕ):ℝ)) := by
  unfold invStep
  push_cast
  constructor
  · have ht : 2*(n:ℝ)+1+1 = 2*((n:ℝ)+1) := by ring
    rw [ht]
    field_simp
    ring
  · field_simp
    ring

theorem contrast_step (f : ℕ → ℝ) {n : ℕ} (h : 0 < n) :
    invStep (2*n) * tauCell f (2*n) + invStep (2*n+1) * tauCell f (2*n+1) =
      tauContrast f (n+1) - tauContrast f n := by
  have he := prefix_step f (show 0 < 2*n by omega)
  have ho := prefix_step f (show 0 < 2*n+1 by omega)
  rw [show 2*n+1+1 = 2*(n+1) by omega] at ho
  have hl := congrArg (fun z : ℝ => z * tauPrefix f n) (paired_steps h).1
  unfold tauCell tauContrast
  rw [show 2*n/2 = n by omega, show (2*n+1)/2 = n by omega]
  linarith only [he,ho,hl,prefix_step f h]

theorem contrast_interval (f : ℕ → ℝ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ n ∈ Ico a b, (invStep (2*n) * tauCell f (2*n) +
      invStep (2*n+1) * tauCell f (2*n+1)) = tauContrast f b - tauContrast f a := by
  rw [← sum_Ico_sub (tauContrast f) hab]
  exact sum_congr rfl fun _ hn => contrast_step f (ha.trans_le (mem_Ico.mp hn).1)

theorem mass_interval {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ n ∈ Ico a b, (invStep (2*n) + invStep (2*n+1)) = intervalMass a b := by
  let g := fun n : ℕ => -(1/(2*(n:ℝ)))
  have he : intervalMass a b = g b - g a := by unfold intervalMass g; ring
  rw [he, ← sum_Ico_sub g hab]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨h1,h2⟩ := paired_steps (ha.trans_le (mem_Ico.mp hn).1)
  rw [h1,h2]
  dsimp [g]
  ring

theorem block_sandwich (f : ℕ → ℝ) {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {lo hi : ℝ} (h : ∀ m : ℕ, 2*a ≤ m → m < 2*b → lo ≤ tauCell f m ∧ tauCell f m ≤ hi) :
    lo ≤ blockMean f a b ∧ blockMean f a b ≤ hi := by
  have hp := interval_mass_pos ha hab
  unfold blockMean
  rw [le_div_iff₀ hp, div_le_iff₀ hp, ← contrast_interval f ha hab.le,
    ← mass_interval ha hab.le, mul_sum, mul_sum]
  have item (n : ℕ) (hn : n ∈ Ico a b) :
      lo * (invStep (2*n) + invStep (2*n+1)) ≤
        invStep (2*n) * tauCell f (2*n) + invStep (2*n+1) * tauCell f (2*n+1) ∧
      invStep (2*n) * tauCell f (2*n) + invStep (2*n+1) * tauCell f (2*n+1) ≤
        hi * (invStep (2*n) + invStep (2*n+1)) := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp hn
    obtain ⟨he,he'⟩ := h (2*n) (by omega) (by omega)
    obtain ⟨ho,ho'⟩ := h (2*n+1) (by omega) (by omega)
    have pe := (inv_step_pos (show 0 < 2*n by omega)).le
    have po := (inv_step_pos (show 0 < 2*n+1 by omega)).le
    constructor
    · linarith only [mul_le_mul_of_nonneg_left he pe, mul_le_mul_of_nonneg_left ho po]
    · linarith only [mul_le_mul_of_nonneg_left he' pe, mul_le_mul_of_nonneg_left ho' po]
  exact ⟨sum_le_sum fun n hn => (item n hn).1, sum_le_sum fun n hn => (item n hn).2⟩

theorem high_block_cell (f : ℕ → ℝ) {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {T : ℝ} (hh : T < blockMean f a b) :
    ∃ m : ℕ, 2*a ≤ m ∧ m < 2*b ∧ T < tauCell f m := by
  by_contra! h
  have hne : (Ico (2*a) (2*b)).Nonempty := ⟨2*a,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨p,_,hp⟩ := exists_min_image _ (tauCell f) hne
  have hb : blockMean f a b ≤ T := (block_sandwich f ha hab (lo := tauCell f p)
    (fun m hl hr => ⟨hp m (mem_Ico.mpr ⟨hl,hr⟩),h m hl hr⟩)).2
  exact hh.not_ge hb

theorem high_block_suffix (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    {a b : ℕ} (ha : 0 < a) (hab : a < b) {E : ℝ} (hE : 0 ≤ E)
    (hh : E * Real.log ((2*b:ℕ):ℝ) < blockMean (primeMarks K L) a b) :
    ∃ m : ℕ, 2*a ≤ m ∧ m < 2*b ∧ ∃ k < m,
      E < (Module.finrank ℚ K : ℝ)*LiuStepFive.splitCellSuffixCount K m k -
        (Module.finrank ℚ L : ℝ)*LiuStepFive.splitCellSuffixCount L m k := by
  obtain ⟨m,hl,hr,hm⟩ := high_block_cell _ ha hab hh
  refine ⟨m,hl,hr,tauCell_high_suffix K L m E (lt_of_le_of_lt ?_ hm)⟩
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hr.le)) hE

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.inv_step_pos
#print axioms FieldTarget.PrimePairs.interval_mass_pos
#print axioms FieldTarget.PrimePairs.prefix_step
#print axioms FieldTarget.PrimePairs.paired_steps
#print axioms FieldTarget.PrimePairs.contrast_step
#print axioms FieldTarget.PrimePairs.contrast_interval
#print axioms FieldTarget.PrimePairs.mass_interval
#print axioms FieldTarget.PrimePairs.block_sandwich
#print axioms FieldTarget.PrimePairs.high_block_cell
#print axioms FieldTarget.PrimePairs.high_block_suffix
