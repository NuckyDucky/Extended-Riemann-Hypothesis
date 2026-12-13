import AbelianRows
import DirichletEnergy

namespace CylinderBand.Twelve

open PrimeHorn FieldTarget.PrimePairs FieldTarget.PrimePairs.ClassReadout
open DyadicPrimeWindow Finset
open scoped Classical

noncomputable section
local instance (priority := 5000) (n : ℕ) : DecidableEq (Fin n) := instDecidableEqFin n
/-- The even-step prime mass in the residue-one dyadic shell. -/
def abelianSplit (P : PlaceChoices) (m : ℕ) : ℝ :=
  8 * ∑ p ∈ FieldTarget.PrimePairs.shell m,
    if p % 12 = 1 ∧ kindAt P p ≠ .swap then Real.log p else 0

def turnMass (P : PlaceChoices) (m : ℕ) : ℝ :=
  12 * ∑ p ∈ FieldTarget.PrimePairs.shell m,
    if p % 12 = 1 ∧ kindAt P p = .turn then Real.log p else 0

def identityMass (P : PlaceChoices) (m : ℕ) : ℝ :=
  24 * ∑ p ∈ FieldTarget.PrimePairs.shell m,
    if p % 12 = 1 ∧ kindAt P p = .identity then Real.log p else 0

def shellWidth (m : ℕ) : ℝ := (m - m/2 : ℕ)

/-- The signed restricted score is the exact excess in either normalized class. -/
theorem restrictedScore_turn_identity (P : PlaceChoices) (m : ℕ) :
    score (restrictedMark P) m = 2 * (turnMass P m - abelianSplit P m) ∧
    score (restrictedMark P) m = abelianSplit P m - identityMass P m := by
  unfold score turnMass abelianSplit identityMass
  constructor
  · simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases hr : p % 12 = 1 <;> rcases possible P p with h|h|h <;>
      norm_num [restrictedMark, kindAt, hr, h] <;> ring
  · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases hr : p % 12 = 1 <;> rcases possible P p with h|h|h <;>
      norm_num [restrictedMark, kindAt, hr, h]; ring

private def abelianIndex (k : Fin 4 × Fin 2) : Idx :=
  (k.1, k.2.castLE (by decide +kernel))

private theorem abelianIndex_ne_trace (k : Fin 4 × Fin 2) : (abelianIndex k).2 ≠ 2 := by
  intro h
  have hv := congrArg Fin.val h
  change k.2.val = 2 at hv
  have hf := k.2.isLt
  omega

private theorem abelianIndex_eq_center (k : Fin 4 × Fin 2) :
    abelianIndex k = (0,0) ↔ k = (0,0) := by
  rcases k with ⟨j,c⟩
  constructor
  · intro h
    have hj := congrArg Prod.fst h
    have hc := congrArg (fun k : Idx => k.2.val) h
    exact Prod.ext hj (Fin.ext hc)
  · intro h; rw [h]
    rfl

private theorem abelianWeight_sum (P : PlaceChoices) {p : ℕ} (hp : unit12 p) :
    (∑ k : Fin 4 × Fin 2, signAxis k.1 * M (ix (paintAt P p)) (abelianIndex k)) =
      if p % 12 = 1 ∧ kindAt P p ≠ .swap then 8 else 0 := by
  rw [Fintype.sum_prod_type]
  rcases hp with h|h|h|h <;> cases hc : kindAt P p <;>
    norm_num [h, hc, abelianIndex, M, ix, paintAt, Matrix.kroneckerMap_apply,
      res, col, signAxis, Q, A, Fin.sum_univ_succ]

private theorem shell_subset_sample {m : ℕ} (hm : 46 ≤ m) :
    FieldTarget.PrimePairs.shell m ⊆ sample m := by
  intro p hp
  obtain ⟨hp', hpprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hup, hlo⟩ := Finset.mem_filter.mp hp'
  have hpM := Nat.le_of_lt_succ (Finset.mem_range.mp hup)
  have h23 : p ≠ 23 := by omega
  have h2 : ¬ 2 ∣ p := fun hd => by
    have he := (Nat.prime_dvd_prime_iff_eq (by decide +kernel : Nat.Prime 2) hpprime).mp hd
    omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    have he := (Nat.prime_dvd_prime_iff_eq (by decide +kernel : Nat.Prime 3) hpprime).mp hd
    omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpprime.one_lt.le,hpM⟩,hpprime,h23,?_⟩
  unfold unit12
  omega

private def characterShell (χ : DirichletCharacter ℂ 276) (m : ℕ) : ℂ :=
  ∑ p ∈ FieldTarget.PrimePairs.shell m, χ (p : ZMod 276) * (Real.log p : ℂ)

private theorem abelianSplit_characters (P : PlaceChoices) {m : ℕ} (hm : 46 ≤ m) :
    (abelianSplit P m : ℂ) =
      ∑ k : Fin 4 × Fin 2, characterShell (abelianCharacter (abelianIndex k)) m := by
  unfold abelianSplit characterShell
  rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hsp := shell_subset_sample hm hp
  have hsum := abelianWeight_sum P (sample_unit m p hsp)
  calc
    _ = (((if p % 12 = 1 ∧ kindAt P p ≠ .swap then 8 else 0) * Real.log p : ℝ) : ℂ) := by
      split_ifs <;> norm_num
    _ = _ := by
      rw [← hsum, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
      refine sum_congr rfl fun k _ => ?_
      exact congrArg (· * (Real.log p : ℂ))
        (abelianCharacter_apply _ (abelianIndex_ne_trace k) P hsp)

private def primePrefix (χ : DirichletCharacter ℂ 276) (n : ℕ) : ℂ :=
  ∑ p ∈ (Finset.range n).filter Nat.Prime, χ (p : ZMod 276) * (Real.log p : ℂ)

private theorem characterShell_eq_sub (χ : DirichletCharacter ℂ 276) (m : ℕ) :
    characterShell χ m = primePrefix χ (m+1) - primePrefix χ (m/2+1) := by
  let U := (Finset.range (m+1)).filter Nat.Prime
  let L := (Finset.range (m/2+1)).filter Nat.Prime
  have hLU : L ⊆ U := by
    intro p hp
    obtain ⟨h, hprime⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hprime⟩
    have ht := Finset.mem_range.mp h
    have hm := Nat.div_le_self m 2
    omega
  have hset : FieldTarget.PrimePairs.shell m = U \ L := by
    ext p
    simp only [FieldTarget.PrimePairs.shell, DyadicPrimeWindow.cellIndices, U, L,
      Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
    by_cases hp : Nat.Prime p <;> simp only [hp, and_true, and_false, not_false_eq_true]; omega
  unfold characterShell primePrefix
  rw [hset, Finset.sum_sdiff_eq_sub hLU]


private theorem characterShell_bound (χ : DirichletCharacter ℂ 276) {σ : ℝ}
    (hσ : 1/2 < σ) (hσ₁ : σ < 1) :
    ∃ C ≥ 0, ∀ m : ℕ, 46 ≤ m →
      ‖characterShell χ m - (if χ = 1 then (shellWidth m : ℂ) else 0)‖ ≤ C*(m:ℝ)^σ := by
  obtain ⟨C,hC,hpre⟩ := Mellin.dirichlet_prime_prefix_unconditional χ hσ hσ₁
  refine ⟨2*C*(2:ℝ)^σ, by positivity, fun m hm => ?_⟩
  let u : ℕ := m+1
  let l : ℕ := m/2+1
  let term (n : ℕ) : ℂ := if χ = 1 then (n : ℂ) else 0
  have hpre' (n : ℕ) (hn : 2 ≤ n) : ‖primePrefix χ n - term n‖ ≤ C*(n:ℝ)^σ := by
    have hre : (2:ℝ) ≤ n := by exact_mod_cast hn
    simpa only [primePrefix, term, Nat.ceil_natCast, Complex.ofReal_natCast] using hpre n hre
  have hu : 2 ≤ u := by dsimp [u]; omega
  have hl : 2 ≤ l := by dsimp [l]; omega
  have hU : (u:ℝ) ≤ 2*m := by
    have hu' : u ≤ 2*m := by dsimp [u]; omega
    exact_mod_cast hu'
  have hL : (l:ℝ) ≤ 2*m := by
    have hl' : l ≤ 2*m := by dsimp [l]; omega
    exact_mod_cast hl'
  have he : term u-term l = (if χ = 1 then (shellWidth m : ℂ) else 0) := by
    have hm₂ := Nat.div_le_self m 2
    by_cases h : χ = 1
    · simp only [term, ite_eq_left h, u, l, shellWidth, Nat.cast_sub hm₂]
      push_cast
      ring
    · simp only [term, ite_eq_right h, sub_zero]
  rw [characterShell_eq_sub, ← he]
  change ‖(primePrefix χ u-primePrefix χ l) - (term u-term l)‖ ≤ _
  rw [show (primePrefix χ u-primePrefix χ l) - (term u-term l) =
    (primePrefix χ u-term u)-(primePrefix χ l-term l) by ring]
  have hσ₀ : 0 ≤ σ := by linarith
  calc
    _ ≤ ‖primePrefix χ u-term u‖ + ‖primePrefix χ l-term l‖ := norm_sub_le _ _
    _ ≤ C*(u:ℝ)^σ + C*(l:ℝ)^σ := add_le_add (hpre' _ hu) (hpre' _ hl)
    _ ≤ C*(2*m:ℝ)^σ + C*(2*m:ℝ)^σ := by
      apply add_le_add <;> apply mul_le_mul_of_nonneg_left _ hC
      · exact Real.rpow_le_rpow (Nat.cast_nonneg _) hU hσ₀
      · exact Real.rpow_le_rpow (Nat.cast_nonneg _) hL hσ₀
    _ = _ := by rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]; ring

/-- The eight abelian components supply the baseline to power-saving accuracy. -/
theorem abelianSplit_shell_bound (P : PlaceChoices) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    ∃ C ≥ 0, ∃ M : ℕ, ∀ m ≥ M,
      |abelianSplit P m - shellWidth m| ≤ C*(m:ℝ)^(1/2+ε) := by
  let σ := 1/2+ε
  have hσ : 1/2 < σ := by dsimp [σ]; linarith
  have hσ₁ : σ < 1 := by dsimp [σ]; linarith
  choose C hC hbound using fun k : Fin 4 × Fin 2 =>
    characterShell_bound (abelianCharacter (abelianIndex k)) hσ hσ₁
  refine ⟨∑ k, C k, sum_nonneg (fun k _ => hC k), 46, fun m hm => ?_⟩
  let main (k : Fin 4 × Fin 2) : ℂ :=
    if abelianCharacter (abelianIndex k) = 1 then (shellWidth m : ℂ) else 0
  have hmain : (∑ k, main k) = (shellWidth m : ℂ) := by
    have hk (k : Fin 4 × Fin 2) : abelianCharacter (abelianIndex k) = 1 ↔ k = (0,0) :=
      (abelianCharacter_eq_one_iff _ (abelianIndex_ne_trace k)).trans (abelianIndex_eq_center k)
    rw [Finset.sum_eq_single_of_mem (0,0) (mem_univ _)]
    · unfold main
      rw [ite_eq_left ((hk _).mpr rfl)]
    · intro k _ hn
      unfold main
      rw [ite_eq_right (fun h => hn ((hk k).mp h))]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    abelianSplit_characters P hm, ← hmain, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hbound k m hm).trans_eq (Finset.sum_mul ..).symm)

end
end CylinderBand.Twelve

#print axioms CylinderBand.Twelve.restrictedScore_turn_identity
#print axioms CylinderBand.Twelve.abelianSplit_shell_bound

-- Lean prints the mangled internal names for the private helper proofs.
 #print axioms CylinderBand.Twelve.abelianIndex_ne_trace
 #print axioms CylinderBand.Twelve.abelianIndex_eq_center
 #print axioms CylinderBand.Twelve.abelianWeight_sum
 #print axioms CylinderBand.Twelve.shell_subset_sample
 #print axioms CylinderBand.Twelve.abelianSplit_characters
 #print axioms CylinderBand.Twelve.characterShell_eq_sub
 #print axioms CylinderBand.Twelve.characterShell_bound
