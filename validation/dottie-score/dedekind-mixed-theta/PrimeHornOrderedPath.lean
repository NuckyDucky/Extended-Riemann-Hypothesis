import PrimeHornSexticWindow
import Discriminant23PaintedFrobenius

/-! Recover the signed disk-volume increment from the ordered quaternion
marks at rational prime positions in the discriminant −23 sextic. -/

namespace PrimeHorn

open FieldTarget Finset IsDedekindDomain NumberField
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison
open scoped NumberField

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

/-- Fix places in the tower so that each unramified Frobenius has a labeled
permutation representative. The resulting scalar weight is independent of the choice. -/
structure SexticPlaces {p : ℕ} (hp : p.Prime) where
  lower : HeightOneSpectrum (𝓞 F23)
  upper : HeightOneSpectrum (𝓞 L23)
  lower_over : lower.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal
  upper_over : upper.asIdeal.LiesOver lower.asIdeal

def chooseSexticPlaces {p : ℕ} (hp : p.Prime) : SexticPlaces hp :=
  let J := cutoffRationalPrime hp
  let Q := Classical.choice (inferInstance : Nonempty (J.asIdeal.primesOver (𝓞 F23)))
  let q : HeightOneSpectrum (𝓞 F23) :=
    ⟨Q.val, Q.property.1, Ideal.ne_bot_of_mem_primesOver J.ne_bot Q.property⟩
  let R := Classical.choice (inferInstance : Nonempty (q.asIdeal.primesOver (𝓞 L23)))
  ⟨q, ⟨R.val, R.property.1, Ideal.ne_bot_of_mem_primesOver q.ne_bot R.property⟩,
    Q.property.2, R.property.2⟩

def SexticPlaces.action {p : ℕ} {hp : p.Prime} (P : SexticPlaces hp) : Equiv.Perm (Fin 3) :=
  discriminant23GaloisPermutation (discriminant23RationalFrobenius P.upper)

theorem sextic_weight_from_action {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) (P : SexticPlaces hp) :
    discriminant23PrimeLogWeight p = -(s3StandardTrace P.action : ℝ) * Real.log p := by
  let J := cutoffRationalPrime hp
  have hNorm : J.asIdeal.absNorm = p := cutoffRationalSpan_absNorm p
  have he := discriminant23_eulerCoeff_eq_markedTrace J (hNorm.trans_ne h23)
    P.lower P.upper P.lower_over P.upper_over (discriminant23RationalFrobenius P.upper)
    (discriminant23RationalFrobenius_isArith P.upper) 1
  rw [pow_one, s3_markedRepresentation_trace] at he
  have hc := discriminant23_fullLogDerivCoeff_primePower J 1 Nat.one_pos
  rw [pow_one, hNorm, he] at hc
  have hf : discriminant23FullLogDerivCoeff p = discriminant23UnramifiedLogDerivCoeff p := by
    simp [discriminant23FullLogDerivCoeff, discriminant23RamifiedLogDerivCoeff, hp.minFac_eq, h23]
  rw [hf] at hc
  simp [discriminant23PrimeLogWeight, RationalPrimePowers.primeCoefficients, hp, hc,
    SexticPlaces.action, Complex.mul_re, Complex.log_re, mul_comm]

/-- Chronological composition acts on the left. Index `n` denotes the
orientation just before the possible arithmetic step at the integer `n`. -/
def orderedPose (steps : ℕ → Equiv.Perm (Fin 3)) : ℕ → Equiv.Perm (Fin 3)
  | 0 => 1
  | n + 1 => steps n * orderedPose steps n

def posePaintEquiv : Equiv.Perm (Fin 3) ≃ Set.range s3MarkedPaint :=
  Equiv.ofInjective s3MarkedPaint s3_markedPaint_injective

def paintedPath (steps : ℕ → Equiv.Perm (Fin 3)) (n : ℕ) : Set.range s3MarkedPaint :=
  posePaintEquiv (orderedPose steps n)

/-- Undo the preceding orientation in the permutation group after decoding
the two marks. Quaternion multiplication is not being used as the group law of S₃. -/
def readStep (before after : Set.range s3MarkedPaint) : Equiv.Perm (Fin 3) :=
  posePaintEquiv.symm after * (posePaintEquiv.symm before)⁻¹

theorem readStep_on_path (steps : ℕ → Equiv.Perm (Fin 3)) (n : ℕ) :
    readStep (paintedPath steps n) (paintedPath steps (n + 1)) = steps n := by
  simp [readStep, paintedPath, orderedPose, mul_assoc]

abbrev PlaceChoices := (p : ℕ) → (hp : p.Prime) → SexticPlaces hp

def sexticStep (places : PlaceChoices) (p : ℕ) : Equiv.Perm (Fin 3) :=
  if h : p.Prime ∧ p ≠ 23 then (places p h.1).action else 1

def pathLogWeight (Q : ℕ → Set.range s3MarkedPaint) (p : ℕ) : ℝ :=
  if p.Prime ∧ p ≠ 23 then
    -(s3StandardTrace (readStep (Q p) (Q (p + 1))) : ℝ) * Real.log p
  else 0

theorem sextic_path_weight (places : PlaceChoices) (p : ℕ) :
    pathLogWeight (paintedPath (sexticStep places)) p = discriminant23PrimeLogWeight p := by
  by_cases hp : p.Prime
  · by_cases h23 : p = 23
    · subst p
      norm_num [pathLogWeight, discriminant23PrimeLogWeight, RationalPrimePowers.primeCoefficients,
        discriminant23UnramifiedLogDerivCoeff]
    · rw [pathLogWeight, ite_eq_left ⟨hp, h23⟩, readStep_on_path, sexticStep, dite_eq_left ⟨hp, h23⟩]
      exact (sextic_weight_from_action hp h23 (places p hp)).symm
  · simp [pathLogWeight, hp, discriminant23PrimeLogWeight, RationalPrimePowers.primeCoefficients]

/-- The cutoff coordinates `a,b` are logarithmic. The pulse uses the
prime position as well as the local permutation extracted from the path. -/
def paintedBlockNet (Q : ℕ → Set.range s3MarkedPaint) (N : ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ range N, pathLogWeight Q p * pulseVolume a b (Real.log p) (Real.log (2 * (p : ℝ)))

theorem paintedBlockNet_eq_volumes (places : PlaceChoices) {a b : ℝ} {N : ℕ}
    (hN : Real.exp b < (N : ℝ)) :
    paintedBlockNet (paintedPath (sexticStep places)) N a b =
      signedDiskVolume 1 exactTraceReading a b -
        signedDiskVolume (-1) (fun u => -exactTraceReading u) a b := by
  simp only [paintedBlockNet, sextic_path_weight]
  exact (sextic_window_volume_difference hN).symm

theorem negative_side_smaller_iff (places : PlaceChoices) {a b : ℝ} {N : ℕ}
    (hN : Real.exp b < (N : ℝ)) :
    signedDiskVolume (-1) (fun u => -exactTraceReading u) a b <
      signedDiskVolume 1 exactTraceReading a b ↔
      0 < paintedBlockNet (paintedPath (sexticStep places)) N a b := by
  rw [paintedBlockNet_eq_volumes places hN, sub_pos]

private theorem trace_inv_eq : ∀ g : Equiv.Perm (Fin 3), s3StandardTrace g⁻¹ = s3StandardTrace g := by
  decide +kernel

/-- Individually reversing any marked steps may change the chronological
path. It leaves the block net unchanged with the prime positions fixed. -/
theorem reverse_steps_preserves_net (s : ℕ → Equiv.Perm (Fin 3)) (reverse : ℕ → Bool)
    (N : ℕ) (a b : ℝ) :
    paintedBlockNet (paintedPath (fun p => if reverse p then (s p)⁻¹ else s p)) N a b =
      paintedBlockNet (paintedPath s) N a b := by
  unfold paintedBlockNet
  apply sum_congr rfl
  intro p _
  cases h : reverse p <;> simp [pathLogWeight, readStep_on_path, h, trace_inv_eq]

end
end PrimeHorn

#print axioms PrimeHorn.sextic_weight_from_action
#print axioms PrimeHorn.readStep_on_path
#print axioms PrimeHorn.sextic_path_weight
#print axioms PrimeHorn.paintedBlockNet_eq_volumes
#print axioms PrimeHorn.negative_side_smaller_iff
#print axioms PrimeHorn.reverse_steps_preserves_net
