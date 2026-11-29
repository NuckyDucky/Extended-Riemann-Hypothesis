import Discriminant23RefinedTheta
import Discriminant23GaussArithmetic

namespace FieldTarget

open Finset

set_option exponentiation.threshold 1024

def refinedPhaseSeedTriple (m : ℤ) : GaussPhaseTriple :=
  ⟨refinedPhaseSeed (-1) 232 m, refinedPhaseSeed (-3) (-232) m, refinedPhaseSeed (-4) 0 m⟩

def refinedPhaseAdvance (step previous : GaussPhaseTriple) : GaussPhaseTriple :=
  ⟨gaussianFloorDiv (step.plus * previous.plus) refinedExpScale,
    gaussianFloorDiv (step.minus * previous.minus) refinedExpScale,
    gaussianFloorDiv (step.inverse * previous.inverse) refinedExpScale⟩

def refinedPhaseValues (p : ℕ) (i : Fin 24) : GaussPhaseTriple :=
  ⟨refinedPhase (-1) 232 p i, refinedPhase (-3) (-232) p i, refinedPhase (-4) 0 p i⟩

private theorem refinedPhaseValues_zero (i : Fin 24) :
    refinedPhaseValues 0 i = refinedPhaseSeedTriple (gauss24RefinedPair i).1 := rfl

private theorem refinedPhaseValues_succ (p : ℕ) (i : Fin 24) :
    refinedPhaseValues (p + 1) i =
      refinedPhaseAdvance (refinedPhaseSeedTriple gauss24RefinedDenominator)
        (refinedPhaseValues p i) := rfl

def refinedPanelTrace (p : ℕ) (i : Fin 24) : GaussPanelTrace :=
  ⟨refinedPhaseValues p i, refinedPanelPositiveExpNumerator p i,
    refinedPanelHeatNumerator p i, refinedPanelThetaNumerator true p i,
    refinedPanelThetaNumerator false p i⟩

def RefinedPanelTraceAgrees (initial : Fin 24 → GaussPhaseTriple) (step : GaussPhaseTriple)
    (trace : Fin 128 → Fin 24 → GaussPanelTrace) (p : Fin 128) (i : Fin 24) : Prop :=
  let t := trace p i
  t.phases = (if p.val = 0 then initial i
    else refinedPhaseAdvance step (trace ⟨p.val - 1, by omega⟩ i).phases) ∧
  t.expNode = refinedPositiveExpOfNegative t.phases.inverse.re ∧
  t.heat = refinedHeatOfPositiveExp t.expNode ∧
  t.principal = refinedThetaOfHeat true t.heat ∧
  t.other = refinedThetaOfHeat false t.heat

instance (initial : Fin 24 → GaussPhaseTriple) (step : GaussPhaseTriple)
    (trace : Fin 128 → Fin 24 → GaussPanelTrace) (p : Fin 128) (i : Fin 24) :
    Decidable (RefinedPanelTraceAgrees initial step trace p i) := by
  unfold RefinedPanelTraceAgrees
  infer_instance

theorem refinedPanelTrace_eq
    {initial : Fin 24 → GaussPhaseTriple} {step : GaussPhaseTriple}
    {trace : Fin 128 → Fin 24 → GaussPanelTrace}
    (hInitial : ∀ i : Fin 24, initial i = refinedPhaseSeedTriple (gauss24RefinedPair i).1)
    (hStep : step = refinedPhaseSeedTriple gauss24RefinedDenominator)
    (hCheck : ∀ (p : Fin 128) (i : Fin 24), RefinedPanelTraceAgrees initial step trace p i)
    (p : Fin 128) (i : Fin 24) :
    trace p i = refinedPanelTrace p i := by
  have hPhase (j : ℕ) (hj : j < 128) :
      (trace ⟨j, hj⟩ i).phases = refinedPhaseValues j i := by
    induction j with
    | zero =>
      have h := (hCheck ⟨0, hj⟩ i).1
      change (trace ⟨0, hj⟩ i).phases = initial i at h
      simpa only [hInitial i, refinedPhaseValues_zero] using h
    | succ j ih =>
      have hJ : j < 128 := by omega
      have h := (hCheck ⟨j + 1, hj⟩ i).1
      rw [ite_eq_right (Nat.succ_ne_zero j)] at h
      have hPrev : (⟨j + 1 - 1, by omega⟩ : Fin 128) = ⟨j, hJ⟩ := by
        apply Fin.ext
        change j + 1 - 1 = j
        omega
      rw [hPrev, ih hJ, hStep, ← refinedPhaseValues_succ] at h
      exact h
  have hP := hPhase p.val p.isLt
  have hE := (hCheck p i).2.1
  rw [hP] at hE
  change (trace p i).expNode = refinedPanelPositiveExpNumerator p i at hE
  have hH := (hCheck p i).2.2.1
  rw [hE] at hH
  change (trace p i).heat = refinedPanelHeatNumerator p i at hH
  have hPrincipal := (hCheck p i).2.2.2.1
  have hOther := (hCheck p i).2.2.2.2
  rw [hH] at hPrincipal hOther
  change (trace p i).principal = refinedPanelThetaNumerator true p i at hPrincipal
  change (trace p i).other = refinedPanelThetaNumerator false p i at hOther
  unfold refinedPanelTrace
  rw [← hP, ← hE, ← hH, ← hPrincipal, ← hOther]

def refinedWeightDenominator : ℕ := 512 * 10 ^ 80

def refinedMomentDenominator (k : ℕ) : ℕ := refinedPanelNodeDenominator ^ k * k.factorial

def refinedCoefficientDenominator (k : ℕ) : ℕ :=
  refinedWeightDenominator * refinedMomentDenominator k * refinedExpScale ^ 3

theorem refinedCoefficientDenominator_pos (k : ℕ) : 0 < refinedCoefficientDenominator k := by
  unfold refinedCoefficientDenominator refinedWeightDenominator refinedMomentDenominator
    refinedExpScale refinedPanelNodeDenominator
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by positivity)
    (Nat.factorial_pos k))) (by norm_num)

/-- Clear one weight denominator and the exact moment denominator, then use
three dyadic factors for the two real amplitudes and the complex phase. -/
def refinedPanelCoefficientNumerator (b : ℤ) (p : ℕ) (i : Fin 24) (k : ℕ)
    (t : GaussPanelTrace) : GaussianInt :=
  let common := 5 * (gauss24RefinedPair i).2 * refinedPanelNodeNumerator p i ^ k *
    t.expNode * (t.principal + b * t.other)
  let sign := (-1 : ℤ) ^ k
  ⟨common * (t.phases.plus.re + sign * t.phases.minus.re),
    common * (t.phases.plus.im + sign * t.phases.minus.im)⟩

theorem refinedPanelCoefficientNumerator_eq_mul (b : ℤ) (p : ℕ) (i : Fin 24) (k : ℕ)
    (t : GaussPanelTrace) :
    refinedPanelCoefficientNumerator b p i k t =
      ((5 * (gauss24RefinedPair i).2 * refinedPanelNodeNumerator p i ^ k *
        t.expNode * (t.principal + b * t.other) : ℤ) : GaussianInt) *
        (t.phases.plus + (((-1 : ℤ) ^ k : ℤ) : GaussianInt) * t.phases.minus) := by
  ext <;> simp only [refinedPanelCoefficientNumerator, Zsqrtd.re_add, Zsqrtd.im_add,
    Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;> ring

def refinedCoefficientNumerator (b : ℤ) (k : ℕ) : GaussianInt :=
  ∑ p : Fin 128, ∑ i : Fin 24, refinedPanelCoefficientNumerator b p i k (refinedPanelTrace p i)

def refinedPanelIndex (g : Fin 32) (j : Fin 4) : Fin 128 :=
  ⟨4 * g.val + j.val, by omega⟩

def refinedTracedBlockNumerator (trace : Fin 128 → Fin 24 → GaussPanelTrace)
    (b : ℤ) (g : Fin 32) (k : ℕ) : GaussianInt :=
  ∑ j : Fin 4, ∑ i : Fin 24,
    let p := refinedPanelIndex g j
    refinedPanelCoefficientNumerator b p i k (trace p i)

theorem refinedCoefficientNumerator_eq_blocks {trace : Fin 128 → Fin 24 → GaussPanelTrace}
    (h : ∀ (p : Fin 128) (i : Fin 24), trace p i = refinedPanelTrace p i)
    (b : ℤ) (k : ℕ) :
    refinedCoefficientNumerator b k = ∑ g : Fin 32, refinedTracedBlockNumerator trace b g k := by
  let f (p : Fin 128) := ∑ i : Fin 24, refinedPanelCoefficientNumerator b p i k (trace p i)
  have hIndex (g : Fin 32) (j : Fin 4) : finProdFinEquiv (g, j) = refinedPanelIndex g j := by
    apply Fin.ext
    change j.val + 4 * g.val = 4 * g.val + j.val
    omega
  calc
    _ = ∑ p : Fin 128, f p := by simp only [f, h, refinedCoefficientNumerator]
    _ = ∑ p : Fin 32 × Fin 4, f (finProdFinEquiv p) :=
      ((finProdFinEquiv (m := 32) (n := 4)).sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [hIndex, f, refinedTracedBlockNumerator]

#print axioms refinedPanelTrace_eq
#print axioms refinedCoefficientNumerator_eq_blocks

end FieldTarget
