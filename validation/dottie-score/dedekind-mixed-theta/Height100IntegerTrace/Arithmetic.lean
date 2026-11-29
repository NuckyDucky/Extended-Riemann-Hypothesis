import Discriminant23Height100CoefficientError
import Discriminant23GaussArithmetic
import Height100ExactDiskData

namespace FieldTarget

open Finset

set_option exponentiation.threshold 1024

def height100PhaseSeedTriple (m : ℤ) : GaussPhaseTriple :=
  ⟨height100PhaseSeed (-1) 400 m, height100PhaseSeed (-3) (-400) m, height100PhaseSeed (-4) 0 m⟩

def height100PhaseAdvance (step previous : GaussPhaseTriple) : GaussPhaseTriple :=
  ⟨gaussianFloorDiv (step.plus * previous.plus) height100ExpScale,
    gaussianFloorDiv (step.minus * previous.minus) height100ExpScale,
    gaussianFloorDiv (step.inverse * previous.inverse) height100ExpScale⟩

def height100PhaseValues (p : ℕ) (i : Fin 96) : GaussPhaseTriple :=
  ⟨height100Phase (-1) 400 p i, height100Phase (-3) (-400) p i, height100Phase (-4) 0 p i⟩

private theorem height100PhaseValues_zero (i : Fin 96) :
    height100PhaseValues 0 i = height100PhaseSeedTriple (chebyshev96Row i).1 := rfl

private theorem height100PhaseValues_succ (p : ℕ) (i : Fin 96) :
    height100PhaseValues (p + 1) i =
      height100PhaseAdvance (height100PhaseSeedTriple (chebyshev96NodeDenominator : ℤ))
        (height100PhaseValues p i) := rfl

def height100TrueTrace (p : ℕ) (i : Fin 96) : GaussPanelTrace :=
  ⟨height100PhaseValues p i, height100PositiveExpNumerator p i,
    height100HeatNumerator p i, height100ThetaNumerator true p i,
    height100ThetaNumerator false p i⟩

def Height100PanelTraceAgrees (initial : Fin 96 → GaussPhaseTriple) (step : GaussPhaseTriple)
    (trace : Fin 64 → Fin 96 → GaussPanelTrace) (p : Fin 64) (i : Fin 96) : Prop :=
  let t := trace p i
  t.phases = (if p.val = 0 then initial i
    else height100PhaseAdvance step (trace ⟨p.val - 1, by omega⟩ i).phases) ∧
  t.expNode = height100PositiveExpOfNegative t.phases.inverse.re ∧
  t.heat = height100HeatOfPositiveExp t.expNode ∧
  t.principal = height100ThetaOfHeat true t.heat ∧
  t.other = height100ThetaOfHeat false t.heat

instance (initial : Fin 96 → GaussPhaseTriple) (step : GaussPhaseTriple)
    (trace : Fin 64 → Fin 96 → GaussPanelTrace) (p : Fin 64) (i : Fin 96) :
    Decidable (Height100PanelTraceAgrees initial step trace p i) := by
  unfold Height100PanelTraceAgrees
  infer_instance

theorem height100PanelTrace_eq
    {initial : Fin 96 → GaussPhaseTriple} {step : GaussPhaseTriple}
    {trace : Fin 64 → Fin 96 → GaussPanelTrace}
    (hInitial : ∀ i : Fin 96, initial i = height100PhaseSeedTriple (chebyshev96Row i).1)
    (hStep : step = height100PhaseSeedTriple (chebyshev96NodeDenominator : ℤ))
    (hCheck : ∀ (p : Fin 64) (i : Fin 96), Height100PanelTraceAgrees initial step trace p i)
    (p : Fin 64) (i : Fin 96) :
    trace p i = height100TrueTrace p i := by
  have hPhase (j : ℕ) (hj : j < 64) :
      (trace ⟨j, hj⟩ i).phases = height100PhaseValues j i := by
    induction j with
    | zero =>
      have h := (hCheck ⟨0, hj⟩ i).1
      change (trace ⟨0, hj⟩ i).phases = initial i at h
      simpa only [hInitial i, height100PhaseValues_zero] using h
    | succ j ih =>
      have hJ : j < 64 := by omega
      have h := (hCheck ⟨j + 1, hj⟩ i).1
      rw [ite_eq_right (Nat.succ_ne_zero j)] at h
      have hPrev : (⟨j + 1 - 1, by omega⟩ : Fin 64) = ⟨j, hJ⟩ := by
        apply Fin.ext
        change j + 1 - 1 = j
        omega
      rw [hPrev, ih hJ, hStep, ← height100PhaseValues_succ] at h
      exact h
  have hP := hPhase p.val p.isLt
  have hE := (hCheck p i).2.1
  rw [hP] at hE
  change (trace p i).expNode = height100PositiveExpNumerator p i at hE
  have hH := (hCheck p i).2.2.1
  rw [hE] at hH
  change (trace p i).heat = height100HeatNumerator p i at hH
  have hPrincipal := (hCheck p i).2.2.2.1
  have hOther := (hCheck p i).2.2.2.2
  rw [hH] at hPrincipal hOther
  change (trace p i).principal = height100ThetaNumerator true p i at hPrincipal
  change (trace p i).other = height100ThetaNumerator false p i at hOther
  unfold height100TrueTrace
  rw [← hP, ← hE, ← hH, ← hPrincipal, ← hOther]

def height100ClassInteger (base : Bool) : ℤ := if base then 2 else -1

def height100TraceSample (b : ℤ) (row : GaussPanelTrace) : FoldedIntegerSample :=
  ⟨height100DensityOfValues b row.expNode row.principal row.other, row.phases.plus, row.phases.minus⟩

def height100PanelIndex (g : Fin 32) (j : Fin 2) : Fin 64 :=
  ⟨2 * g.val + j.val, by omega⟩

def height100TracedBlockNumerator (trace : Fin 64 → Fin 96 → GaussPanelTrace)
    (b : ℤ) (g : Fin 32) (k : ℕ) : GaussianInt :=
  ∑ j : Fin 2, ∑ i : Fin 96,
    let p := height100PanelIndex g j
    rationalFoldedIntegerTerm chebyshev96NodeDenominator 5 chebyshev96Row (p.val, i) k
      (height100TraceSample b (trace p i))

theorem height100IntegerCoefficientNumerator_eq_blocks {trace : Fin 64 → Fin 96 → GaussPanelTrace}
    (hTrace : ∀ (p : Fin 64) (i : Fin 96), trace p i = height100TrueTrace p.val i)
    (b : ℤ) (k : ℕ) :
    height100IntegerCoefficientNumerator b k = ∑ g : Fin 32, height100TracedBlockNumerator trace b g k := by
  let term (p : ℕ) (i : Fin 96) := rationalFoldedIntegerTerm chebyshev96NodeDenominator 5 chebyshev96Row
    (p, i) k (height100FoldedSample b (p, i))
  let f (p : Fin 64) := ∑ i : Fin 96, rationalFoldedIntegerTerm chebyshev96NodeDenominator 5
    chebyshev96Row (p.val, i) k (height100TraceSample b (trace p i))
  have hIndex (g : Fin 32) (j : Fin 2) : finProdFinEquiv (g, j) = height100PanelIndex g j := by
    apply Fin.ext
    change j.val + 2 * g.val = 2 * g.val + j.val
    omega
  calc
    _ = ∑ p : Fin 64, ∑ i : Fin 96, term p.val i := by
      unfold height100IntegerCoefficientNumerator rationalFoldedIntegerCoefficientNumerator rationalFoldedNodeIndices
      rw [Finset.sum_product, Fin.sum_univ_eq_sum_range (fun p ↦ ∑ i : Fin 96, term p i)]
    _ = ∑ p : Fin 64, f p := by
      simp only [f, term, hTrace, height100TraceSample, height100TrueTrace, height100PhaseValues,
        height100FoldedSample]
    _ = ∑ p : Fin 32 × Fin 2, f (finProdFinEquiv p) :=
      ((finProdFinEquiv (m := 32) (n := 2)).sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [hIndex, f, height100TracedBlockNumerator]

def height100RoundedBlock (trace : Fin 64 → Fin 96 → GaussPanelTrace)
    (base : Bool) (g : Fin 32) (k : ℕ) : GaussianInt :=
  gaussianFloorDiv ((height100TaylorDenominator : GaussianInt) *
    height100TracedBlockNumerator trace (height100ClassInteger base) g k)
    (height100IntegerCoefficientDenominator k)

def height100RoundedSum (blocks : Fin 32 → Bool → ℕ → GaussianInt)
    (base : Bool) (k : ℕ) : GaussianInt :=
  ∑ g : Fin 32, blocks g base k

def Height100IntegerComparison (blocks : Fin 32 → Bool → ℕ → GaussianInt)
    (base : Bool) (k : ℕ) : Prop :=
  gaussianL1 (height100RoundedSum blocks base k - height100TaylorNumerator base k) *
    10 ^ 74 ≤ height100TaylorDenominator

instance (blocks : Fin 32 → Bool → ℕ → GaussianInt) (base : Bool) (k : ℕ) :
    Decidable (Height100IntegerComparison blocks base k) := by
  unfold Height100IntegerComparison
  infer_instance

#print axioms height100PanelTrace_eq
#print axioms height100IntegerCoefficientNumerator_eq_blocks

end FieldTarget
