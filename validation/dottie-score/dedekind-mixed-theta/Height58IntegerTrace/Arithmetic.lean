import Discriminant23RefinedCoefficientData
import Height58RefinedDiskData

namespace FieldTarget

open Finset

set_option exponentiation.threshold 1024

def height58IntegerClass (base : Bool) : ℤ := if base then 2 else -1

/-- Round a four-panel subtotal to the same denominator as the saved Taylor table. -/
def height58RoundedBlock (trace : Fin 128 → Fin 24 → GaussPanelTrace)
    (base : Bool) (g : Fin 32) (k : ℕ) : GaussianInt :=
  gaussianFloorDiv ((height58RefinedTaylorDenominator : GaussianInt) *
    refinedTracedBlockNumerator trace (height58IntegerClass base) g k)
    (refinedCoefficientDenominator k)

def height58RoundedSum (blocks : Fin 32 → Bool → ℕ → GaussianInt)
    (base : Bool) (k : ℕ) : GaussianInt :=
  ∑ g : Fin 32, blocks g base k

def Height58RefinedIntegerCheck (blocks : Fin 32 → Bool → ℕ → GaussianInt)
    (base : Bool) (k : ℕ) : Prop :=
  gaussianL1 (height58RoundedSum blocks base k - height58RefinedTaylorNumerator base k) *
    10 ^ 52 ≤ height58RefinedTaylorDenominator

instance (blocks : Fin 32 → Bool → ℕ → GaussianInt) (base : Bool) (k : ℕ) :
    Decidable (Height58RefinedIntegerCheck blocks base k) := by
  unfold Height58RefinedIntegerCheck
  infer_instance

end FieldTarget
