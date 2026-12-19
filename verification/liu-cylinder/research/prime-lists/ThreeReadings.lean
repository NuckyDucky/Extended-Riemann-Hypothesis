import Std

/- Three first-power scalar windows. All quantities scaled to avoid division.
   A is the total prime pulse after removing B exp(x/2).
   J is the parity pulse, U is signed paint (−2,0,1).
   L is B exp(−x/2), k is half the integral of H. -/
namespace ThreeReadings
open Lean.Grind
variable {R : Type} [CommRing R]

theorem field_difference (A J U θ PF PW : R)
    (hF : 2*PF = (2-θ)*A-θ*J)
    (hW : 6*PW = (6-θ)*A-θ*J+2*θ*U) :
    2*(3*PW-PF-2*A) = 2*θ*U := by grind

theorem rational (A θ PQ : R) (h : PQ = (1-θ)*A) :
    PQ + θ*A = A := by grind

def six (A J U L k ε u : R) :=
  A - L + k + ε*(J+k) + u*(U-k)

theorem identity (A J U L k : R) :
    six A J U L k 1 (-2) = A+J-2*U-L+4*k := by
  unfold six; grind

theorem swap (A J U L k : R) :
    six A J U L k (-1) 0 = A-J-L := by
  unfold six; grind

theorem turn (A J U L k : R) :
    six A J U L k 1 1 = A+J+U-L+k := by
  unfold six; grind

/-- PW enters an identity pair and a turn pair with opposite signs.
    The factor two cancels in any ordered field. -/
theorem direct (A J U L k θ PF PW ε u : R)
    (hF : 2*PF = (2-θ)*A-θ*J)
    (hW : 6*PW = (6-θ)*A-θ*J+2*θ*U) :
    2*θ*six A J U L k ε u =
      2*θ*(A-L+k) + 2*ε*((2-θ)*A-2*PF+θ*k)
        + 2*u*(3*PW-PF-2*A-θ*k) := by
  have hj : (2-θ)*A-2*PF+θ*k = θ*(J+k) := by grind
  have hu : 2*(3*PW-PF-2*A-θ*k) = 2*θ*(U-k) := by grind
  rw [hj, show 2*u*(3*PW-PF-2*A-θ*k) = u*(2*(3*PW-PF-2*A-θ*k)) by grind, hu]
  unfold six
  grind

#print axioms field_difference
#print axioms identity
#print axioms swap
#print axioms turn
#print axioms direct
end ThreeReadings
