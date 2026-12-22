import GreenGridScale
import RecoveryERH

/-! The historical tensor input is used only here. Restrict the matrix
obstruction to the rational and field directions for the requested J.
No implication from a zero-line statement is used in this specialization. -/
namespace GreenGrid.Historical
open FieldTarget FieldTarget.PrimePairs

theorem pair_of_control (cap : AxisSparse.Control)
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (J : ℕ) : Pair K J := by
  constructor
  · intro P _
    obtain ⟨q,hq,h⟩ := cap ℚ
    exact ⟨q,hq.one_lt,(h P).mono fun _ hu s hs g _ => hu s hs g⟩
  · intro P _
    obtain ⟨q,hq,h⟩ := cap K
    exact ⟨q,hq.one_lt,(h P).mono fun _ hu s hs g _ => hu s hs g⟩

theorem matrix_pair (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (J : ℕ) :
    Pair K J :=
  pair_of_control (Recovery.control_of_matrix Recovery.matrix_obstruction) K J

#print axioms pair_of_control
#print axioms matrix_pair
end GreenGrid.Historical
