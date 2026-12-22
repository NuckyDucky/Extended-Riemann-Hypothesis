import GreenGridDecay
import GreenGridMatrix

/-! The historical matrix obstruction at J = 100000 supplies the two
directions for the cubic bound. This path uses tensor geometry. -/
namespace GreenGrid.Historical
open Filter
open scoped Topology

variable (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]

theorem cubic_rate : Decay F 3 (3920/3923) :=
  cubic_of_pair (matrix_pair F 100000)

theorem cubic_limit : Tendsto (fun n => tail F n 3) atTop (𝓝 0) :=
  (cubic_rate F).tends (by norm_num)

theorem cubic : BoundedTail F 3 1 :=
  (cubic_rate F).one (by norm_num)

#print axioms cubic_rate
#print axioms cubic_limit
#print axioms cubic
end GreenGrid.Historical
