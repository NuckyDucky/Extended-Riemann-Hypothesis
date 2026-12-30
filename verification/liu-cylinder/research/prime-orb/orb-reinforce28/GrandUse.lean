import OrbGrand
import PulseChain

/-! The instance inherits all dependencies of the supported arithmetic. -/
namespace PrimeOrb.Grand

theorem supported : GrandRH.DedekindRH.{0} :=
  of_statement OrbArithmetic.ByChain.statement

#print axioms supported
end PrimeOrb.Grand
