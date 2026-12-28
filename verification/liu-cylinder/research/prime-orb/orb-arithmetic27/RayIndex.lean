import ArcIndex
import RayMertens
import RayChebotarev

/-! ## Exact statements for the pointwise arithmetic conclusions -/
open OrbArithmetic
open OrbArithmetic.Sharp
open OAI.NumberTheory.ExtendedRiemannHypothesis

#print Primes.IsFrob
#print Primes.mass
#print Primes.Splits
#print Sharp.Stable
#print Sharp.event
#print Sharp.selected
#print Sharp.betweenPrimes
#print Sharp.through
#print Sharp.Li
#print Sharp.Both
#print Sharp.ClassEstimate
#print Sharp.intervalsAt
#print Sharp.control
#print Sharp.windowRate

#check Varying.bands_wide
#print axioms Varying.bands_wide
#check Sharp.transfer
#print axioms Sharp.transfer
#check Sharp.pointwise
#print axioms Sharp.pointwise
#check Sharp.parity_lower
#print axioms Sharp.parity_lower
#check Sharp.anchor
#print axioms Sharp.anchor
#check Sharp.delayed
#print axioms Sharp.delayed
#check Sharp.sharp_window
#print axioms Sharp.sharp_window
#check Sharp.sharp_all
#print axioms Sharp.sharp_all
#check Sharp.all_intervals
#print axioms Sharp.all_intervals
#check Sharp.global_intervals
#print axioms Sharp.global_intervals
#check Sharp.mertens
#print axioms Sharp.mertens
#check Sharp.prime_intervals
#print axioms Sharp.prime_intervals
#check Sharp.closed_primes
#print axioms Sharp.closed_primes
#check Sharp.indicator
#print axioms Sharp.indicator
#check Sharp.full_event
#print axioms Sharp.full_event
#check Sharp.split_event
#print axioms Sharp.split_event
#check Sharp.relative
#print axioms Sharp.relative
#check Sharp.chebotarev
#print axioms Sharp.chebotarev
#check Sharp.split_interval
#print axioms Sharp.split_interval
