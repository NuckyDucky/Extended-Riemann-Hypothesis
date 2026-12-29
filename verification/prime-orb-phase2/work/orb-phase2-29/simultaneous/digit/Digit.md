# Lifting a single test over a finite index type

[PrimeOrb.DigitBudget.lift](PrimeOrbDigitBudget29.lean) accepts any \(I:\mathrm{Type}\) with a Fintype instance. Assume \(\mathrm{Tests}(C,D,w)\), a family \(t:I\to\mathrm{Term}\ w\) of smallness B, and
\[
 \# I\,(Bw+1)^4\le 2^{\lfloor w/D\rfloor}.
\]
There is one integer \(f\) on all quadruples with \(|f(x)|\le 2^{Cw}\) at every \(x\), zero pairing with every raw contraction and nonzero pairing with the target. The theorem states the denominator with Lean natural division. It needs no auxiliary nonempty assumption or positive lower bound on B. The smallness hypothesis controls four face tables. No scaling of the exponent field is needed for the raw reading.

The signed expansion and digit rearrangement are adapted from [OrbDigits](../../../../../liu-cylinder/research/prime-orb/comparison/OrbDigits.lean). The original finite-ordinal statement is also visible in the loaded EquivProbe at declaration 3459267 of the publication profile. The new application takes the product of I with four digit positions, then invokes the original binary tests once. The capacity proof keeps the inequality stored in the crossing constructor and avoids the projection declaration. It does not relax width legality.

The only explicit module import is PrimeOrbWidthBudget29 with the exact ordered energy libraries. DigitImport appends the checked result to those libraries. Evidence records source, object and receipt hashes. [The proof](../../../../reports/orb-phase2-29/simultaneous/digit/evidence/PrimeOrbDigitBudget29-1.log) and the full direct graph both passed. [The graph walker](PrimeOrbDigitAudit29.lean) checked 5,597 declarations including the root, zero missing, the standard three axioms, and 15 OAI names all in Crossing. It required capacity, casesOn and rec. It excluded Term.width, the earlier Digits.lift and piece constants, and the named price, host and compression suppliers. This is a conditional theorem. The input Tests remains an explicit premise.
