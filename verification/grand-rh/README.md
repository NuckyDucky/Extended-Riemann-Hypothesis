# Grand Riemann Hypothesis

[Read the 34-page preprint](../../docs/preprints/2026-12-26/PrimeCylinder.pdf) · [Source and review](../../docs/preprints/2026-12-26/README.md) · [Reproduce the calculations](checks/README.md)

## Reversible coefficients

I use the same addresses for all members of a family. [PrimeSupport](PrimeSupport.lean) characterizes multiplicativity by the support of the formal logarithmic derivative. [EulerWords](EulerWords.lean) and [CatalogueMap](CatalogueMap.lean) give the inverse and the exact finite cutoff theorem. [GenericPower](GenericPower.lean) proves the local power-sum formula. The [classical and Delta inputs](FamilyInputs.lean), [field counts](FieldInputs.lean) and [Hecke inputs](HeckeInputs.lean) implement the maps. [StandardMap](StandardMap.lean) and [CatalogueMap](CatalogueMap.lean) prove a common disk criterion under explicit analytic and multiplicativity assumptions. The catalogue is supplied.

## Supporting arguments

- [Energy and multiplicities](notes/Energy.md), [nested prefixes](notes/Nested.md), [joint families](notes/JointFamily.md), [transfer to primes](notes/PrimeTransfer.md), [the Delta tower](notes/Tower.md), [its upper bound](notes/DottieBound.md) and [filtered windows](notes/WindowReadings.md).
- [Ordered quaternions](notes/Ordered.md), [sign classes](notes/SignClasses.md), [reversible words](notes/OrderedLong.md), [fixed pieces](notes/FixedPieces.md), [orientation and the one-bit price](notes/Orientation.md) and [reversal under squaring](notes/SquareLong.md).
- [Eight branches](notes/EightLimits.md), [infinite filters](notes/InfiniteFilter.md), [capacity](notes/Capacity.md), [matching price](notes/MatchingBudget.md), [mixed sampling](notes/MixedScan.md), [separate budgets](notes/SplitBudget.md), [joint price](notes/JointPrice.md) and [cost in whole prime letters](notes/LetterCost.md).

These are written arguments with links to the corresponding Lean statements and finite checks. Orientation uses the historical width comparison as an explicit input. The clean grand-rh scope has 44 roots and four imported project modules. It excludes historical tensor dependencies.

## Critical-line criteria

[Goals.lean](Goals.lean) states critical-line goals in unitary normalization for zeta, Dirichlet, Dedekind, Hecke, modular and automorphic families. Where a catalogue is supplied, it determines the family.

[Disk.lean](Disk.lean) proves `riemann_iff`, an unconditional equivalence in Lean with Mathlib’s Riemann hypothesis. For $\varphi(z)=(2+z)/(1-z)$, take the Taylor coefficients $a_k$ at zero of

$$
\varphi'(z)\left(\frac{1}{\varphi(z)-1}-\sum_{n\ge1}\frac{\Lambda(n)}{n^{\varphi(z)}}\right).
$$

The input is the full von Mangoldt series, absolutely convergent near zero. The open condition is that for every $0<r<1$ the partial sums of $\sum_k |a_k|r^k$ stay bounded.

[Characters.lean](Characters.lean) proves `dirichlet_iff` unconditionally in Lean. The critical-line assertion for all Dirichlet characters is equivalent to the zeta bound above together with the same boundedness condition for each primitive nonprincipal character $\chi$, using the Taylor coefficients of $-\varphi'(z)\sum_{n\ge1}\chi(n)\Lambda(n)n^{-\varphi(z)}$. These tests also use the full convergent series near zero. The bounds remain open.

[Cylinder.lean](Cylinder.lean) gives a conditional criterion for the positive symmetric powers of Δ. The theorem `power_trace` identifies the local character at every prime power. Given a tower and the estimates below, its critical-line assertion is equivalent to the prime score being at most one for arbitrarily large integers $N$.

* If the zeros of member $i$ in the open strip lie within $b\ge0$ of the critical line, its weighted contribution satisfies $\sqrt N\,P_i(N)\le A_i e^{3bN}$. The $A_i$ are summable and the starting scale is common.
* Each off-line zero of member $i$ in the open strip at distance $x$ forces $P_i(N)\ge e^{xN}$ eventually. The starting scale may depend on the zero.

[Energy.lean](Energy.lean) proves the finite prefix identity. [Tower.lean](Tower.lean) expands the character kernel and preserves positivity of quadratic forms. [DottieMajorant.lean](DottieMajorant.lean) gives elementary central-binomial estimates.

[Nesting.lean](Nesting.lean) shows how each segment carries the incoming complex prefix sum forward and expresses stopped energy as a sum over pairs with weight $w(\max(n,m))-w(X)$. For nonnegative energies $U_k$ sampled at doubling depths $2^k$, the stack $\sum_k 4^{-k} U_k$ converges exactly when its partial sums share a bound at arbitrarily large depths. Lean does not establish an analytic implication from this stack to RH.

For the cylinder criterion, the analytic estimates and the arbitrarily late score bound remain inputs to the RH implication. These files claim no proof of RH, a zero-free region or automorphy.

See the [Lean 4.37 guide](../lean437/README.md) and the [grand-rh scope](../lean437/scopes/grand-rh.json).
