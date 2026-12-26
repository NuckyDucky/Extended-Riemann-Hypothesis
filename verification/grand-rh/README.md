# Grand Riemann Hypothesis

[Goals.lean](Goals.lean) states critical-line goals in unitary normalization for zeta, Dirichlet, Dedekind, Hecke, modular and automorphic families. Where a catalogue is supplied, it determines the family.

[Cylinder.lean](Cylinder.lean) gives a conditional criterion for the positive symmetric powers of Δ. The theorem `power_trace` identifies the local character at every prime power. Given a tower and the estimates below, its critical-line assertion is equivalent to the prime score being at most one for arbitrarily large integers $N$.

* If the zeros of member $i$ in the open strip lie within $b\ge0$ of the critical line, its weighted contribution satisfies $\sqrt N\,P_i(N)\le A_i e^{3bN}$. The $A_i$ are summable and the starting scale is common.
* Each off-line zero of member $i$ in the open strip at distance $x$ forces $P_i(N)\ge e^{xN}$ eventually. The starting scale may depend on the zero.

[Energy.lean](Energy.lean) proves the finite prefix identity. [Tower.lean](Tower.lean) expands the character kernel and preserves positivity of quadratic forms. [DottieMajorant.lean](DottieMajorant.lean) gives elementary central-binomial estimates.

The analytic estimates and the arbitrarily late score bound remain inputs to the RH implication. These files claim no proof of RH, a zero-free region or automorphy.

See the [Lean 4.37 guide](../lean437/README.md) and the [grand-rh scope](../lean437/scopes/grand-rh.json).
