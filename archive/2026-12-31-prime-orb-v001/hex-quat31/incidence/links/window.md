# Window transfer

Written comparison for [Transfer.md](../Transfer.md) and [PhaseSigned29.lean](../../../phase-signed29/PhaseSigned29.lean#L70). No new compiler run.

## A fixed region suffices

Use PhaseSigned29.interval (line 185) to fix a single a with u=a exp(t) in H for 0≤t≤c. Put U=region L a, D=|U|/6≤Q, h=b/m, y_p=shift X p, W(y)=window X b c y and F(y)=P_N(ωy) from Transfer. On U⊆box b we have 1−ε≤F≤1. Compare the **moving phase** y_p+t with fixed region U, retaining all of L. Define

    Z = (1/c) ∫_U F(y)(W(y)−c/6) dy,   D_F = ∫_U F(y) dy/6.
    Z + D_F = (1/c) ∫₀ᶜ Σ_p wt(p) 1_U(y_p+t) F(y_p+t) dt.

The second identity follows by translating each finite prime term, or applying adjoint to U∩{F≥r} and integrating 0≤r≤1. Endpoints touching are counted once. Each harmonic applied to the moving prime includes the known factor exp(ikωt), requiring both quadratures if rotating fixed-frequency data. All prime selections still depend on t. On the integral side each term is a sine-antiderivative difference on U∩[y_p,y_p+c]. No harmonic-by-harmonic absolute values or partition-cardinality loss occur.

By swept (line 159), if every allowed core weight is ≥Q+h then Z ≥ (1−ε)(Q+h)−D_F. Thus **Z < (1−ε)(Q+h)−D_F** suffices for a strict good dilation. It allows cancellation between positive and negative parts of W−c/6 inside U. The simpler upper Z ≤ (1−η)h suffices if ηh>ε(Q+h), e.g. scalar test m=1024,b=32,q=2,N=10 has ε=1/184756 and η=1/100 works. For StrictSigned use one q>1, every P and eventually every scale as in line 225.

Even keeping Transfer's original unshifted clock, average_bound (line 89) gives mean S ≤ excess/c + εD for L by F≤1 on primes and F≥1−ε on the baseline. The moving version improves this to Z≤excess/c. In particular WindowBound at line 241 supplies Z≤C/(cm) eventually. The weaker exact older hypothesis excess<ch already implies StrictSigned directly, but need not give a fixed fractional margin. Do not multiply a single-interval error by an assumed small number of components. [Scale.lean](../../../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean#L36) allows m^100 intervals for L and gives no analogous core count.

**Direction check.** For an abstract nonnegative window on U=[−1,1], c=1, W=1/3 on the left half and zero on the right, every even F gives Z=0 although the integrated positive excess is 1/6. This tests the one-way comparison only. It does not claim this W is a prime window. Estimating Z for actual primes remains conditional.

## Catalogue review

The first cross-project lead for adjoint (lib-phase-signed29-181d308193, 9b3e5d26ec1e7dfd9a8c76c3dad7074c82fe7bcc4b3db97a88da1a7e5ecff38e) was [ProbePoint.lean](../../../phase-probe-orb29/ProbePoint.lean#L74). geometric_band uses physical_band and quat_frame with actual exact isotropic points and turn divisors for m>23. It supplies a tapped equality for derivedAverage W and additive error ≤8 log(4)/(m² b^98), not a bound on Z. Loaded full audit 8cc1fdec3a3c8d9cde15380f2a421667fd2cfbf0038ada374d6e6c18f665b231 found both direct edges, zero missing.

[SineFilter31.lean](../../../orb-lean31/SineFilter31/SineFilter31.lean#L29) pin 4e75f05695ec3679115be827c7fe4c1bfc861b3610b3d9c1c4cb65d4a8b33692, source 3f8b36b48f06a46cfb066675e243c772ad33872b79b439016fcf1d6e50156050. Workflow matched, full loaded graph 27cb59578a96431faf62de6e82c90bc68146c2e686676b35987c603bcdf2b78f complete, zero missing, three standard axioms. centered → remove value-only at line 50. remove uses j outside the remaining indices to rewrite the modified wave as the l±1 average minus cos θ_j times the center. centered still needs all three bounds from the larger integer radius, pays 1+|cos θ_j| per deletion and inducts. signed (line 67) uses centered at q=1, only indirectly remove. Colliding cosines make extraction vacuous. Even an isolated sine atom bound cannot supply a signed cosine upper with continuous baseline. No second direct use identified in this module.

