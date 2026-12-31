# Joint31 source and capture review

31 December 2026. Independent source and log review, no new Lean run. This review does not issue an award or assert a complete dependency audit.

## Exact consumer

[Joint31.lean](../joint/Joint31.lean) imports Sharp31, Mass31, Cube31, Mixture31 and SignedDeletion31 in that order. These are module imports. [Libs.json](../joint/Libs.json) separately lists the ordered library roots used to resolve them. The module is a standalone consumer with ten theorem statements and one definition. [Check1.log](../joint/Check1.log) records Lean 4.37.0 and ten printed axiom reports using only the standard three axioms. The inspected source SHA-256 is 7e4addf85259fff47b3f0480a022a3bea0c4b892446c619ab08f39f4875a8536.

* E31.signed_at uses coeff_at at positive norms and identifies coeff true with the difference of the actual signed representation counts divided by two. This uses the same forms as [the sharp theorem](Sharp.md), with coefficient order true for signed and false for mass.
* E31.periodic_actual, E31.sharp_actual and E31.harmonic_actual instantiate the two periodic interfaces with $c>0$ integral and the signed harmonic upper bound for every natural cutoff. The sum domains are inclusive and start at 1. The complex weight on ℤ is bounded pointwise by one. Real cutoffs are restored later by taking natural floors.
* E31.inverse_harmonic proves exactly the cubed absolute inverse harmonic inequality of [Review §3](../../digest31-review/Review.md) for every integer $D\ge1$. The coefficient $(5401/2520)^2$ and polynomial $1+6\log D+(9/2)(\log D)^2$ have the stated normalizations. All coefficient hypotheses in the generic box result are supplied.
* E31.optimal_mixture gives the exact equivalence for all nonnegative integers $v,w$ between the pointwise comparison $u^{*(v+w)}\le m^{*v}*a^{*w}$ and $2w\le v$. This includes the convolution unit at zero exponent. The necessary condition uses the actual turn at 2.
* E31.deletion is [Review (4)](../../digest31-review/Review.md), with the enlarged real domain $X\ge0$. It filters by coprimality with the product of a finite set of primes and uses $\gcd(c,p)$ for the linear term and $\gcd(c,p^2)$ for the quadratic term. E31.Mass.determinant_eq identifies the latter numerator with the absolute quadratic character, including the vanishing term at 23. The empty prime set is allowed.
* E31.squarefree is [Box.q](../harmonic/Box31.lean#L202) at the actual signed inverse and signed form sequence. It sums over positive square divisors with $d^2\mid n$. E31.sqrt_floor gives the two exact comparisons between the floor of $X$ and the square of $D=\lfloor\sqrt X\rfloor$, including perfect squares. E31.squarefree_reduced is the first inequality in Review (6) and preserves $\gcd(c,d^2)$. E31.squarefree_bound is its final estimate cubed, which is equivalent over nonnegative reals. The proof uses the original form estimate at each reduced period and the two mass harmonic estimates. The finite arithmetic statement itself makes no claim of ideal-character identification, prime extraction or a bound on a signed long component.

## Supplier checks

* [CubeBase31](../cube/CubeBase31.lean) treats the prime-power cases separately. The inverse cube vanishes above exponent six. For the turn at a prime, the coefficient comparison uses the exact finite cases through six and a lower bound on the mass times signed convolution via turn_floor. The other rows compare with the unsigned mass. [Cube31](../cube/Cube31.lean) supplies the actual coefficients, both multiplicativities, inverse identity, inverse powers, recurrence and prime types. In particular 23 is its own case and the turn at 2 comes from two_balance. [Mixture31](../cube/Mixture31.lean) multiplies nonnegative coefficient comparisons only after grouping copies into triples and individual masses. At a turn the prime coefficient requirement is $v+w\le 2v-w$, giving the converse.
* [Eps31](../eps/Eps31.lean) identifies epsilon with the real cast of the Legendre symbol and proves a one-sided harmonic bound at every natural cutoff. The exact value at 9 fixes the constant. [Mass31](../mass/Mass31.lean) separates 2 and 23 from the odd unramified reciprocity argument. Its mass counts $(A+2B)/2$, while the signed coefficient in Joint31 is $(A-B)/2$. The prime-power recurrence and multiplicativity yield $m=\mathbf1*\varepsilon$. This supplies the harmonic bound via Box.mass_eps.
* [Box31](../harmonic/Box31.lean) takes the one-sided signed harmonic bound inside nonnegative sums over the two mass coordinates. The final majorant uses $Y=D^3$ and the harmonic bound on the convolution of two all-ones functions. Its square-divisor rearrangement maps $d$ to $(d,n/d^2)$ with the upper square cut. Period reduction applies to the integer argument $d^2 k$ of the weight. There is no assumption of multiplicativity on the weight.
* [Deletion31](../delete/Deletion31.lean) restricts the inverse to prime support and uses the vanishing at exponents above two for the finite product. [FreeMask31](../delete/FreeMask31.lean) gives a separate refinement when mask primes divide the period. [SignedDeletion31](../delete/SignedDeletion31.lean) instantiates the inverse identity and translates the cost to the signed row. The joint bound uses signed_bound and does not require the additional free-mask divisibility condition.

## Independent capture checks

[JointCheck.py](JointCheck.py) produced [JointEvidence.json](JointEvidence.json) without invoking Lean or changing the engine. All eleven module sources, logs, captured receipt files, pooled evidence files, raw objects and object-pool bytes matched. Every selected receipt manifest agrees on Lean 4.37.0, the toolchain manifest pin and the store pin. The early single-module or partial-project pins and the assembled cube and deletion pins agree on every overlapping module. For the 142 printed names in the successful logs, the order agrees with the matching source and the reported axioms lie in the set propext, Classical.choice and Quot.sound. This counts reports of definitions as well as theorems.

| Module | Position in the 15 ordered library roots, starting at 1 | Reports |
|---|---|---:|
| Joint31 | Consumer | 10 |
| Sharp31 | 1 | 59 |
| CubeBase31 | 2, 12 | 10 |
| Cube31 | 2 | 6 |
| Mixture31 | 2 | 7 |
| Deletion31 | 3, 4, 5 | 9 |
| FreeMask31 | 3, 4 | 5 |
| SignedDeletion31 | 3 | 4 |
| Mass31 | 13 | 11 |
| Box31 | 14 | 10 |
| Eps31 | 15 | 11 |

All three repeated bindings were the same files by filesystem identity. The first seven supplier modules use pool hardlinks. The last three use raw captures with equal SHA-256 and distinct file identity from the pool. The direct non-Mathlib imports in each of the eleven sources resolve to the same object hashes in their own capture paths and in Joint31's paths. EllipseCRT30 resolves at 6, EllipseInverse at 8, EllipseLattice and EllipseCycle at 10. Roots 7–11 exactly preserve [the historical library order](../../ellipse-inverse30/Libs.json).

The Joint31 receipt hash is 902bf6b2917f75fa3e72435b5917e5d953aaf7d900f9a302f9edf7fabf088bd1. Its receipt revision is 64a74ee34e25c49a5593367da32838994669be96ef249fc783310f0e2d5bb611. The object hash is 825965063265e2545c15e27609efe13efe8de96e149f0e8bf29ea13eb0335eda. The shared-check receipt is a source and object binding. A full dependency audit, fresh kernel replay and any registry action remain outside this review.


