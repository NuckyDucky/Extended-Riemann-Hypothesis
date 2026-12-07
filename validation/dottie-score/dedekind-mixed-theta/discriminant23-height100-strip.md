# The full strip at heights ±100

If $0<\mathrm{Re}\thinspace  w<1$ and $(|\mathrm{Im}\thinspace  w|-100)^2\le 5/64$, both discriminant-23 field continuations and the completed class-character fold are nonzero at $w$. The two height intervals are closed, with half-width $\sqrt5/8$. The theorem covers the critical line. [Lean theorem](DedekindDiscriminant23Height100StripBand.lean)

## Use the exact degree-64 moment

If a positive quadrature rule matches its moments through degree $n$, then I can sum the first omitted Taylor term at its actual node $u$. The composite rule gives the exact sum $L^{n+1}/(2(n+1)!)$ for the half-integral moment $u^n/n!$. If $Lr/(n+1)\le q\le 1/2$, I take the first omitted term and apply the exponential bound one degree later. The Taylor remainder for the folded rule is at most $D(1+2q)L(Lr)^n/(n+1)!$, where $D$ bounds its density. [Exponential tail](CenteredExponentialSum.lean) · [Folded rule](RationalFoldedMellinTaylor.lean) · [Exact moment](RationalPanelPowerMoments.lean)

If I set $L=5$, $n=64$, $q=1/32$ and $r=3/8$, the same 64 panels give an analytic error at most $49/10^{71}$ at heights up to 101. The two existing coefficient enclosures cost at most $2/10^{72}$ per polynomial after I sum the powers of the displacement. Each reading's final absolute error is at most $1/(2\cdot10^{69})$. [Scaled moment error](Discriminant23ClassMellinExactPanel.lean) · [Model error](DedekindDiscriminant23Height100ExactDisk.lean)

## Cover the full width

If I evaluate the saved reciprocals on the radius-$3/8$ disk, then the base and character residuals are at most $10^{-7}$ and $2/5$. With the pole factor and model errors included, the two total budgets are at most $0.0260101$ and $0.975$. Lean checks the four widened polynomial bounds with `decide +kernel`. [Polynomial bounds](Height100ExactDiskChecks.lean) · [Nonvanishing budgets](DedekindDiscriminant23Height100ExactDisk.lean)

If $1/2\le\mathrm{Re}\thinspace  w<1$, then the squared real displacement from $3/4$ is at most $1/16$. A squared height displacement of at most $5/64$ gives a total of at most $9/64$, the squared disk radius. Reflection across the line gives the other half of the strip, and conjugation gives the band at negative height. The same-input factorization then gives nonvanishing of the quadratic continuation and the class-character fold. [Strip proof](DedekindDiscriminant23Height100StripBand.lean)

## Replay

Use the pinned Lean 4.35.0-rc3 toolchain and the compiled imports from the [height-100 kernel replay](discriminant23-height100-kernel.md). The strip replay rechecks the wider error and polynomial bounds and composes them with the two existing coefficient tables. The original eight trace shards were checked in the [PR #116 replay](https://github.com/NuckyDucky/The-Super-Zeta-Function/blob/dd43f27cf591908c728ca6a66768baa01c6e84ed/validation/dottie-score/dedekind-mixed-theta/height100-kernel-replay-and-axioms.txt). [Strip replay and axiom output](height100-strip-replay-and-axioms.txt)

~~~powershell
& ./replay-height29-exact-bounds.ps1 -Lean '<pinned-lean-binary>' -OutputDirectory '<output>' -Imports $imports -Height100Strip
~~~
