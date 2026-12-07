# The discriminant-23 character count through height 31

If I start at the checked cutoff $447/16$, the 22 adjoining height cells take the count through $31$. The three new simple positive-height zeros lie on the critical line, in the intervals $(897/32,902/32)$, $(921/32,926/32)$ and $(946/32,951/32)$. Reflection supplies their three partners. [Previous count](DedekindDiscriminant23RightBandCount.lean#L75) · [Height-31 proof](DedekindDiscriminant23ThirtyOneCount.lean#L92)

If $|\mathrm{Im}\thinspace w|\le31$, the complete character count in the open critical strip and the count on the line are both $42$, with multiplicity. The splitting field's corresponding counts each equal the quadratic base count plus $84$. The factorization squares the character, so each character order contributes twice. [Counts and field transfer](DedekindDiscriminant23ThirtyOneCount.lean#L101)

If I supply RH for the quadratic base, the remaining condition for this splitting field is that the character be nonzero at every $w$ with $1/2<\mathrm{Re}\thinspace w\le7/8$ and $\mathrm{Im}\thinspace w>31$. The statement for all Dirichlet characters modulo 23 supplies that quadratic-base input. [Both exact equivalences](DedekindDiscriminant23ThirtyOneCount.lean#L161)

## The phase and the error

If I compute the oscillatory phase on the $2^{192}$ grid before returning to the Mellin interval scale, the original 384 nodes suffice for the adjacent cells. The four tables enclose the 37 Taylor coefficients at each center $28,29,30,31$. The height-dependent bound covers both values and first derivatives with error at most $75/10^{24}$ on their checked rectangles. [Phase enclosure](Gauss23PrecisePhase.lean) · [Analytic error](Gauss23RightHeightError.lean) · [Cell arithmetic](DedekindDiscriminant23ThirtyOneCount.lean#L75)

## Replay

Use the pinned Lean 4.35.0-rc3 toolchain and library paths containing the compiled imports of [the previous count](DedekindDiscriminant23RightBandCount.lean) and [Gaussian fixed-point arithmetic](GaussianFixedPointFast.lean). Lean compiled the seven attached modules and reported fourteen transitive axiom lists. The terminal declarations use `propext`, `Classical.choice` and `Quot.sound`. [Exact build and axiom output](discriminant23-thirty-one-count-audit.txt)

~~~powershell
& ./replay-discriminant23-thirty-one.ps1 -LeanBin '<pinned-lean-bin-directory>' -ImportPaths $imports -OutputFolder '<output>'
~~~
