# Which regular scales exist?

The parameter \(c\) in this note is the positive lower bound on dilation length in [ScaleParams](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean). It is distinct from the digit constant \(\log q/d\). The exponent \(J\) is at least \(100000\).

## Exact answer at finite size

[finite_iff](ScaleRange.lean) gives the complete test. For natural \(q,b,u,r\), a scale with exactly these values of \(q,b,u,\#H\) exists if and only if
\[
  q>1,\quad b\ge2,\quad b^J=q^u,\quad q\le b^2,\quad
  cJ\log b\le r,\quad cr\le2\log b.
\]
The two length conditions apply to the same integer \(r\). Necessity comes from logarithmic volumes of the fundamental and dilation bands. Sufficiency uses the single fundamental interval \([1/b,q/b]\) and exactly \(r\) abutting cells covering the entire dilation range. The theorem includes composite bases.

## Exact asymptotic answer

[exact_range and inhabited](ScaleRange.lean) prove
\[
 \text{at least one scale exists}
 \quad\Longleftrightarrow\quad
 \text{arbitrarily large scales exist}
 \quad\Longleftrightarrow\quad
 q>1\ \text{and}\ c^2J<2 .
\]
At equality both estimates force \(r=c\log m\) with \(m=b^J\). Then \((\log(m^2))^2=2Jr^2\). [OrbCutoff](OrbCutoff.lean) excludes this integer identity via Mathlib's transcendence of a nonzero logarithm of an algebraic number.

Below the cutoff, take \(b=q^n\) and \(r=\lceil cJ\log b\rceil\). The proof works for every
\[
 n\ge \max\!\left(1,\left\lceil\frac{c}{(2-c^2J)\log q}\right\rceil\right).
\]
This is a sufficient starting point. Smaller exponents can be checked using the exact finite test.

The [Mathlib calculation](OrbCutoff.log) and [scale construction](ScaleRange.log) have separate compiler receipts. The scale test addresses existence of a regular input. Whether it carries a prime excess is a further arithmetic property.

## One receiver at fixed J

[Feasible.uniform](ScaleUniform.lean) fixes a Galois number field, a digit prime \(Q\) with \(q\ge10^6\), and \(J\ge100000\). Choose the two prices, the embedding, the integers \(C,I,I'\), the allowances \(M,V,L\), a strictly positive gain \(T\) and a lower bound on \(b\), all before choosing \(c\) or a scale. At every actual scale with that \(J\) and sufficiently large \(b\), the large allowance fits. Eventually in sample size, every fitting depth at least the small allowance threshold admits the nested test. The sample may depend on that depth. All its readouts use the same sample. The threshold in sample size can depend on the scale.

The construction temporarily substitutes a standard regular band with exactly the same \(b,m,u,L,\mathrm{core}\). Here the \(L\) in a scale denotes its low band. Admissibility and the test data transfer back. Transporting actual prime excess needs a separate argument. [Feasible.away](ScaleUniform.lean) preserves the original high band and all its prime values by decreasing the regularity parameter to a fixed positive floor. Thus one cutoff in \(b\) excludes excess simultaneously for all \(c\) above that floor. [Lean check](ScaleUniform.log).

## Why the lower floor matters

[Moving.shrink](MovingBand.lean) keeps the low data and replaces the high band by exactly one interval
\[
 [1,1+1/(4bX)],\qquad X=m^2b^{100}.
\]
Given any \(B,R,\delta\) with \(\delta>0\), [Moving.large](MovingBand.lean) gives \(b\ge B\) and \(0<c<\delta\) where **every** point of the interval and every direction \(g\) has prime weight strictly above \(\log(q)/d+b/m+R\), with \(d=[K:\mathbb Q]\). One can also ensure the original excess criterion. This refutes a single no-excess cutoff for all positive \(c\). [Lean check](MovingBand.log).

The stronger [Moving.coexist](ScaleTogether.lean) chooses the prices and digit thresholds first, then gives the surplus and the positive price test on the **same scale**. This is consistent with the fixed-parameter result. The price argument proving exclusion at fixed \(c\) uses an exponent in \(0<\alpha<c^2/d\). As \(c\) shrinks, that interval has no common positive exponent. [Lean check](ScaleTogether.log).

The existence construction uses [Peak.peaks](../orb-arithmetic27/WidthPeaks.lean). Its [project dependency paths](engine/Peak.paths.json) pass through the sharp control and transfer estimates. The [full dependency walk](engine/Peak.all.json) was complete and did not reach any of the three new statement endpoints. The sharp estimates remain inputs. The three checks in this section are source builds against the supported project. The original combined Pulse replay predates them.
