# How much does the high-digit receiver need?

For a digit prime \(Q\) with rational prime \(q=Q.q\ge 10^6\), the matched construction now certifies at least

\[
 700+\left\lfloor\frac{16\,000\,479\,999}{\log q}\right\rfloor
\]

fewer high-digit slots per coordinate than the earlier explicit bound. All logarithms are natural. This comparison fixes both halves of the construction, their precision exponents and the plans. It compares two **sufficient thresholds**. It does not determine the smallest possible receiver or promise that a finite computation at a small scale will work.

The actual comparison is [Channel.paired_labels](BudgetLabels.lean), checked in [BudgetLabels.log](BudgetLabels.log). [ByBudget.receiver](BudgetReceiver.lean) and its [axiom output](BudgetReceiver.log) carry it through the prime-excess test with the supporting library. The bound that began as a conditional arithmetic calculation in [OrbCharge](OrbCharge.lean) now has a supplier on this channel.

## What pays for the improvement

Write \(d=[K:\mathbb Q]\), \(A_0=1000q^2\), \(N=mb^2\) at the given scale. On one half let \(I\) be the chosen exponent, \(P=2I+\log q\), and \(M\) its slack. Use primes for the other half. Put

\[
 F=\log|\mathrm{WidthBox}_K(M+\mathrm{carryOverhead}(Q))|,\qquad
 U=d(M+\mathrm{carryOverhead}(Q)+\log 3).
\]

The box count gives \(F\le U\). The old rule paid the upper bound for every half. We can use the actual log cardinality. The notation \(H=\log|\mathrm{Packet}(Q)|\) includes the common packet charge.

| Part | Explicit older loss | Repriced loss at this scale |
|---|---|---|
| First half | \(2P+\log q+U\) | \(P/A_0+F+4P/N+(m/N)\log q\) |
| Reflected half | \(2P'+\log q+U'\) | \(P'/A_0+F'+4P'/N+(m/N)\log q\) |
| Shared | \(H+\log q\) | \(H+(m/N)\log q\) |

Let \(M_{\rm old}\) be the sum of the middle column. The new column sums to \(L+R_s\) where
\[
 L=(P+P')/A_0+F+F'+H,\qquad
 R_s=\frac{4(P+P')+3m\log q}{N}\ \longrightarrow\ 0.
\]
The finite-scale statement retains \(R_s\). The two constants alone are compared at the limit.

* [BudgetSeeds](BudgetSeeds.lean) retains the high-digit precision witness selected before the profile and sample. It also recovers the original supply by forgetting the extra information. Both \(I\) and \(I'\) are at least \(20\,000\,600\). [Lean log](BudgetSeeds.log)
* [OrbReserve](OrbReserve.lean) bounds the running precision charge at position \(j\) by
  \[
    a_j=\min\{2/(N-j+1),\,4/N\}+(N-j+A_0)^{-1}.
  \]
  In the low part \(2j<N\) the first term pays the next debit. In the high part the same precision witness gives \(\tau\le(N-j+A_0)^{-2}\), paid by the increase of the reciprocal. Thus \(a_j+\tau\le a_{j+1}\) and \(a_N\le4/N+1/A_0\). This proof uses Mathlib alone. [Lean log](OrbReserve.log)
* [BudgetWalk](BudgetWalk.lean) proves the price inequality at each step and iterates it. [BudgetEnd](BudgetEnd.lean) applies it to the actual carry map and proves the original result type with the smaller debit. [Step log](BudgetWalk.log) and [payout log](BudgetEnd.log)
* [BudgetLabels](BudgetLabels.lean) constructs both bounds for the same input schedules. It also keeps the overlap loss at \((m/N)\log q\) using the slot fit constraint. For either bound the sample is chosen before the report. The comparison does not require samples belonging to different witnesses to be equal.
* [OrbConcrete](OrbConcrete.lean) and [its check](OrbConcrete.log) account for the numerical constants. Each half saves at least \((2-1/A_0)P+\log q\). The smaller value \(P_0=40\,001\,200+\log q\) satisfies \(P_0/A_0<1/200\). Counting the common \(\log q\) as well gives
  \[
    M_{\rm old}> L+7\log q+160\,004\,799.99.
  \]

## Why this produces a receiver

For \(n>0\) the full high-digit vector has \((q^k)^n\) possible labels. Its normalized price is exactly \(k\log(q)/100\). The first slot count with strictly positive limiting margin is
\[
 i_q(L)=\begin{cases}
 0 & L<0,\\
 \lfloor 100L/\log q\rfloor+1 & L\ge0 .
 \end{cases}
\]
At an integral threshold the extra slot is necessary for strict positivity. Translating by whole slots and using monotonicity gives the stated saving. The [count and strict inequality](OrbCharge.lean) use only Mathlib.

[ByBudget.receiver](BudgetReceiver.lean) chooses a fixed \(C\) and losses before the slot count. For **each fixed** \(k\) and \(T<k\log q/100-L\), the matching price test holds for every sufficiently large scale. That starting scale may depend on \(k,T\). Take \(k=i_q(L)\) and \(T\) equal to half its positive margin. [PriceBridge.clash](../orb-arithmetic27/BridgeFirst.lean) applies the actual prime-excess upper estimate at that same scale. A positive constant cannot persist under an upper bound tending to zero. The Galois no-excess conclusion feeds control, the number-field result and the project statement.

The alphabet, reserve and numerical comparisons are isolated arithmetic. The seed production, step and carry machinery, analytic upper estimate, and recovery to the final statement still use project suppliers. A Lean axiom check reports logical axioms. It cannot tell whether a retained theorem comes from a particular project.

## Keeping the high offset and improving the carry allowance

There is a second comparison for the **same high seed** and a common cutoff \(R\). Use \(A\) for this seed's offset, distinct from \(A_0\) in the reserve calculation. Write \(c=\log(q)/d\), \(P(x)=q(4\log x)^4\), \(X=\max(A,R)\). A good cutoff bounds both \(P(x)\) and \(2\log x\) by \(cx/2\) for \(x\ge R\).

The previous slack was \(Q.C+\log 2+c(A+R)\). The new one is
\[
 Q.C+\log 2+P(X)+\min\big(2\log R,\max(0,2\log(4/c)-2)\big).
\]
[OrbSlope](OrbSlope.lean) uses the decreasing ratio \(\log^4(x)/x\) above \(e^4\), and treats \(2\log k\) separately because the offset belongs only to the first term. It proves a saving of at least \(cA/2\) on each side. [Lean log](OrbSlope.log)

The tighter [OrbSharper](OrbSharper.lean) comparison sets \(r=840897/10^6\) and \(Y=\max(A/e^{(1-r)q},R)\). As \(A\ge e^q\), one has \(\log X\le (\log Y)/r\). The fourth-power contribution and the unshifted tail together cost at most \(cY\) since \(r^{-4}+1/128000000\le 2\). This improves the saved slack on **each** side to at least
\[
 c(A+R-Y)\ \ge\ c(e^q-e^{rq}).
\]
[Lean log](OrbSharper.log)

The [seeds](EnvelopeSeeds.lean), [two label bounds](EnvelopePayment.lean) and [simultaneous test](EnvelopeReceiver.lean) preserve the common cutoff. The combined sufficient threshold therefore drops by at least
\[
 700+\lfloor 16000479999/\log q\rfloor
 +\lfloor200(e^q-e^{0.840897q})\rfloor .
\]
For this particular comparison the old carry charge uses its linear upper allowance. The conclusion concerns two schedules. At the same \(C\) both certify a common strictly positive test margin on sufficiently large scales. The samples can differ. See the [seed](EnvelopeSeeds.log), [price](EnvelopePayment.log) and [receiver](EnvelopeReceiver.log) checks. The conjectural and further variations in [Envelope](Envelope.md) and [Height](Height.md) are recorded separately from Lean evidence.
