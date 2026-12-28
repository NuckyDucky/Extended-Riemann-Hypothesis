# What the high digit really costs

**The main quantitative result compares actual alphabet sizes.** Let \(q\ge10^6\) be the rational prime of the given digit data. Write \(d=[K:\mathbb Q]\), \(c=\log q/d\), \(C=Q.C\) and
\[
 j=\lfloor e^q-e^{q/4}\rfloor.
\]
For each half, the old allowed carry box contains at least \(q^j\) disjoint copies of the smaller one. This statement also holds for the two difference sets. Both boxes use precisely the same carry overhead. It compares *all allowed labels* in the two boxes. A particular sample can occupy a proper subset.

[PulsePayment](PulsePayment.lean) carries the box comparison through the actual price inequalities. [PulseReceiver](PulseReceiver.lean) uses the resulting receiver to test prime excess. Both statements still rely on the other Orb and OpenAI inputs. The [packing argument](OrbPacking.lean) itself needs the digit-prime, residue and width-box interfaces. It does not use the pricing or tensor libraries as premises.

## Three thresholds with the same data

Let \(i(L)\) denote the first slot count with \(k\log q/100>L\). It is \(\lfloor100L/\log q\rfloor+1\) for \(L\ge0\). [Budget](Budget.md) explains the strict inequality, the two precision exponents and the finite-scale remainder \(R_s\).

| Schedule | Carry payment | Loss used at scale \(s\) | Sufficient slot count |
|---|---|---|---|
| Original accounting | Linear upper allowance for the wide box | \(M\) | \(m=i(M)\) |
| Exact wide box | Log cardinality of the wide box | \(V+R_s\) | \(v=i(V)\) |
| Exact smaller box | Log cardinality of the smaller box | \(L+R_s\) | \(l=i(L)\) |

The two **exact** charges differ at every scale by at least \(2j\log q\) because the remainders agree. The extra precision saving compares the first and second rows. Lean checks both comparisons jointly.

\[
 \begin{aligned}
 v-l &\ge 200 j,\\
 m-v &\ge 700+\left\lfloor16\,000\,479\,999/\log q\right\rfloor.
 \end{aligned}
\]

These two differences add. The exponential saving in [the earlier, additive schedule](Budget.md) is an alternative comparison. Adding that one again would count the same width twice.

The comparison uses one chosen high bank per half, one common cutoff, the same two exponents, and the same packet charge. All three rows can be supplied with the lower pulse height below. The original upper allowance is an explicit earlier formula applied to the same offset and cutoff. The argument does not compare the new receiver with every possible witness to an old existential theorem. The two exact prices need no linear upper estimate on the difference.

## Reducing the pulse height

Let \(k\ge1\) be the gap to the last digit, \(\omega=1000q^2\) and \(A\) the original high-bank threshold including all field and prime requirements. Thus \(A\ge e^q\) and \(A\ge\exp(2(c+C)+\log2)\). Set \(X=\exp((\log A)/4)\). The construction takes
\[
 x=\max(X,k+\omega),\qquad B=x^4=\max(A,(k+\omega)^4),\qquad \tau=x^{-2}.
\]
The old choice was \(B=(k+A)^4\). The new choice is pointwise least among positive \(B,\tau\) with \(B\ge A,\ B^{-1}=\tau^2,\ \tau\le(k+\omega)^{-2}\). The equality is a constraint from the present seed implementation. Relaxing that equality changes the optimization problem.

[OrbPulseCap](OrbPulseCap.lean) proves this minimum using Mathlib and the two arithmetic helpers. [PulseSeeds](PulseSeeds.lean) supplies the new witnesses for the actual construction and retains both lower bounds on \(A\). It uses \(x-k\) as the offset for this digit in the existing precision routine. Since \(1\le x-k\le X\), the sufficient high-digit test \(\log(s.m)\ge X\) works uniformly. Other scale requirements still apply.

## Why the copies fit

For \(P(u)=q(4\log u)^4\) and the same good cutoff \(R\) as before, let \(t=\max(X,R)\), \(D=\min(2\log R,\max(0,2\log(4/c)-2))\). The two width slacks are
\[
 S_{\rm wide}=C+\log2+c(A+R),\qquad
 S_{\rm small}=C+\log2+P(t)+D .
\]
When \(R\le X\), the leading term is \(q(\log A)^4\) instead of \(256q(\log A)^4\). This factor of 256 concerns that one term. The full packing result holds for every good \(R\).

The choice of \(A\) gives \(C+\log2+D\le P(t)\). By the cutoff property \(2P(t)\le ct\). Since \(t\le X+R\) and \(j\le A-X\),
\[
 jc+C+\log2\ \le\ S_{\rm wide}-S_{\rm small}.
\]
Adding the identical carry overhead to both sides of the width comparison gives the desired room for boxes with log widths \(h,H\).

Inside the integers of \(K\), label the members of the small box \(D_h\) by \(z\). For \(r\in\mathbb Z/q^j\mathbb Z\) put
\[
 f(r,z)=Q.\mathrm{rep}(j,r)+Q.\beta(j)z .
\]
The width estimate puts \(f(r,z)\) in \(D_H\). Reducing modulo the \(j\)th ideal power gives \(r\). Cancellation of the nonzero generator then gives \(z\). For differences, place the representative on the first endpoint and multiply the other endpoint by the generator alone. The resulting difference is the same formula applied to the old difference. [OrbPacking](OrbPacking.lean) checks both injections.

## What the endpoint says

For the three fixed slot counts Lean produces one output exponent and one strictly positive test floor. At every sufficiently large admissible scale **all three tests** hold. Their samples can differ. The shortest one suffices in the argument against the actual excess upper estimate. For Galois fields, [ByPulse.no_excess](PulseReceiver.lean) applies that comparison on the same scale to every group element. Control and recovery to the project's ERH statement retain the upstream results.

| Checked step | Lean output |
|---|---|
| Minimum, width, and room | [OrbPulseCap.log](OrbPulseCap.log) |
| Ordinary and difference box cardinalities | [OrbPacking.log](OrbPacking.log) |
| Witnesses on the original channel | [PulseSeeds.log](PulseSeeds.log) |
| Repricing with actual fees | [PulsePayment.log](PulsePayment.log) |
| Common positive margin, no excess and the field conclusion | [PulseReceiver.log](PulseReceiver.log) |

The resulting absolute sufficient threshold may still be enormous. The proof establishes neither a lower bound for arbitrary receivers nor a wall-clock speedup.

## Regular scales and the same physical sample

For every permitted \(J\), take the scale parameter \(1/(J\log(q^2))\), distinct from the digit constant \(\log q/d\). Assuming Galois digit data and \(q\ge10^6\), [realized](PulseScales.lean) proves that every sufficiently large natural \(n\) has a scale
\(b=(q^2)^n,\ m=(q^2)^{nJ}\)
supporting all three tests and the resulting no-excess conclusion for every group element. [The log](PulseScales.log) records the axioms. The supply of scales itself comes from the earlier [Envelope.auxiliary](../orb-arithmetic27/EnvelopeScale.lean).

[SameSample](PulseSample.lean) fixes the price pair, sample, observations, output and gain before quantifying over **every** larger real width allowance. Its [equivalence to the shortest test](PulseSample.log) also covers zero or negative allowances and weakens the required gain when appropriate. Thus the small receiver meets all three ceilings with the very same witnesses. The larger label spaces in the three separate constructions may still use different encodings. Widening a bound alone does not make a map onto a larger alphabet.

## The reverse count

Fix a common digit system with digit step \(c=Q.c\) and representative allowance \(C=Q.C\). For \(h\le H\) let \(Y_u\) denote the allowed box of height \(u\), or the actual set of its pairwise differences. For \(h\ge 2C+2\log 2\) and nonnegative integers \(i,j\) satisfying
\[
 ic+C+\log 2\le H-h,\qquad H-h+C+\log 2\le jc,
\]
we now have both bounds
\[
 q^i\,|Y_h|\ \le\ |Y_H|\ \le\ q^j\,|Y_h|.
\]
The left bound is [OrbPacking](OrbPacking.lean). The [reverse injection](OrbCover.lean) stores the residue \(r\) of \(z\) and the quotient of \(z-\mathrm{rep}(r)\) by the digit generator. For a difference \(z=x-y\) use the subtracted representatives \(a=\mathrm{rep}(\mathrm{red}(x))\) and \(a-\mathrm{rep}(r)\) at the two endpoints. The difference of the two small quotients is determined by \(z\) alone. This proves the bound on the set of distinct differences without replacing it by a larger ball. For ordinary boxes the upper bound needs just \(h\ge2C+\log 2\). See the [compiler log](OrbCover.log).
