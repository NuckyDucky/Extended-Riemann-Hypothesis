# The prime excess pays for the Prime Orb

Nick, the arithmetic can pay for the individual contributions **before either cylinder sums them**. In the project's tensor-price model, one installation serves every deterministic question about the admissible lane tuple at the final site. For any prescribed positive allowance, the extra price per lane eventually fits inside it.

See the [receiver construction](OrbDirect.lean), [actual 277/139 readout](OrbCylinders.lean), [price theorem](OrbAccess.lean) and [applications](OrbApplication.lean). These results use the historical tensor, price, transfer, low-digit and resonance arguments. An independent elementary estimate for the primes would be a separate result.

## 1. What we start with and what we pay

Fix a finite Galois extension \(K/\mathbb Q\) of degree \(d\), a digit prime \(Q\) with \(q=Q.q\ge10^6\), and regular scale parameters. Write \(m=b^J=q^v\), \(X=m^2b^{100}\), \(L^\circ=s.\mathrm{core}\), \(H=s.H\). For \(g\) in the Galois group put

\[
 w_g(p)=\left(\sum_{v\mid p,\ \mathrm{Frob}_v=g}\mathop{\mathrm{weight}}\nolimits(v)\right)
              \frac{(p-1)\log p}{p^2},\qquad
 W_g(x)=\sum_{p:\,xp\in L^\circ} w_g(p).
\]

The place condition means the project's predicate `IsFrob`. The original hypothesis `s.Excess g` is

\[
 \forall u\in H,\qquad W_{g^{-1}}(u/X)\ge\frac{\log q}{d}+\frac b m .
\]

The inverse matters. A sensor installed for \(g\cdot y\) uses the tag at Frobenius \(g^{-1}\). Later stages also use the identity Frobenius. The band \(H\) has at least \(c\log m\) components, each of logarithmic length at least \(c>0\). The band \(L\) is fundamental under multiplication by \(q\), and \(L^\circ\) has a buffer inside it and logarithmic length at least \(\log q-m^{-3}\). See the precise [scale](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean) and [admissibility](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Gain.lean) definitions.

Let \(n>0\) be the lane count, \(V\) the original view, \(a\) the family of low readings, and \(y_j(e)\) the admissible algebraic integer in lane \(j\) at state \(e\). Let \(G\) be the characteristic-zero price restricted to \(K\) and \(J_q\) a compatible reduction price. The normalized price of an answer \(f(e)\) is

\[
 \mathcal G(f)=\frac{J_q.\mathrm{center}\big(V.\mathrm{withLows}(a)
            \vee\mathrm{copy}_{\rm final}(f)\big)
         -G.\mathrm{center}(V)-\mathrm{charge}(a)}{n}.
\]

We keep the low readings in the final view and subtract their allowance exactly once. A price bound places no bound on running time, memory, polynomial degree or the number of symbols in a transcript.

**Quantifier order.** For each fixed admissibility constant \(C\), \(\eta>0\) and \(\varepsilon>0\), the sufficiently late scale threshold precedes the direction, the compatible prices, the finite nonempty state set, lane count and data. Under the excess one may install sensors before selecting the output. Every \(f\) that agrees on equal tuples \((y_1,\ldots,y_n)\) satisfies \(\mathcal G(f)\le\varepsilon\). This includes an adaptive transcript determined by the tuple and charged at the same final site. It gives no access to hidden variables outside the tuple.

The smaller surplus \((C+\eta)\sqrt{\log m}/m\) already suffices throughout \(H\). The \(C\) is the same one appearing in the output width bound \(h=m\log(q)/d+C\sqrt{\log m}\). [Margin estimate](OrbMargin.lean) · [Direct construction](OrbDirect.lean) · [Receiver record](OrbReceiver.lean)

## 2. How we pay for the full interpolation interval

Liu uses interpolation in characteristic zero to recover integral labels. [Lemma 10.5, PDF p. 75](https://hexagonmath.org/pdf/2612.01899v3#page=75). Liu's longer reconstruction distinguishes the growing auxiliary prime from the fixed digit prime and explains when reduction loses distinctions. [PDF p. 23](https://hexagonmath.org/pdf/2612.04369v1#page=23). Scott describes how the original comparison reads a vector at a split auxiliary prime. [Section 7.5.2, PDF p. 39](https://hexagonmath.org/pdf/2612.02047v1#page=39).

For a finite set \(S\) of exact values at a tap, write \(M=|S|\) and let \(L_x\) be the Lagrange basis polynomial of the node \(x\). Number the desired answers by \(j\). The polynomial used here at order \(k\) is
\[
 P_{j,k}(U)=\sum_{x\in S:\,f(x)=j}(x-U)^k L_x(U)^{k+1}.
\]
For \(z\in S\) and \(0\le r\le k\),
\[
 [Y^r]P_{j,k}(z-Y)=\mathbf1_{\{r=k,\ f(z)=j\}},\qquad
 \deg P_{j,k}\le M(k+1).
\]

At \(x=z\), the first factor supplies \(Y^k\) and the basis polynomial's constant term is one. Every other node contributes a multiple of \(Y^{k+1}\). Taking the graded face of weight \(r-k=0\) removes higher powers. The matching coefficient restores the independent variable and records the answer. [Polynomial proof](OrbJet.lean) · [Graded proof](OrbFace.lean) · [Pressure inequality](OrbWire.lean)

The coefficient identity leaves a cost to pay. Install a sensor with profile
\[
 W(x)=\min\{x/100-\alpha,\ \beta-x/100\},\qquad
 \alpha=\beta e^{-t}/N,\qquad N=\#\mathrm{WidthBox}(K,h).
\]
Here \(t\ge1\), \(1\le N\), and \(M\le N\). The two sites have distance \(1/50\). Interpolation changes the intercept from \(\alpha\) to \(M\alpha\), which is still at most \(e^{-t}\beta\). At pressure parameter \(T\), the residual term is at most \(M\alpha/T\). First fix the entire finite input, then send \(T\) to infinity. The remaining price gap is at most \(e^{-t}/50\) per lane. [Ratio estimate](OrbRatio.lean) · [One read](OrbRead.lean) · [Residue and answer accounting](OrbAnswer.lean)

The sensor needs support at **all** positions in \([\alpha,200\beta]\). Its required reserve is \(h+2(\log N+2t)\). After fixing the earlier sensors and their finite charge \(U\), choose \(\beta>0\) small enough for the split-prime lower estimate to hold on the entire interval and for \(\beta U\le ne^{-t}\). Installation costs at most \(5ne^{-t}\). The original excess only has to start this construction. [Choice of width](OrbPrice.lean) · [Terminal installation](OrbTerminal.lean)

This is how we avoid a separate growing split prime in the final readout. We retain split-prime density and the fixed digit prime for low residues.

## 3. How the first windows finance the interval

Call a log center \(z\) high if \(x\le b/X\) and the indicated surplus holds for every \(x>0\) with \(|\log x-z|\le R\), where \(R=\min(1/4,c/4)\). Write \(\rho=R/1000\). We require pairwise distances at least \(2\rho\) between centers. The outer windows can overlap.

Let \(E\) bound the actual extra width above \(m\log(q)/d\), in addition to the usual admissibility assumption, and let \(\tau\ge0\). Put
\[
 D=\frac{d(E+8d+22+2\tau)}{\rho},\qquad
 r=1+\tau+\log(8(D+1)).
\]
It suffices to have at least \(\lceil D\rceil\) high centers at surplus \((E+r)/m\), however far apart. At one such center the low tag multiplies the core weight by \(m\), giving at least the width plus \(r\).

**Why separation costs no extra factor for distance.** The proof lowers all active tents together. As each peak is exhausted it stops contributing. Summing the inequalities between consecutive peak levels bounds the total price increment by
\[
 U\max_i p_i + 4e^{1-r}\sum_i\frac{p_i}{a_i}.
\]
Here \(p_i\) bounds the peak of the individual tent, \(a_i\) is its left endpoint and \(U\) is the old charge. For a tent centered at \(z_i\) take \(p_i=e^{z_i}\), \(a_i\ge p_i/2\). Thus each ratio costs at most two. The first term is at most \(n/b^{39}\). The second is at most \(8n\lceil D\rceil e^{1-r}\le n e^{-\tau}\). Using the largest peak in every summand would introduce the ratio of the largest to smallest center scales. [Lowering](OrbLowerPrice.lean) · [Active tents](OrbActive.lean) · [Telescoping proof](OrbVariablePeak.lean) · [First block](OrbScattered.lean)

**How to build sufficient length.** The inner parts of the selected windows give a backing band of logarithmic length \(\rho\lceil D\rceil\). We then append lower strips of logarithmic length \(4d\) each. At step \(j\), the budget asks for \(8d+20+4j+2\tau\). The available length divided by \(d\) and the cost requirement both increase by four. The slopes \(1/8+e^{-j}/8\) decrease with a positive floor. Each new strip can be placed after the earlier charges are known, and their total price is at most \(ne^{-\tau}/2\). Any prescribed finite length is reached in finitely many steps. In particular we can pay for the **entire** box in section 2. [Strip geometry](OrbStrip.lean) · [Persistent coverage](OrbBack.lean) · [Cost](OrbStripCost.lean) · [Iteration](OrbExtend.lean)

Adding the low installation, first windows, subsequent strips, terminal installation and final answer gives
\[
 \boxed{\mathcal G(f)\le
 m^{-j}+b^{-39}+\tfrac32e^{-\tau}+(5+\tfrac1{50})e^{-t}} .
\]
The integer \(j\) here controls low installation precision. The [installation lemma](OrbAnySpan.lean) takes a lower bound on the fixed core. Section 4 explains how this is discharged. On the original band choose \(E=C\sqrt{\log m}\), \(\tau=\eta\sqrt{\log m}/2\), \(t=m\), \(j=1\). Then \(D=O(\sqrt{\log m})\) and the available \(c\log m\) midpoints suffice. Eventually \(E+r\le(C+\eta)\sqrt{\log m}\le b\). All four terms in the box tend to zero.

## 4. Why the proof can start

The reserve uses two lower estimates. For the identity direction we use the historical analytic input and its band-density theorem. For a fixed regular core the other input is
\[
 \forall g,\quad W_g(x)\ge\log(q)/d-1/m\quad\text{for all sufficiently small }x>0.
\]
The cutoff here can depend on this entire scale. We recover this bound separately.

1. Fix a target lower price of 10. In the high digits let \(k\) denote remaining depth. The test precision is \((k+A)^{-2}\), the pulse box is \((k+A)^4\), and the price loss is bounded by a constant times \((k+A)^{-4}\). A fixed overhead absorbs the logarithmic terms after subtracting the available linear width in \(k\). This gives a **fixed** positive number of complete 81-bit blocks whose one-display gain is at least 10 at every sufficiently late scale. The number can be large. No assertion that a single 81-bit block suffices is needed. [Precision](OrbPrecision.lean) · [Pulse](OrbPulse.lean) · [Width](OrbFixedWidth.lean) · [Uniform word](OrbUniformWord.lean) · [Lower theorem](OrbFixedSource.lean)
2. If a direction repeatedly exceeds its baseline by a fixed positive amount at arbitrarily small arguments, thicken that fixed core on a later regular scale. Each occurrence yields a whole usable window. Collect many such first windows directly. This provides enough total length for the terminal sensor, with no individual core lower bound in that step. Applying it to the same expensive signed word contradicts 10. [Recurrence argument](OrbCore.lean) · [Signed application](OrbSignedCore.lean)
3. Consequently every direction has eventual upper bound \(\log(q)/d+\xi\) on the fixed core for every \(\xi>0\). The total across directions has lower bound \(\log q-m^{-3}-\xi\) from the rational contribution. Subtract the other \(d-1\) directions and take \(\xi=(m^{-1}-m^{-3})/d\). This gives the required lower bound. [Recovery](OrbRecovery.lean)

The order of proof is important. The earlier comparison's final no-excess theorem is absent from these steps. The expensive-word mechanism and split-prime input are present. The typed existence of a receiver comes from explicit sensor and price inequalities.

## 5. The two actual cylinders

For a complete block of \(3^{d'+1}\) bits, the 277 side uses delayed fixed-point counts at layer \(d'+1\), divided by \(3^{d'+2}\). The 139 side uses layer \(d'+2\) and divides by \(3^{d'+3}\). Divide before reducing modulo three. Each contribution carries its own mask. The second cylinder reverses its sign exactly when the final mask is zero. The addresses stay in place. Both sets of terminal choices may depend on the full word, lane and block, subject to the original congruence \(1\bmod 3\).

The receiver can report every transformed summand. Summing them gives the original first display and its companion with the first member of each triple negated. The pair recovers the input despite different admissible terminal choices. We copy a short final block literally. Thus the pre-sum array and paired totals both have exactly the full word's gain. [Delayed counts](OrbReturns.lean) · [Last mask](OrbLastMask.lean) · [Actual contributions](OrbCylinders.lean) · [Price equality](OrbAccess.lean)

| Reading | Worst-case ambiguity for \(n\) lanes of \(r\) bits | Certified coefficient in the leading price term |
|---|---:|---:|
| 277 on complete blocks of 81, drop the tail | \(2^{n(27\lfloor r/81\rfloor+r\bmod81)}\) | \(54\lfloor r/81\rfloor\) |
| 277 on complete blocks of 81, copy the tail | \(2^{27n\lfloor r/81\rfloor}\) | \(r-27\lfloor r/81\rfloor\ge 2r/3\) |
| Both, or all terms before summation, copy the tail | \(1\) | \(r\) |

These are upper bounds on maximum fiber size. Multiply the last column by the frame rate and \(\log 2\), then subtract the same historical error. For one complete block this gives \(54\lambda\log 2-\mathrm{error}\) or \(81\lambda\log 2-\mathrm{error}\). The single-cylinder bound is a worst-case ambiguity guarantee. It does not identify 54 particular bits. The [old tail convention](Orb81.lean) and [retained-tail theorem](OrbThird.lean) are both checked.

## 6. What follows

The exact original criterion is met with \(B=1\), \(\delta=2/3\) for the first reading with its literal tail and \(\delta=1\) for the two readings. In each case the upper and lower prices refer to the same admissible states, scale, view, lows and digit prime. [Applications](OrbApplication.lean)

There is a stronger result about persistence. For fixed field, digit prime and scale parameters there exist \(F>0\) and a finite bound independent of \(m\). At sufficiently late scales only that many separated windows can sustain surplus \(F/m\). Taking the union over the finite group yields one bounded exceptional set of component midpoints. At each other midpoint **every direction** dips below its threshold somewhere in the window. The dip locations may differ by direction. [Window bound](OrbRare.lean) · [All directions](OrbExceptions.lean)

The project already contains an analytic deduction from the resulting arithmetic control predicate. I checked the application separately through both the exact cylinder criterion and the bounded-window argument. The downstream statement concerns an entire extension of \((s-1)\zeta_F(s)\) for every number field, with its zeros in \(\Re s>0\) on \(\Re s=1/2\). [Printed types](OrbDownstream.log) · [Proof with the two actual cylinders](OrbApplication.lean). The result relies on the pinned historical development. This work makes no priority claim and supplies no independent tensor-free square-root bound.

The [extension to individual high points](Points.md) gives a uniform estimate for ordinary prime sums outside a set of bounded logarithmic length. The [sharp interval argument](Sharp.md) studies how to remove those exceptions.

[Sources](Sources.md) · [Verification and replay](README.md)
