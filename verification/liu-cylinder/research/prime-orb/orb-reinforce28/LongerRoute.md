# What survives the shorter digit proof

28 December 2026. This is a written comparison. The existing Lean receipts below concern the cited declarations. The new slot bound, quotient reformulation and partial-coordinate counts have no new Lean replay here. I checked the finite counts with two in-memory calculations. All arithmetic price arguments here retain the supported OpenAI price and pulse inputs.

## Existing evidence

The [live437 comparison](engine/compare.json) gives the same normalized conclusion, no extra premises on either side and the three standard axioms for ByDigits and ByOrbit. The complete project graphs record [39,778 declarations for ByDigits](engine/ByDigits.statement.project.json), [40,298 for ByFirst](engine/ByFirst.statement.project.json) and [40,282 for ByOrbit](engine/ByOrbit.statement.project.json). I matched the bridge sources and logs to their local object receipts. This is structural and receipt evidence. The three suppliers have different intermediate content.

* [ByDigits](../orb-arithmetic27/BridgeDigits.lean#L32) gives a strictly positive lower certificate exactly when \(k\log q>100L\). The [ceiling](../orb-arithmetic27/ChannelCeiling.lean#L50) with reduction and LowOK bounds every report of the same \(n>0\) lanes of \(k\) digits by \(\log|\mathrm{im}\,f|/(100n)\le k\log q/100\). Equality in the cardinality comparison means injectivity. A shorter certificate needs a better loss or a different observation model.
* [ByFirst](../orb-arithmetic27/BridgeFirst.lean#L65) works through [Horizon.choose](../orb-arithmetic27/HorizonChosen.lean#L39) with a genuine 277 reading and varying scale parameters. [ByOrbit](../orb-arithmetic27/BridgeOrbit.lean#L25) preserves every input and tail under arbitrary legal terminal choices. [Directions.conjugacy](../orb-arithmetic27/ConjPower.lean#L66) already applies to every report determined by the algebraic tuple. Thus the larger exponent transfers to digits. For a fixed Galois field and fixed \(0<\alpha<|\mathrm{orbit}(g)|c^2/[K:\mathbb Q]\), hypothetical excess on a sufficiently late scale forces **all** reports on the same [Universal](../orb-arithmetic27/ChannelRange.lean#L63) witness to satisfy \(|\mathrm{im}\,f|\le\exp(100n(L+m^{-\alpha}))\), assuming the compatible product formula and reduction. This follows immediately by comparing the two inequalities. [PriceBridge.clash](../orb-arithmetic27/BridgeFirst.lean#L30) uses only admissibility and a positive test floor.

## A sharper price from the predecessor API

The arguments use [Price/View/API](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/API.lean#L109) lines 80, 109, 180, 185, 203 and 237, [Price/View/Sum](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Sum.lean#L37) line 37 and [the view definitions](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Defs.lean#L12). They do not require the historical centered-price module as a premise.

For finite labels define \(e\sim_V e'\) by agreement at every nonzero site, and let \(\pi_V\) be the quotient. Choose a section \(r\) and put \(\bar V=V.\mathrm{comap}(r)\). Then \(V\) and \(\bar V.\mathrm{comap}(\pi_V)\) agree after centering, since the zero site becomes equality. API's centered comap inequality in both directions along a map and a section gives exact price invariance. In particular a restriction hitting every nonzero-site signature preserves price even if it misses some original labels. For a join the exact price is the price of \(\bar V\times\bar W\) restricted to the realized pairs \((\pi_V,\pi_W)\). This proves subadditivity and gives equality if all pairs occur. Split off the empty domain first, since its default real price is zero and product additivity needs nonempty factors.

For copies of \(f\) on \(S\), the section on the actual range reduces the calculation to identity copies on \(S\cup\{0\}\). Hence the exact price is \(w(S\cup\{0\})\log|\mathrm{im}\,f|\). For the ambient bound one can apply centered comap directly to identity copies of the ambient alphabet. For a **conditional** packet at site \(s\), let \(r_b\) count its distinct values in each class of \(V.\mathrm{rel}\ s\). Number the values locally using \(\max_b r_b\) indices. Joining this index to \(V\) gives the identical relation as joining the packet, so the increment is at most \(w(\{0,s\})\log\max_b r_b\). This uses the finite encoding argument of [ResidualKey](../orb-arithmetic27/ResidualKey.lean#L54) with plain site agreement. If the old view consists solely of a key copied at the same site, the increment equals \(w(\{0,s\})\log(\sum_b r_b/\#\{b\})\) by the exact range formula. A general surrounding view requires separate justification to use that average.

## Written improvement to the actual slot budget

Keep the same two concrete [Half.supply](../orb-arithmetic27/ChannelSupply.lean#L91) constructions, fixed \(q\ge10^6\), fixed scale parameters and the same sufficiently large low exponent. Write \(D_i,M_i,A_i\) for each side's precision exponent, width slack and high offset, \(P_i=2D_i+\log q\), \(F_i=\log|\mathrm{Thin.Box}_i|\) as in [the carry ledger](../orb-arithmetic27/OrbThinCarry.lean#L69), \(U_i=[K:\mathbb Q](M_i+\mathrm{carryOverhead}+\log3)\), and \(B_j=|\mathrm{WidthBox}(K,2Q.C+\log j)|\). The [existing witness](../orb-arithmetic27/ChannelLabel.lean#L66) has loss
\[
 L_{\rm old}=\sum_i (2P_i+\log q+U_i)+\log(2B_4)+\log q.
\]
For \(t=4/5\) the following replacement preserves the original normalized width and the prescribed high labels, including simultaneous reports.
\[
 L_*=\sum_i(P_i/A_i+t F_i)+t\log(B_3+B_4),\qquad
 L(s,k)=L_*+\frac{(2m+k)\log q+4\sum_iP_i}{N},\quad N=mb^2.
\]

1. Keep the [start](../orb-arithmetic27/ChannelWord.lean#L103) loss at \(m\log q/N\) per side. In the monetary invariant after \(j-m\) steps subtract this and \(P_i\sum_{h=m}^{j-1}\tau_h\) from \(j\log q/2\). [WingFlex](../orb-arithmetic27/WingFlex.lean#L26) spends \((D_i+\log q)\tau_h+D_i\tau_h^2\le P_i\tau_h\). The [step](../orb-arithmetic27/ChannelStep.lean#L78) telescopes with this invariant. Keep the old width schedule. For [low steps](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/DigitIndex.lean#L43) \(2h<N\), Prec.credit_le telescopes to at most \(4/N\) since [credit](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Estimates.lean#L43) is \(2/(N-h+1)\). For high steps [raw](../orb-arithmetic27/WingHigh.lean#L70) chooses [focused](../orb-arithmetic27/OrbPrecision.lean#L50) with \(\tau_h=(N-h+A_i)^{-2}\), \(A_i\ge1000q^2\). Their sum is at most \(1/A_i\) by successive differences of \(1/(N-h+A_i)\) and \(1/(N-h+A_i-1)\). Retain the explicit choice through localize and inputs. The existential HighSeeds interface alone hides it.
2. At the [payout](../orb-arithmetic27/WingSide.lean#L71) the frame mass is at most \(1/2\). Charge each actual carry alphabet \(F_i\le U_i\). In [ChannelEnd](../orb-arithmetic27/ChannelEnd.lean#L88) and [ChannelFinish](../orb-arithmetic27/ChannelFinish.lean#L53), copy the correction at \(t\cdot\mathrm{axis}\). The tag uses only \(P.s=1\), hence its coordinate there is \(t>3/4\) by [Momentum homogeneity](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Momentum.lean#L76). The copy price is multiplied by \(t\). The actual conditional packet log size above, divided by \(n\), can improve each bound further.
3. In [normalize](../orb-arithmetic27/ChannelNormal.lean#L55) take the no-carry shift literally zero, since a chosen representative of zero need not vanish. Then the dividend is \(x+z-\mathrm{out}\), three equal-width terms. WidthLE.sum and width_div put its quotient in the \(B_3\) box. The carry branch retains \(B_4\). The disjoint union is strictly smaller than the old alphabet since \((3e^{2Q.C},4e^{2Q.C}]\) contains an embedded positive integer. Finally [initial](../orb-arithmetic27/ChannelSum.lean#L106) and [narrow_frame](../orb-arithmetic27/ChannelFrame.lean#L255) spend at most \(k\log q/N\) per lane.
4. For fixed \(k\) the remaining error tends to zero. We have \(L_{\rm old}-L_*\ge(7-2/(1000q^2))\log q+(\log 2)/5>7\log q\). Thus the strict floor rule at \(L_*\) saves **at least 700 integer slots** against these same constructed witnesses. Use a fixed positive fraction of the residual strict margin as the test floor. This compares sufficient certificates, with no assertion that either original existential constant was optimal.

For unrestricted tests one can also skip normalization entirely. Use the sum \(y+z\) of [Pair](../orb-arithmetic27/ChannelStack.lean#L53) at width increased by \(\log2\), with its existing low and tag proofs. Keep [Progress.has](../orb-arithmetic27/ChannelWord.lean#L37) through realize and stack. Report the full reduction of the sum modulo \(q^{m+k}\). The two reductions are held on opposite anchors covering depth by [Frame.bottom](../orb-arithmetic27/WingFrame.lean#L25) and reflection. [recover](../orb-arithmetic27/SectorCover.lean#L60) and [free_both](../orb-arithmetic27/SectorFree.lean#L36) permit both copies at no further price. Those copies determine the sum of high parts. This eliminates the last correction packet for this larger observation. For a report restricted to the actual \(k\) upper digits of the unnormalized sum, [high_add](../orb-arithmetic27/SectorCarry.lean#L42) and copy_bits instead lose at most \(\log2/100\) per lane for the identity test.

## Physical readings and exact partial dictionaries

[OrbCylinders.formula](../orb-arithmetic27/OrbCylinders.lean#L62), [OrbSigns](../orb-arithmetic27/OrbSigns.lean#L113) and [ChannelReports](../orb-arithmetic27/ChannelReports.lean#L54) give \(6\cdot7^{3^d-1}\) ordinary reports per complete block and all \(2^{3^{d+1}}\) with the paired totals. In particular depth zero gives six. For unrestricted codebooks the 277 reading alone matches the raw price by injecting the \(q^k\) labels into a transversal of \(\lceil k\log q/\log 6\rceil\) depth-zero blocks per lane. Apply Universal.all to that composition. This uses selected words, so it does not imply a full binary read of the same length. The latter needs [the binary capacity hypothesis](../orb-arithmetic27/ChannelBinary.lean#L58). Before addition, the [277 subtotal](../orb-arithmetic27/SingleSharp.lean#L44) already achieves the minimum supplementary alphabet \(2^{3^d}\) for complete recovery.

**New finite result.** For a single complete 81-sign block with the full ordinary answer, append prefixes of the fixed, zero-based signed 139 row order **50, 11, 9, 21**. The following integers measure the number of distinct reports. The last column is the optimal number of arbitrary binary bits encodable by a selected dictionary, even allowing adaptive choices of the same number of single trits.

| Extra rows | Fixed prefix | Upper bound allowing arbitrary ternary tests | Bits |
|---:|---:|---:|---:|
| 0 | 56324882025886525833894 | 56324882025886525833894 | 75 |
| 1 | 163667658978739366578162 | 164312078840751106476018 | 77 |
| 2 | 381831797917769415677910 | 428895433274390559872982 | 78 |
| 3 | 735814872194993430423426 | 898580226032078373586818 | 79 |
| 4 | 1233802654272095708067462 | 1474134168624143472727686 | 80 |

By [the local classes](../orb-arithmetic27/OrbSigns.lean#L15), the number of ordinary outputs with \(2^j\) completions is \(a_j=[z^j](4+2z)(6+z)^{26}\). The upper column is \(\sum_j a_j\min(2^j,3^t)\) at depth \(t\). Replacing \(3^t\) by any integer \(M\) gives the exact maximum for arbitrary supplementary labels by numbering each fibre locally. The minimum such \(M\) for 75 through 81 bits, respectively, is \(1,2,3,6,15,50,134217728\).

For the fixed prefix use columns \(v_j\) of signed minus ordinary on first signs, the first 27 columns of the ordinary matrix over \(\mathbb F_3\). Start with one copy of the set \(\{0\}\). At column \(j\), each set \(S\) of multiplicity \(c\) contributes \(ac\) copies of \(S\) and \(bc\) of \((S+v_j)\cup(S-v_j)\), with \((a,b)=(4,2)\) for \(j=0\) and \((6,1)\) elsewhere. Known signs translate each answer set without changing its size. Sum multiplicity times cardinality at the end. I evaluated this using bitsets and independently with finite sets from [WidthSplice.impulse](../orb-arithmetic27/WidthSplice.py#L26). The numbers of distinct sets were 1, 3, 23, 483 and 49,311. The same columns agree with [the recursive display](../orb-arithmetic27/WidthSplice.py#L43). The 80-bit optimum persists through 17 adaptive trits by the \(2^{27}\) worst fibre, and through 26 fixed trits because every nonzero kernel vector is a difference of sign vectors.

**Two exact conditional refinements.** For one trit choose among rows 9, 11 and 50 after seeing the ordinary answer. Their zero sets are respectively \(\{4,13,15,18,22,24\},\{5,10,14,23\},\{12\}\). Some row sees any chosen pair of ambiguous signs, giving all three trits and attaining the upper count.

For two trits the exact maximum with full adaptivity is **428276284779516535265238**. When both rows may depend on the ordinary answer but the second may not depend on the first trit it is **417292716837287027300310**. Here is the finite check.

* Up to two unknown signs, rank 27 suffices. For three, the [triple criterion](../orb-arithmetic27/WidthStop.py#L23) gives eight adaptive outputs and seven fixed outputs if some first row sees all and a second has three distinct coefficient ratios. The latter projects the sign cube onto seven values since its kernel has full support in three positions. A third row distinguishes the all-equal branch by rank. Only triples entirely in \(\{0,1,3,7,9,19,21,25\}\) fail. On these dense triples each nonzero branch has at most two second answers since ratios are signs. A nonconstant ratio row gives two on each branch including zero, yielding six. There are \(D=4\binom73 6^{23}+2\binom72 6^{24}\) such ordinary outputs.
* For every four columns, there is a pair of rows with four nonzero projected columns and a projective line occurring exactly twice. Check the pairs \((11,9),(13,9),(14,5),(14,6),(15,5),(18,11),(20,14),(20,18),(22,9),(23,2),(23,4),(23,5),(23,6),(23,11),(29,23),(31,23),(32,14)\). The repeated pair spans its line by sign sums and the other two cover its quotient. Thus all nine values occur, also with additional unknowns. I checked all 2,925 triples and 17,550 quadruples using [WidthSplice.matrices](../orb-arithmetic27/WidthSplice.py#L43) and enumerated the sixteen inputs of each qualifying quadruple. Subtract \(2D\) or \(a_3+D\) from the two-trit upper column for the stated maxima.

For \(b\) repeated complete blocks per lane, any achieved report count \(R\) gives price \(b\log R/100\) for the product report, with the same simultaneous loss by Universal.read when \(2^{81b}\le q^k\). The result concerns image size and conditional access, without any assumption about prime frequencies.

## What the shared-label law actually needs

This section is a written derivation. I inspected the pinned sources without building. A scan of their OAI imports reached 21 modules for Price.View.API, nine for Price.Soft and 28 for Price.Direct including each root. None reached Price.Sum or Price.View.Sum. The historical [view sum file](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Sum.lean#L3) publicly imports Price.Sum, so a replacement retaining that interface still needs a declaration-level dependency audit.

**The six view laws.** For nonempty sites \(s\) containing the support of \(V\), suppose at each site in \(s\) different summands have disjoint local labels wherever their coefficients are nonzero. Then their sum costs exactly the soft sum at width \(W(s)\). Apply [Price.direct](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean#L58) after expansion. A nonzero expanded entry has an [original contributor](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Push.lean#L217), and rel_layout_encode transfers local agreement. Conversely, specializing this law to a layout's view recovers direct by [cost_view](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/API.lean#L120).

For arbitrary \(T_i\), take \(U=(\mathrm{copies}\ s\ \mathrm{id}_I).\mathrm{prod}\ V\) on \(I\times X\), \(f_i(x)=(i,x)\). The pushed terms have the same respective prices by [cost_comap](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/API.lean#L88) and satisfy disjointness. Forget the index using cost_push along the second projection and [push_sum, push_push, push_id](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Push.lean#L44). This gives soft folding. The [uniform bound](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Soft.lean#L223) and a maximizing summand give the next two laws. The maximum needs a nonempty index.

A point mass expands to a point mass, priced at zero by [val_delta](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Basic.lean#L189). Apply the disjoint law to weighted point masses on identity copies. Then cost_comap gives the following stronger formula for any signal.
\[
 \mathrm{cost}(\mathrm{copies}\ s\ f,T)
 =\mathrm{soft}_{W(s)}\left(\left[\log_{\bot}v\left(\sum_{x:f(x)=y}T_x\right)\right]_{y\in\mathrm{im}\,f}\right).
\]
Identity and unit coefficients recover cost_copies. Every \(V\) supported in \(s\) is below identity copies there, giving the entry bound directly by cost_mono. At zero width soft is maximum, an empty signal costs \(\bot\), and repeated unit labels may cancel in positive characteristic before centering.

**One level deeper.** For a FlexPrice and a fixed nonempty site set, the full direct law at nonnegative width \(w\) is equivalent to two tests.

1. The shared binary label costs \(w\log 2\).
2. A constant \(C_s\ge0\) bounds the price of a two-term sum by the larger price plus \(C_s\), uniformly over finite layouts supported there.

Necessity follows from the view argument. For sufficiency the shared label price is monotone in alphabet size by [local pullback](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Basic.lean#L82), and powers multiply its log price by tensor multiplicativity and index transposition. Sandwich \(r^n\) between consecutive powers of two and divide by \(n\), giving \(w\log r\) for \(r\ge1\). This adapts [the selector proof](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Flat/Profile.lean#L122) to FlexPrice. Padding a sum of \(r\ge2\) terms to a power of two costs at most \(2C_s\log r/\log2\). Thus the [upper](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Direct.lean#L104) and [lower](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Direct.lean#L139) type arguments apply. Empty and singleton sums require no padding.

To see why calibration alone is weaker, take sites \(0,1,2\) with diameter width and trivial absolute value. Price each nonzero tensor by the sum of log matrix ranks at the cuts separating the two respective endpoints from the other sites. Zero has price \(\bot\). Ranks multiply under products and cannot increase under the [site-local kernels](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L169), which act on the two sides of each flattening by matrices. Every shared label has exactly the specified price since the number of separating cuts is the diameter. Give two blocks disjoint local tags everywhere, one carrying a rank-\(r\) identity between 0 and 1, the other between 1 and 2. Their cut ranks are \((r,1),(1,r)\). The sum costs \(2\log(r+1)\), exceeding \(\log r+2\log2\) for \(r>1\) with unbounded gap. This example concerns the abstract three-site model.

### Removing zero terms and repeated signatures

These are written consequences of the preceding view laws. For a raw signal \(T\), restrict to \(D=\{x:T_x\ne0\}\). Its push along the inclusion restores \(T\) by [push_injective and push_of_notMem](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Push.lean#L57), so cost_comap preserves the price exactly. A stronger restriction first computes \(A_y=(V.\mathrm{expand}\,T)_y\), summing all coefficients with the same full signature. Keep \(D'=\{y:A_y\ne0\}\). Apply cost_view to the layout, then cost_comap to the inclusion of \(D'\). Let \(U\) be the resulting view. For any nonempty \(s'\) containing its support,
\[
 \mathrm{cost}(V,T)\le \mathrm{soft}_{W(s')}\big((\log_\bot v(A_y))_{y\in D'}\big)
 \le b+W(s')\log |D'|
\]
if every original log coefficient is at most \(b\). The first inequality is monotonicity to identity copies, the second uses the ultrametric inequality on each class. The [layout separates signatures](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Expansion.lean#L53), so its restricted support is nonempty if \(|D'|>1\). At one surviving signature the price is exactly its log coefficient. At zero it is \(\bot\), even if the original summands were nonzero. This also disposes of \(b=\bot\).

For a family of signals a summand can be omitted as soon as its expansion is zero, by expand_sum. A single common restricted view on the **union** of the surviving signatures of the summands preserves all component prices and the sum price. Restricting just to the support of the total can discard terms that cancel between summands. When no index survives the total costs \(\bot\), and choosing a witness index still requires the original index type inhabited.

### How narrow sites constrain a near-maximal price

Suppose \(V\) has \(N>0\) unit labels, support in \(s\), and \(h\subseteq s\) is nonempty. Put \(w=W(s)>0\), \(0\le\rho=W(h)/w<1\). Let \(r_b\) be the sizes of the classes of agreement on all of \(s\setminus h\). Restrict each class by cost_comap. Its support is in \(h\), so its price is at most \(W(h)\log r_b\). Fold over the classes to get
\[
 C=\mathrm{cost}(V,1)\le w\log\sum_b r_b^\rho .
\]
This is sharp for every such partition. Copy the full identity across \(h\) and the class index across \(s\setminus h\). The classes now satisfy direct disjointness on \(s\), and every restricted price is exact. No coefficient cancellation occurs in this equality construction.

For finite \(C\), put \(\Delta=w\log N-C\). Concavity gives \(\#\{b\}\ge N\exp(-\Delta/(w-W(h)))\). Also, the fraction of labels in classes of size at least \(d>1\) is at most
\[
 \frac{1-\exp(-\Delta/w)}{1-d^{\rho-1}},
\]
by averaging \(r_b^{\rho-1}\) over labels. At maximum price every individual site whose deletion strictly reduces the width and leaves a nonempty set must distinguish all labels. These estimates allow multiple sites to be tested jointly. For \(h=\varnothing\) use the signature argument above, since the abstract price makes no width promise for the empty set.

## Ordinary and signed reports on the actual board

These are written specializations with finite arithmetic checks. The new bounds have no separate Lean replay. In [Spectrum.spectrum](../orb-arithmetic27/WidthSpectrum.lean#L53) take \(Y=\texttt{Signed.Block 3}\), a finite nonempty type, and map the report onto its own finite range, using [price_respects](../orb-arithmetic27/WidthBoard.lean#L25). For any PlanePrice \(J\) and anchors \(a\), write \(u=\texttt{width}\ a\), \(w=\texttt{wide}\ a>u\), \(\rho=u/w\). If the nonempty report fibres have sizes \(r_i\), put
\[
 S(\rho)=\sum_i r_i^\rho,\qquad
 H_\rho=\frac{\log_2 S(\rho)-81\rho}{1-\rho}.
\]
Then the centered board price is exactly \([81u+(w-u)H_\rho]\log 2\). The [mean price theorem](../orb-arithmetic27/WidthMean.lean#L57) gives \(H_\rho\ge H_1=81-2^{-81}\sum_i r_i\log_2 r_i\), the limit at one. The support count alone determines \(H_0\).

For any [Full witness](../orb-arithmetic27/WidthMarket.lean#L30) with \(n>0\), the same good frame \(r\) works for all choices of report. Take \(a=r.\mathrm{anchors}\), \(e:\texttt{Packing 3 bits}\), arbitrary terminal choices and a report independently applied to each complete block, retaining the short tail. By the product argument in [packed_bound and initial](../orb-arithmetic27/WidthBlock.lean#L70) and substitution in [Full.signed](../orb-arithmetic27/Width74.lean#L35), its seen price is at least
\[
 \mathrm{rate}(r)\log 2\,\big(H_\rho\lfloor\mathrm{bits}/81\rfloor+(\mathrm{bits}\bmod 81)\big)-\mathrm{loss}.
\]
[The cylinder identity](../orb-arithmetic27/OrbCylinders.lean#L62) applies for algebraically closed fields in characteristics 277 and 139 and allows the terminal choices to depend on the entire tuple. For the product calculation, a row chosen after the ordinary display depends only on that block. The board price is exact. The seen price is a lower bound, and the sample existence and slot hypotheses remain those of [Market](../orb-arithmetic27/WidthMarket.lean#L41).

### How much the ordinary board can improve on 74

Write \(P_r(z)=(4+2z)(6+z)^r\). For the ordinary report \(S(t)=P_{26}(2^t)\). Set \(g(t)=\log_2 S(t)\), so \(g(1)=81,\ g'(1)=7\). Then \(g''(t)=(\log 2)\sum p(1-p)\), with one \(p=2^t/(2+2^t)\) and 26 copies of \(p=2^t/(6+2^t)\). This is increasing on \([0,1]\), ending at \((41/8)\log 2\). Since \(H_t=81-\int_0^1 g'(t+(1-t)x)\,dx\) is concave, its chord and tangent give
\[
 74+(1-t)(\log_2(6\cdot7^{26})-74)
 \ \le H_t\le\
 74+(1-t)(41/16)\log 2 .
\]
Thus the exact gain above 74 shrinks as the anchors spread. The [constructed frames](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/FrameExistence.lean#L26) have arbitrarily large \(u\), with \(w-u\le1/100\) by [width_sup_le and width_seg](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Geometry/Width.lean#L63). Their goodness proof is [frame_good](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/FrameExistence.lean#L156). A uniform strict gain above 74 needs more information than goodness.

In fact **every good frame has ordinary \(H_\rho<74.00002\)**. Here is an angular estimate. Let \(A=1.9,\ B=3.1\), \(\sigma(t)=\max(0,\max_{v\in a}(v_0+tv_1))\), \(F(t)=t/(2\sqrt{1+t^2})\). By [placement](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Frame.lean#L55) and [aperturePlus](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Aperture.lean#L24), \(\sigma(t)>3/4\) outside \([A,B]\) and \(\sigma(A),\sigma(B)\ge3/4\). By [width_sup_seg_sub](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Geometry/Width.lean#L95), positive increments occur precisely at slopes with \(\sigma(t)<.01\), an open interval \((a_0,b_0)\) inside \((A,B)\). Only the positive horizontal semicircle contributes. Half arc length times its horizontal coordinate is \(dF(t)\), so
\[
 F(3)-F(2)\le100(w-u)\le F(b_0)-F(a_0)\le F(B)-F(A)<.0334.
\]
The left inequality is Good.width. Write \(x=a_0-A,\ y=B-b_0\). The omitted mass is below .00627, but \(F(2.05)-F(A)>.00627\), so \(a_0<2.05\) and \(.042x+.0144y<.00627\) by lower bounds on \(F'\).

Take maximizing anchors \(v,z\) at \(A,B\). At \(a_0,b_0\) every line is at most .01. Thus \(-v_1\ge .74/x,\ z_1\ge .74/y\), \(v_0\ge .75+.74A/x,\ z_0\le .75-.74B/y\). The anchor width dominates the distance between these points by integrating the maximum of their two linear forms. Project their difference onto \((12,-5)/13\). Cauchy's inequality gives
\[
 u\ge\frac{.74}{13}\left(\frac{12A+5}{x}+\frac{12B+5}{y}\right)
 >\frac{.74(\sqrt{.042(12A+5)}+\sqrt{.0144(12B+5)})^2}{13\cdot .00627}>31.
\]
Consequently \(1-\rho<.000334/31\), giving the asserted upper bound from the tangent. This limits the one-board correction and leaves open improvements by different sampling or observations.

### A single extra signed coordinate

All row and column numbers start at zero in [WidthSplice.matrices](../orb-arithmetic27/WidthSplice.py#L43). Subtracting the known ordinary row from the corresponding signed row leaves a linear form in the 27 first signs. Let \(J\) be the ambiguous triples after the ordinary report. By [canon](../orb-arithmetic27/OrbSigns.lean#L15) they contribute independent choices of their first signs. Put \(j=|J|\). A row nonzero on \(\ell\) of these columns gives three refined counts, up to permutation,
\[
 2^{j-\ell}(x_\ell,y_\ell,y_\ell),\qquad
 x_\ell=\frac{2^\ell+2(-1)^\ell}{3},\quad y_\ell=\frac{2^\ell-(-1)^\ell}{3}.
\]
Indeed known signs translate the output, nonzero multipliers can be absorbed into signs, and each new sign sends \((x,y,y)\) to \((2y,x+y,x+y)\). At fixed \(j\) this averages two distinct cyclic translates of the old counts. Thus each additional covered sign strictly increases \(\sum r_i^\rho\) for \(0<\rho<1\) and the Shannon information. At \(\ell=j\) the counts differ by at most one, optimal for any trit.

Let \(L_j(t)=x_j^t+2y_j^t\), omitting zero counts even at \(t=0\). With \(P_{r,j}=[z^j]P_r(z)\), the exact sums are
\[
 \begin{aligned}
 S_{\rm bal}(t)&=\sum_j P_{26,j} L_j(t),\\
 S_{50}(t)&=(6+2^t)\sum_j P_{25,j} L_j(t),\\
 S_{\rm ad}(t)&=S_{\rm bal}(t)-\sum_{j\ge4} U_j\big(L_j(t)-2^t L_{j-1}(t)\big).
 \end{aligned}
\]
The first allows an arbitrary trit, the second fixes row 50 and the third chooses a single actual row optimally after the ordinary answer. All 81 rows see column zero. Row 50 misses only column 12, and no row sees everything. Since the other 26 flags are exchangeable, this proves optimality of row 50 among fixed choices. Adaptive coverage is \(j\) unless \(J\) meets every row's zero set, in which case row 50 attains \(j-1\). The exceptional count \(U_j\) is the number of ordinary outputs with that property and \(j\) ambiguities.

Here is a reproducible finite count. The columns nonzero in all rows are \(0,1,3,7,9,19,21,25\). Among the other 19, only subsets containing 12 can meet every zero set. Of the \(2^{18}\) candidate subsets, the counts \(t_i\) at sizes \(0,\ldots,19\) passing all 81 tests are

    0 0 0 0 7 297 2354 8947 21120 34927 43152 41230 30972 18365 8539 3058 816 153 18 1

For example \(\{4,12,14,15\}\) passes. I also checked the counts by inclusion-exclusion, combining identical unions of zero sets. Accordingly
\[
 U_j=[z^j]P_7(z)\sum_{i=0}^{19}t_i6^{19-i}z^i,\qquad
 2^{-81}\sum_j 2^j U_j=1064744563/17179869184.
\]
The adaptive and arbitrary choices have equal image counts because all misses have \(j\ge4\). Their weighted prices differ strictly whenever \(0<\rho<1\). The worst ordinary fibre splits as \((44739244,44739242,44739242)\) under the best actual row versus a balanced split \((44739243,44739243,44739242)\).

For a numerical certificate set \(h_j=j-2^{-j}(x_j\log_2 x_j+2y_j\log_2 y_j)\), with \(0\log 0=0\), and \(A_r=8^{-r-1}\sum_j2^j P_{r,j}h_j\). Each row gives the increment above 74.

| Supplement | \(H_1-74\) | \(\lfloor10^{12}(H_1-74)\rfloor\) |
|---|---|---:|
| Fixed row 50 | \(A_{25}\) | 1579140550879 |
| Optimal row after ordinary display | \(A_{26}-2^{-81}\sum_{j\ge4}2^jU_j(h_j-h_{j-1})\) | 1580255201940 |
| Arbitrary balanced trit | \(A_{26}\) | 1580262228548 |

For each positive integer write \(n=2^k u,\ 1\le u<2\). I used exact rational interval arithmetic on \(\log_2 n=k+\log(u)/\log(2)\). With \(z=(u-1)/(u+1)\), approximate \(\log(u)\) by \(2\sum_{i=0}^{15}z^{2i+1}/(2i+1)\) with remainder between zero and \(2z^{33}/(33(1-z^2))\), also at \(u=2\) for the denominator. Both interval endpoints gave the stated integer in all three cases. The resulting uniform board floors are 75.57914 and 75.5802552 effective bits for the two actual one-coordinate supplements. Neither requires reading the other 80 signed coordinates.

### Uniform price separation even at equal image count

The Shannon increments also control the actual weighted gap. For integer fibre sizes at most \(D\), of equal total \(N\), pad with zeros as needed. Suppose each balancing step averages permutations of the old counts and ends in integer counts. This includes exposing an additional covered sign, independently inside each ordinary fibre. Write \(\Delta H_t\) for the increase and \(\epsilon=1-\rho\). For \(0<\rho<1\),
\[
 \rho D^{-\epsilon}\Delta H_1 \le \Delta H_\rho\le D^\epsilon\Delta H_1.
\]
On \([0,D]\) the function \(x^\rho+\rho\epsilon D^{-\epsilon}x\log x\) is concave by its second derivative. Conversely \(x^\rho+\epsilon x\log x\) has convex piecewise linear interpolation at integers. Its second derivative is nonnegative on \([1,D]\), and the first discrete second difference is \(2^\rho-2+2\epsilon\log 2\ge0\). Both functions are zero at zero. Apply Jensen to the averaging steps and sum, which bounds the increase of \(S(\rho)\) between \(\rho\epsilon D^{-\epsilon}N\log(2)\Delta H_1\) and \(\epsilon N\log(2)\Delta H_1\). Use \(ND^{-\epsilon}\le S(\rho)\le N\) and integrate \(1/S\) between the two sums.

For the three reports above, \(D=2^{27}\) and every good frame has \(\epsilon<.000334/31\). The two comparison factors are bounded below by .999787 and above by 1.000202, using \(\log 2<.694\) and \(\exp(x)\le1/(1-x)\) for \(0\le x<1\). The rational certificates therefore give the following **per-block board** differences for every good frame.

| Change | Increase in effective bits |
|---|---:|
| Fixed row 50 to best row after ordinary display | \(0.0011144<\Delta H_\rho<0.0011149\) |
| Best such row to unrestricted balanced trit | \(0.000007025<\Delta H_\rho<0.000007029\) |

Multiply by \((w-u)\log 2\) for the centered board price difference. The second difference survives despite equality of the two image counts. Neither difference alone proves a strict separation between the actual seen prices of arbitrary arithmetic samples.

## Layout sums, active entries and finite sector bounds

Written derivations below. I inspected local sources without compiling.

### Dependency boundary

A search of the pinned ERH sources found eight files directly importing [Price.Sum](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Sum.lean#L3).

| File | Use outside Price.Sum itself |
|---|---|
| [Price.View.Sum](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Sum.lean#L22) | The four layout lemmas replaced by the direct view proof above |
| [Price.Limit](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Limit.lean#L205) | val_le_of_entry_le in price_limit |
| [Price.Tangent](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Tangent.lean#L162) | val_sum_le_soft to pass a sum to the residue tangent |
| [Price.Movement](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Movement.lean#L93) | val_wire to move a leg |
| [Price.Joint.Split](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Split.lean#L218) | val_wire and val_add_le to extract an expensive branch |
| [Price.Envelope.Admissible](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Admissible.lean#L72) | val_shared and val_sum_le_soft |
| [Price.Envelope.Wire](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Wire.lean#L100) | val_wire to calibrate the geometric wire |
| [SpectralPrice.TensorPrice](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/SpectralPrice/TensorPrice.lean#L67) | val_shared |

For the layout replacement, Price.Basic and Price.Soft still suffice for every statement by the original direct argument. For the reversed route first make the new Price.View.Sum depend on Price.View.API and Price.Soft alone. Then use [cost_view](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/API.lean#L120) on \(L.\mathrm{view}\). Its sites and relation are the original ones. A public import of the new view module from the new layout module also exports Basic and Soft if preserved through public imports. The old public edge from View.Sum to Sum must be removed before reversing the edge. For minimal changes downstream a separate file importing both replacements can provide the combined surface. The similarly named Transcendence.Tensor.Price.Sums is a distinct module.

### Tags and equality in the entry bound

[direct_tags](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Sum.lean#L29) admits a useful extension. Take any payloads \(A_i\) and tag tensors \(B_i\) on layouts \(L,M\) supported in the same nonempty \(s\). If each pair of live terms \(i\ne j\) is distinguished at every site by at least one of its two factors, then
\[
 P\left(\sum_i A_i\otimes B_i\right)
 =\mathrm{soft}_{W(s)}\big((P(A_i)+P(B_i))_i\big).
\]
The distinguishing factor can depend on the pair and the site. Apply direct on the product, then val_tmul. If labels collide, join two live indices when the two products admit locally agreeing nonzero entries at some site. The connected components are the finest partition that keeps entire summands and has direct disjointness across parts. Direct gives an exact outer soft sum of the component prices. Identical tags can first be combined algebraically, removing any zero totals. An empty family costs \(\bot\).

A sharper criterion concerns the entry bound itself. Let \(s\) be a nonempty finite set of plane sites containing the support of the layout, \(D=\{x:T_x\ne0\}\), and \(v\) any absolute value supporting a PlanePrice. Then
\[
 P(L,T)=\mathrm{soft}_{\mathrm{width}(s)}
       ((\log v(T_x))_{x\in D})
 \quad\Longleftrightarrow\quad
 \text{each vertex of }\mathop{\mathrm{conv}}\nolimits(s)
 \text{ distinguishes every pair in }D.
\]
Here width means Flat.width of the stated set. For a centered view include zero in \(s\). In particular a centered unit signal on \(N>0\) labels achieves the full width times \(\log N\) exactly when all nonzero vertices know the whole label.

For sufficiency restrict to \(D\) via cost_comap. Identity copies on the vertices are below this view, which is itself below identity copies on \(s\). The two copy prices coincide since both hulls agree. For necessity suppose two active labels agree at a vertex \(a\). Group by the local label there. Every group is supported on \(s\setminus\{a\}\) after restriction, and hence costs at most the weighted entry soft sum at its reduced width \(u\). This width is strictly below \(w=\mathrm{width}(s)\). Indeed removing a vertex strictly shrinks the hull. Its support function drops on an open arc of positive angular measure. One may translate a remaining point to zero to work with cells. See [vertices_min and convexHull_vertices](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Geometry/Base.lean#L81), [support_le_support](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Geometry/Cell.lean#L92), [width_eq_angular](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Geometry/Width.lean#L24) and [angular_pos](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Angular/Basic.lean#L48).

On a nonsingleton group this reduction gives a strict saving. Write \(p_x=v(T_x)^{1/w}/\sum_{\rm group}v(T_y)^{1/w}\). For \(0<u<w\), \(\sum p_x^{w/u}<1\). At \(u=0\) the maximum is strictly below the soft sum. Fold the groups at \(w>0\), using [soft_fiberwise](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Soft.lean#L245) for the full reference value. Empty and singleton \(D\) give equality directly. On a singleton site the layout separates and the price is the maximal entry by val_atom. For raw views first merge repeated signatures and remove cancellations before applying this layout statement.

### A finite bound for every graded array

Use [Graded.sector, cost, rate and pressure](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Defs.lean#L52) at a fixed PlanePrice and finite label, row and tap types. Choose any fixed nonempty set \(s\) covering the centered label and all degree sites. Write \(w=\mathrm{Flat.width}(s)\), \(c_n(d)\) for the unscored sector price, \(\sigma\) for the score, and \(D_n\) for the nonzero sectors of length \(n>0\). In extended values,
\[
 \sup_{d\in D_n}\mathrm{rate}(n,d)
 \ \le P\le\
 \frac1n\mathrm{soft}_{w}\big((c_n(d)+\sigma(d))_{d\in D_n}\big).
\]
For an infinite family the right hand expression is the supremum over finite subfamilies. For \(0<|D_n|<\infty\) the gap is at most \(w\log |D_n|/n\). This uses only the actual nonzero totals. If single-letter degrees are bounded by \(D\), then \(D_n\subseteq\mathrm{Iic}(nD)\), so [Graded.count](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Count.lean#L45) makes the gap tend to zero. No sign condition on the score is needed for this finite bound.

**Proof.** Fix a nonzero sector of length \(m>0\) with total \(e\). Its \(n\)-fold product has price \(n c_m(e)\). Reorder its \(mn\) positions into \(m\) blocks of length \(n\). Partition the entries by the \(m\) new totals \(d_1,\ldots,d_m\). Only finite choices occur because the entire total is \(ne\) and every coordinate is nonnegative. Each piece is the product of the \(m\) sectors at \(d_i\), restricted to the original \(n\) totals each equal to \(e\). These restrictions are products of local zero-one predicates, one per row or tap coordinate. Reordering is a local equivalence. Thus the price of a piece is at most \(\sum_i c_n(d_i)\). Empty intersections contribute zero tensors. On all surviving pieces, \(\sum_i \sigma(d_i)=n\sigma(e)\). Add the common shift to the soft fold over pieces, enlarge the sum to all tuples of the finitely many participating \(d_i\), and factor the exponential sum. This yields
\[
 n(c_m(e)+\sigma(e))
 \le m\,\mathrm{soft}_w((c_n(d)+\sigma(d))_{d\in D_n}).
\]
At width zero use maxima. Divide by \(mn\) and take the supremum. An all-zero array has pressure \(-\infty\).

For Lean, [Word.prodEquiv and axesEquiv](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Word.lean#L60) and [view_wordLayout](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Axes.lean#L29) identify the degree legs. Use View.Has.pure and [pure_prod](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Pure.lean#L77) for the intersection mask, [cost_mul](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/API.lean#L143) over the prime subring, cost_comap with the common restricted domain for extension by zero, and cost_tpi for the products. Then use cost_sum_le_soft, soft_add_const, expBot_soft and [pressure_le](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Basic.lean#L48). The additional direct imports to plan beyond the new view sum API are Pressure.Sector.Axes and Pressure.Sector.Rate, plus Pressure.Sector.Count for convergence.

Another consequence is a finite refinement of [Transform.pick](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Comparison.lean#L102). In its notation let \(N=mn\), \(S\) be its common site set, \(w=\mathrm{Flat.width}(S)\). Restrict \(t\) to indices whose **expanded** piece is nonzero. With \(g_d=\sigma_a(d)+N\eta-m\sigma_b(e)\ge0\) on those pieces, soft folding and cost_piece give
\[
 \mathrm{rate}_b(n,e)-\eta
 \le N^{-1}\mathrm{soft}_w((N\,\mathrm{rate}_a(N,d)-g_d)_{d\ \mathrm{active}}).
\]
Thus a source rate matches the target minus \(\eta\) with penalty at most \(w\log(\sum_{\rm active}e^{-g_d/w})/N\) for \(w>0\). This can be negative when the score gap already pays for the number of choices. For zero width the ordinary maximum of the penalized rates suffices. Nonzero expanded piece implies nonzero raw piece, so the same live witness proves the score inequality. The target's positive length and nonzero sector force a nonempty active set. This sharpens the finite comparison before taking the original limit.

### Exact price of a two-site matrix and rank-sensitive movement

For a matrix \(A:X\times Y\to K\) with row and column sites \(a,b\), choose a nonzero pivot of maximal absolute value. Clear its column and row by elementary additions and repeat on the remaining rectangle until zero. Write \(p_1,\ldots,p_r\) for the pivots. Then
\[
 P\big((\mathrm{atom}\ a\ X).\mathrm{prod}(\mathrm{atom}\ b\ Y),A\big)
  =\mathrm{soft}_{W\{a,b\}}\big((\log v(p_i))_{i=1}^r\big).
\]
The shears and their inverses have coefficients of absolute value at most one. They are local kernels, so [mono_kernel](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean#L45) preserves price in both directions. The surviving entries have distinct rows and columns. Apply the disjoint weighted-label calculation. No completeness assumption on the valued field is needed. At trivial valuation this is \(W\{a,b\}\log\mathop{\mathrm{rank}}\nolimits A\) for nonzero \(A\), and zero matrices cost \(\bot\). With coincident sites it is the largest log entry.

For [move_leg_left](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Movement.lean#L82) the right layout on \(Y\) can be arbitrary. Use **only row operations** to leave \(r=\mathop{\mathrm{rank}}\nolimits T\) nonzero rows of \(T:X\times Y\to K\). Choose a largest entry among unprocessed rows, clear its column in all other unprocessed rows and set aside that pivot row. All operations are invertible bounded local kernels at either placement of the moving leg. Omit the resulting zero rows by restriction and zero extension at that leg. The same compressed tensor serves both placements. Therefore for \(T\ne0\)
\[
 |P_{\rm real}(a)-P_{\rm real}(b)|\le W\{a,b\}\log r.
\]
This improves on counting even the active rows when they are linearly dependent. It also sharpens [move_one](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Movement.lean#L105) after exists_split. The rank of each original leg's flattening is unchanged by reassigning all the other sites. For an actual two-site identity matrix moved onto its other endpoint equality holds.

### Exact graded pressure for interacting rows and columns

Take a single classical label, one row and one tap, score \(\alpha i+\beta j\), coefficients \(A_{ij}\), and \(w\) the distance between the sites. For a finite matrix choose a nonzero pivot maximizing
\[
 \lambda(i,j)=\log v(A_{ij})+\alpha i+\beta j
\]
in the current rectangle. Clear its row and column, then recurse. The pressure is exactly \(\mathrm{soft}_{w}((\lambda_k)_k)\) for the successive pivot scores, with \(\bot\) interpreted as \(-\infty\). For an infinite matrix take the supremum of the answers on finite rectangles. Restricting to a rectangle on each letter is a product of local masks. Conversely a fixed sector with totals \(d,e\) uses only the rectangle \([0,d]\times[0,e]\).

**Weighted operations.** A finite row kernel \(U_{i'i}\) with \(\log v(U_{i'i})+\alpha(i'-i)\le0\) on every nonzero entry cannot increase pressure. For a fixed target sector of length \(m\) and row total \(d'\), expand its tensor power of order \(n\) by source row totals \(d\). The tap total is unchanged. The kernel of the contribution at \(d\) is a product of row kernels and a tap restriction. Its log absolute value is bounded by \(\alpha(d-nd')\) on the entire input-output layout. Divide the kernel by any maximizing nonzero entry, apply mono_kernel and restore the scalar by val_smul. Zero kernels cost \(\bot\). Adding the target score now gives an upper bound by the corresponding scored source price. With source row degrees at most \(D\), there are at most \(mnD+1\) choices of \(d\). Fold, divide by \(mn\) and send \(n\) to infinity. The same holds for column kernels and \(\beta\). In a pivot step, maximality makes each shear ratio satisfy its weighted inequality. The inverse changes only the sign of that ratio.

The nearest [Transform](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Transform.lean#L63) requires an integral kernel **and** a score comparison. Here a valuation gain may offset a score increase, so the general step needs the preceding direct proof. [Word.prod_finsum](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Transform.lean#L35), the word layout and the proof pattern of [Transform.pressure](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Comparison.lean#L130) supply the relevant finite decomposition. For the two-site specialization one can work directly with Layout.atom and Layout.prod and [val_smul and mono_kernel](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean#L45).

**After elimination.** The remaining pairs form a matching. Every live word is determined by either its row word or its tap word. Thus the price in a sector is the soft sum of its word log coefficients. Adding its score replaces each log coefficient by the sum of the chosen \(\lambda_k\). At positive width the sum of the exponentials across all length-\(n\) words is \((\sum_k e^{\lambda_k/w})^n\). Only polynomially many totals divide this sum, so the largest sector has the same normalized limiting log value. Every sector is bounded above by the total. At width zero simply repeat a maximizing pair. This proves the formula and subsumes [pressure_wire](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Wire.lean#L91) on the identity diagonal.

### An arithmetic consequence for one nonlinear tap

For a single label, row and tap, the actual [Bose.table](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Bridge.lean#L57) has matrix
\[
 A_{ij}=[x^i]\,h(x) f(x)^j .
\]
Here \(h\) is the supplied formal weight, normally one, and \(f\) is the priced tap series. By [Bose.score](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Press.lean#L26), \(\alpha=-r.b/t,\ \beta=a.b/t\) for row \(r\), tap \(a\) and \(t>0\). Put \(w=\|a.\mathrm{site}-r.\mathrm{site}\|\) and take
\[
 H=\sup_{i\ge0}(\log v(h_i)+\alpha i),\qquad
 L=\sup_{i\ge1}(\log v(f_i)+\alpha i),\qquad B=\beta+L ,
\]
omitting zero terms. Suppose \(H\) is real and \(L<+\infty\), allowing \(L=-\infty\). The latter condition holds for \(\alpha\le0\) by [Pricing.integral](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Pricing.lean#L20).

If \(f_0\ne0\) and \(\beta+\log v(f_0)>0\), pressure is \(+\infty\) by the lowest nonzero row of \(h\). Otherwise the answer is
\[
 H+\mathrm{soft}_{w}((jB)_{j\ge0}).
\]
At \(L=-\infty\) only the \(j=0\) term contributes. For finite \(B<0\) and \(w>0\) this is \(H-w\log(1-e^{B/w})\). For \(w=0\) it is \(H\) if \(B\le0\). The remaining cases give \(+\infty\). An identically zero weight gives \(-\infty\) directly. If \(H=+\infty\), column zero suffices for \(+\infty\). For unit weight and \(L=+\infty\), column one already suffices.

**Proof.** In each rectangle beginning at degree zero, the binomial column operation replacing \(f\) by \(f-f_0\) and its inverse obey the weighted kernel condition. Indeed \(\binom jk(\pm f_0)^{j-k}\) with \(k\le j\) is allowed since integers have absolute value at most one. Work with the centered series. When \(H,L\) are attained at their respective smallest indices \(l,k\), \(k\ge1\), column \(j\) has maximum row-weighted log magnitude \(H+jL\) at \(i=l+jk\), strictly smaller for \(i<l+jk\). In the coefficient at this index only the product of smallest maximizing terms has full weighted magnitude. The ultrametric inequality excludes cancellation of that term in every characteristic.

Truncate to columns \(0,\ldots,N\) and sufficiently many rows to include all the indicated indices. Pivot in increasing column order at \(l+jk\). Each pivot permits weighted row elimination. For every later column the pivot row has strictly smaller weighted magnitude than that column's maximum. The elimination changes that column only by terms strictly below its maximum, preserving the stated first maximizing index. To clear the pivot row in later columns one need not assume any sign of \(B\). Instead first finish row elimination in all columns. On the selected rows the resulting square matrix is upper triangular, with entries in column \(j\) bounded in row-weighted log magnitude by \(H+jL\). Process columns from last to first, using the last nonzero row of each column to clear the entries above it by weighted row operations. Previously diagonalized columns are unchanged. This gives a matching with scores \(H+jB\), proving the formula on these rectangles and hence on their supremum.

If a finite supremum is unattained, replace \(\alpha\) by \(\alpha-\epsilon\) with \(\epsilon>0\). Both nonempty suprema are then attained. As \(\epsilon\downarrow0\), each fixed sector rate increases to its original value. Taking suprema over sectors and over \(\epsilon\) in either order gives the formula, also at the divergence boundary. The ordinary [Bose.wire](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Products.lean#L56) is the case \(h=1,\ f=x\). This is a written single-tap consequence. It uses the pressure and price axioms and by itself supplies no prime distribution estimate.

## One valuation supplies the residue inequality

**Status.** The following are written derivations against the pinned sources. No Lean checks were run for these extensions. The price axioms and the indicated existence inputs are retained.

Let \(K\) be a number field, \(A,F\) fields, \(H:\mathrm{ColdPrice}\ A\), \(i:K\to A\) a field embedding and \(\rho:\mathcal O_K\twoheadrightarrow F\) a ring map. The proof of [exists_reduction](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Residue.lean#L28) factors into the following two claims.

* Pick the place \(v\) with ideal \(\ker\rho\). The only arithmetic witness needed for the reduction step is one [sample](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/ProductFormula.lean#L66) \(P:H.\mathrm{Sample}\ i\ t\ v\) at any \(t>0\). Even its upper bound on integral images of \(\mathcal O_K\) suffices here. The singleton test at \(1\) supplies such a witness under [ProductFormulaAt](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/ProductFormula.lean#L74). This is the exact use of [sample_nonempty](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Sampling.lean#L18).
* For some **same** \(J:\mathrm{ColdPrice}\ F\) both \(\mathrm{IsReduction}\ (P.\mathrm{pricing}\ h_t)\ \rho\ J\) and \(\mathrm{IsReduction}\ (H.\mathrm{global}\ i)\ \rho\ J\) hold, where \(h_t:0\le t\). These are universal over every finite shape, layout and integral lift by [definition](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Extraction/Reduction.lean#L18). Apply [Price.exists_residue](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Tangent.lean#L308) with \(j=i\circ\mathrm{coe}\). For \(r\in\mathcal O_K\), \(P.\mathrm{av}(jr)=|r|_v^t\le1\), strictly less than 1 precisely on \(\ker\rho\). Transitivity with the sample upper bound gives the second claim. This uses neither an archimedean estimate nor unramifiedness nor algebraic closure.

The matching prime matters for the thermal assertion. A scalar \(r\) with \(\rho r\ne0\) must have \(0\le t\log|r|_v\) by [scalar pricing](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Basic.lean#L154). Thus \(v.\mathrm{asIdeal}\subseteq\ker\rho\), forcing equality by maximality. At \(t=0\), the sample equality at zero itself fails since \(0^0=1\) for real powers here. A valuation alone omits the plane price and its upper bound.

**Local lifts.** The two comparisons extend to the whole valuation ring \(v.\mathrm{whole}\) with its extended residue map and [P.atWhole](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Sample.lean#L29). By [localization](../../L37/stable/.lake/packages/mathlib/Mathlib/RingTheory/DedekindDomain/AdicValuation/Valuation.lean#L517), each coefficient has an integral denominator outside the prime. Multiply their finite product \(d\) into the tensor. Both cold prices are unchanged since \(d\) and \(\rho d\) are nonzero. The thermal shift is \(t\log|d|_v=0\). This also extends any previously chosen global reduction comparison.

**Largest cold price under a fixed thermal witness.** For an integral lift \(T\) write \(aL\) for dilation by \(a>0\). The construction in [rate](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Tangent.lean#L50), [tangent](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Tangent.lean#L80) and [val_of_lift](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Tangent.lean#L241) gives
\[
 J_P(L,\rho T)=\inf_{a>0} a^{-1}P(aL,iT).
\]
Here scaling preserves \(\bot\). Any cold comparison \(J'\) under \(P\) can be applied at \(aL\) and divided by \(a\), so \(J'\le J_P\) by surjectivity. This is a greatest element for **that thermal witness**. The exported existence theorem alone forgets the infimum identity. A stronger wrapper needs the construction in scope. The argument gives no ordering between unrelated samples.

**Uniform sensitivity to the lift.** Suppose two lifts \(T,T'\) have common nonzero reduction and \(T_x-T'_x\in\mathfrak p_v^\ell\) for every \(x\), \(\ell\ge1\). Let \(s\) be a nonempty finite cover of the layout support, \(w=\mathrm{Flat.width}(s)>0\), \(M=\#\{x:T_x\ne T'_x\}\) and \(h=t\ell\log(v.\mathrm{step})\). For \(R_a(T)=P(aL,iT)/a\),
\[
 \left|e^{R_a(T)/w}-e^{R_a(T')/w}\right|
 \le \sum_{x:T_x\ne T'_x}|T_x-T'_x|_v^{\,t/(aw)}
 \le M e^{-h/(aw)}.
\]
Indeed fold one tensor together with the changed scalar basis vectors in either direction using [val_sum_le_soft](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Sum.lean#L44), the width \(aw\), and [mem_pow_iff](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Arith/Place/Value.lean#L109). A unit entry makes both rates nonnegative by [entry_le_val](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Basic.lean#L159). Thus the absolute rate difference is at most \(w\log(1+M e^{-h/(aw)})\). At zero width both rates vanish by the max rule. This controls changing representatives at fixed resolution. Convergence of either rate to its tangent is a separate question. For a zero residue use \(\bot\) at the tangent.

### Compatibility with the receiver

[OrbInput.reduction](../orb-arithmetic27/OrbInput.lean#L23) selects the digit residue through surjectivity. The preceding choice also permits the thermal pricing in [Channel.low_price](../orb-arithmetic27/ChannelLow.lean#L34). With its finite nonempty \(E\), finite low family \(a\), and \(\mathrm{LowOK}\ V\ n\ a\ M\ B\), write \(P_c(V)=P.\mathrm{price.center}\ V\) and \(H_c(V)=H.\mathrm{center}\ V\). The bound becomes
\[
 J_P.\mathrm{center}(V.\mathrm{withLows}\ a)\le
 H_c(V)+\mathrm{charge}(a)-[H_c(V)-P_c(V)] .
\]
The bracket is nonnegative by the sample upper bound on the view's integral indicator tensor. When each low residue is held on its specified cell, [Channel.improved](../orb-arithmetic27/ChannelSaving.lean#L77) also subtracts \(\mathrm{saving}(a)\). Keep its held hypotheses explicit. Shared unit copies have equal cold and thermal price, so a uniformly positive bracket needs new information. A different preassigned \(J\) needs its own thermal comparison. This local argument does not supply the global product formula for the activation gain.

### Larger residue targets

When \(A\) is algebraically closed, the existence of a cold comparison under \(H\) extends on paper to **any** ring map \(\rho:\mathcal O_K\to F\) into a field. Set \(\kappa=\mathop{\mathrm{Frac}}\nolimits(\mathcal O_K/\ker\rho)\). In characteristic zero take \(B=A\) with price \(H\). Otherwise choose the matching sample and let \(B\) be the residue field of its valuation ring in \(A\). This \(B\) is algebraically closed. Lift any monic polynomial to the valuation ring and take a root in \(A\). The root is integral, hence valued at most one, so reduces to a root. The [valuation construction](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Arith/Place/Value.lean#L148) and [residue theorem](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Tangent.lean#L308) applied to that entire ring give a cold price on \(B\) with the required comparison on \(\kappa\).

For algebraic \(F/\kappa\), embed \(F\) into \(B\) over \(\kappa\) and [restrict](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Restrict.lean#L45). For general \(F\), each finite \(D\subset F\) gives a map \(\kappa[D]\to B\) fixing \(\kappa\) by taking a maximal ideal and using [Zariski's lemma](../../L37/stable/.lake/packages/mathlib/Mathlib/RingTheory/Jacobson/Ring.lean#L697) on the quotient. Extend each partial map arbitrarily off its domain. An ultrafilter containing every tail of finite subsets gives a [Model](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Limit.lean#L15), as any prescribed pair eventually belongs to the domain. [Model.cold_limit](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Limit.lean#L228) now gives a cold price on \(F\) agreeing exactly on \(\kappa\)-tensors. The same initial \(B\) and price work for all targets with that kernel. This extension uses additional algebra and compactness beyond the small surjective reduction module.

## Sharp allowances for repeated and simultaneous sampling

Continue with \(H.\mathrm{ProductFormulaAt}\ i\). In this section \(T:X\to K\) is nonzero, \(X\) finite, and the entries are globally integral unless stated otherwise. Put \(w_v=v.\mathrm{place.weight}\), \(A(T)=\mathrm{Price.arch}(T)\), and use real values for nonzero tensors. For a sample at temperature one define
\[
 D_v(a)=aH(L,iT)-P_v(aL,iT),\qquad a>0.
\]
The [original quantifiers](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/ProductFormula.lean#L74) allow the samples to depend on the layout, tensor, finite set of places and common temperature. Once chosen, their upper bounds cover **all** locally integral tensors over \(A\).

**One temperature suffices.** For \(r>0\) give a sample at temperature \(\tau\) the new absolute value \(\mathrm{av}^r\) and price \(P^{(r)}(L,U)=rP(L/r,U)\), using strict scaling at \(\bot\). The absolute value is ultrametric, so even \(r>1\) is allowed. Positive dilation preserves pure kernels and blocks, the unit ball is unchanged, and [width_image_smul](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Scale.lean#L12) plus [scaleBot_soft](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Scale.lean#L26) give the direct law. Cold homogeneity gives the upper bound. This is a sample at \(r\tau\). Testing at \(L/r\) and multiplying by \(r\) converts the product formula at **one fixed positive temperature for all layouts** to the full statement. Rescaling leaves the tangent above unchanged by substituting \(a/r\) for \(a\).

**One query pays for a whole interval of scales.** The defect \(D_v\) is nonnegative by the upper bound and concave by [convexOn_real](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Convex.lean#L21). It is nondecreasing, since a strictly negative secant slope would force negative values far to the right. Apply the product formula at temperature one on \(RL\) with \(R>0\). For every \(a,t>0\) with \(a/t\le R\), the normalized defect for the rescaled sample is
\[
 \frac{H(aL,iT)-P_v^{(t)}(aL,iT)}{t}=D_v(a/t)\le D_v(R),\qquad
 \sum_{v\in s} w_vD_v(R)\le A(T).
\]
Translations are free by [val_translation](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Convex.lean#L65). Thus even the maximum normalized loss across these readings costs only once at each place.

**Sharp sum rule.** Given any finite family of readings \(v_j,a_j,t_j,\lambda_j\) with \(a_j,t_j>0\), \(\lambda_j\ge0\), and \(B\ge0\), the guarantee
\[
 \sum_j\lambda_j\left(H(a_j L,iT)-P_{v_j}^{(t_j)}(a_j L,iT)\right)\le B A(T)
\]
with samples chosen for each test holds for **every** nonzero integral test if and only if
\[
 \forall v,\quad \sum_{j:v_j=v}\lambda_j t_j\le B w_v .
\]
For sufficiency take \(s=\mathop{\mathrm{im}}\nolimits v\), choose \(R\) at least every ratio \(a_j/t_j\), and group by \(v\). For necessity fix \(v\). A positive power of \(\mathfrak p_v\) is generated by some nonzero \(x\) by [finite class number](../../L37/stable/.lake/packages/mathlib/Mathlib/NumberTheory/NumberField/ClassNumber.lean#L75) and [isPrincipal_pow_card](../../L37/stable/.lake/packages/mathlib/Mathlib/RingTheory/ClassGroup/Basic.lean#L480). Test the scalar \(x\) on a one-point layout. Its losses are precisely \(-t_j\log |x|_v\) above \(v\) and zero elsewhere. Its archimedean cost is \(-w_v\log |x|_v\) by the [scalar product formula](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Arith/Place/Product.lean#L63). The test even rules out excess weight if the witnesses are chosen separately. Over \(\mathbb Q\), two full readings at \(p\) on \(T=p\) already require twice the usual budget. At fixed \(t\) the sufficiency proof needs only reindexing and the upper bound, with no convexity import.

**Several tests.** For finitely many tests \((L_k,T_k)\) and nonnegative rational coefficients \(m_k\), there is a common family of samples satisfying
\[
 \sum_{v\in s} w_v\sum_k m_k\sup_{0<a\le R} D_{v,k}(a)
 \le \sum_k m_k A(T_k).
\]
Clear denominators, tensor the designated numbers of copies at dilation \(R\), and use [real_tmul](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Basic.lean#L258) and [arch_tmul](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Arch.lean#L90). For zero total multiplicity use arbitrary samples. This controls the aggregate. For finitely many tests one also gets simultaneous **expected** individual allowances. Form the vector of weighted losses across tests for a common family. Its closed convex hull intersects the box of individual upper bounds by finite-dimensional separation. A separating normal would be nonnegative and violate the aggregate assertion, with rational approximation valid because each integral defect at \(R\) is bounded above by \(RH(L,iT)\) minus the log magnitude of a fixed nonzero entry. Hence randomization over common families gives every individual estimate up to arbitrary positive error. Convex combinations of prices themselves need not satisfy the direct law.

**All places and dilations.** If \(A\) is algebraic over \(i(K)\), as in [price_pair](../orb-arithmetic27/OrbInput.lean#L27), the aggregate estimate extends to a single family at temperature one over all \(v\), with supremum over all \(a>0\) and nonnegative real \(m_k\). Use an ultrafilter over increasing finite sets of places, \(R\to\infty\), and rational approximations to the \(m_k\). Fill omitted places by arbitrary samples. At each fixed \(v,x\in A\) there are only finitely many possible absolute values. For \(x\ne0\), in a polynomial relation over \(K\) two terms must attain equal maximal absolute value, forcing \(\mathrm{av}(x)^{j-i}=|c_i/c_j|_v\) for some pair \(i<j\) of nonzero coefficients. Consequently the values stabilize along the ultrafilter. Apply [track_of_stable](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Limit.lean#L99) and [price_limit](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Limit.lean#L188) with identity coefficient maps. The [descent proof](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Descent.lean#L208) shows how the sample upper bound passes to the limit. Pass each fixed finite partial inequality by [Converges.real](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Limit.lean#L173), then take suprema by nonnegativity. The same argument allows countably many tests if \(C=\sum_k m_k A(T_k)<\infty\), by first truncating the list. In particular every positive-weight test obeys
\[
 0\le H(L_k,iT_k)-P_v^{(t)}(L_k,iT_k)\le t C/(w_vm_k)\quad(t>0).
\]
For arbitrary \(A\) one may first [restrict](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Restrict.lean#L20) to \(K\), obtaining the compactness conclusion over \(K\).

One consequence is a family independent of the test for **convergence** at \(t\downarrow0\). Enumerate integral tests on finite numbered shapes with rational placements, taking \(m_k=2^{-k}/(1+A(T_k))\) for \(k\ge1\). The list is countable since \(K\) is countable and layouts have finite support and finitely many relations on a fixed finite shape. Both prices change by at most \(\delta\log |X|\) when every active position moves by at most \(\delta\), by [move_le](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Movement.lean#L153). This gives convergence at every placement by density. Clearing denominators adds a scalar shift tending to zero. The test-specific coefficients \(1/m_k\) remain in the quantitative bound.

**Nonintegral tests.** For \(T\ne0\), put \(M_v=\max_x |T_x|_v\). The scale-invariant defect \(H(L,iT)-P_v^{(t)}(L,iT)+t\log M_v\) is nonnegative by dividing by an entry attaining \(M_v\). Its weighted sum is bounded by \(t(A(T)+\sum_v w_v\log M_v)\) for suitable samples. Clear denominators and include the finite support of the new maxima different from 1, then use the scalar product formula to cancel the denominator. The uncorrected finite assertion for arbitrary tensors would fail for \(T=1/p\) over \(\mathbb Q\) with no queried places.

### Rank savings and exact local prices in the two-site case

A matrix \(T\) on two distinct sites at width \(w>0\) has a **sample-independent** thermal cost. Assume it has integral entries and rank \(r>0\) over \(K\). At \(v\) take elementary divisor exponents \(0\le e_{v,1}\le\cdots\le e_{v,r}\) and put \(h_v=\log(v.\mathrm{step})\). In each remaining rectangle pivot on an entry of largest absolute value. Integral row and column operations and their inverses reduce it to a diagonal. These operations preserve price by [mono_kernel](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean#L47), preserve rank modulo the prime and preserve the ideal of each size of minors by multilinearity. The diagonal blocks then give by the [direct law](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean#L58)
\[
 H=w\log r,\qquad P^{(t)}=w\log\sum_{j=1}^r e^{-t h_v e_{v,j}/w},
 \qquad J=w\log r_v,\quad r_v=\#\{j:e_{v,j}=0\}.
\]
The last value is \(\bot\) at \(r_v=0\). For \(T=\mathop{\mathrm{diag}}\nolimits(1,q,\ldots,q)\) over \(\mathbb Q\) at \(q\), the residue cost is zero and \(P^{(t)}=w\log(1+(r-1)q^{-t/w})\). Thus even a thermal price approaching \(H\) at low temperature is consistent with a large residue loss. This example concerns a raw matrix.

Take any fixed nonzero \(r\)-minor \(\Delta\). At every finite place \(v\), \(h_v\sum_j e_{v,j}\le-\log|\Delta|_v\). At each infinite place \(u\), orthogonalizing the columns gives \(|\Delta|_u\le(\|T\|_{2,u}/\sqrt r)^r\) by the arithmetic-geometric mean inequality. Using [sum_weight_inf](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Arith/Place/Product.lean#L306) and the scalar product formula gives two bounds
\[
 \sum_v w_v h_v(r-r_v)\le\sum_v w_v h_v\sum_j e_{v,j}
 \le r\left(A(T)-\tfrac12\log r\right),
 \qquad
 \sum_v w_v\frac{H-P_v^{(t)}}{t}\le A(T)-\tfrac12\log r .
\]
The second uses the geometric mean of the \(r\) exponential terms. It permits a different \(t>0\) and width at each place. Equality in the second bound holds for \(xI_r\) with \(x\) any nonzero global integer of \(K\). The same defect bound holds for scalar diagonal blocks distinguished at all sites. Rank of an arbitrary flattening does not furnish the two-site price formula without a separate comparison. This matrix estimate uses ordinary scalar arithmetic and the local price laws once the prices exist.

### Stronger constants at the actual pressure interface

[Descent](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Descent.lean#L107) uses [query](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Sampling.lean#L27) for the distinct places above a finite set. Its [local fallback](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Descent.lean#L200) uses sample existence. The arithmetic path goes through [pf_view](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Arch/ProductFormula.lean#L31), [pf_pressure](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Arch/ProductFormula.lean#L89), [pf_bose](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Arch/Bose.lean#L101) and [pf_sensor](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Arch/Sensor.lean#L115). Here a near-optimal **common** sector matters.

1. In [arch_words](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Arch/Word.lean#L44) write \(F_u(b)=|f(b)|_u e^{-\mathrm{cost}(b)}\). It suffices that \(Z_u=\sum_b F_u(b)^2<\infty\) at every infinite place. For nonzero \(f\), take
\[
 C_2=\tfrac12\sum_{u\mid\infty}w_u\log Z_u.
\]
Apply [sum_pi_le](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Arch/Summable.lean#L24) directly to \(F_u^2\). The injective word indexing gives \(e^{-2d}\|T\|_{2,u}^2\le Z_u^n\) and hence \(A(T)\le nC_2+d\). A useful concrete instance of the [Bose coefficient formula](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Arch/Bose.lean#L66) has one label, one row of budget zero and one tap \(f(z)=z+z^2-z^3\) with budget \(b=\log(5/2)\) over \(\mathbb Q\). The original tap test \(3<e^b\) fails. With the usual sum of squares of Laurent coefficients, for any real Laurent polynomial \(g\)
\[
 \|fg\|_2^2+\|(z+z^{-1})g\|_2^2=5\|g\|_2^2 .
\]
Indeed the shift is an isometry and \(z^{-1}-z\) is skew-adjoint. Thus \(Z\le\sum_{j\ge0}5^j e^{-2bj}=5\), permitting \(C_2\le\tfrac12\log5\). This extends the allowed polynomial test. Further input is needed for a saving on the particular sensor family.

2. For general \(A\), the sector argument gives \(C_2+\epsilon\) for any fixed \(\epsilon>0\), by replacing the [near-optimal margin](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Arch/ProductFormula.lean#L110) by \(\epsilon\tau/M\). If the subsequent bound is uniform in the witness one may let \(\epsilon\downarrow0\) in that final inequality.

3. For \(A\) algebraic over \(i(K)\), the pressure statement with its **existential** witness also holds with \(C_2\) exactly. Keep the original positive \(M,\tau\), finite set \(s\) of weight \(M\), score shift \(M(\mathrm{pos}-\mathrm{neg})=\tau\,\mathrm{budget}\), common integral coefficients, separating sector views and real pressures \(r,q_v(P)\). Choose nonzero sectors \(k\) of lengths \(n_k>0\) and degrees \(d_k\) whose cold adjusted rates \(r_k\to r\). For a common family \(P\) at \(\tau\), define the real coordinates
\[
 y_k(P)=\frac{\sum_{v\in s} w_v P_v(\mathrm{sector}_k)+M\,\mathrm{pos}(d_k)}{n_k}.
\]
These records form a compact subset of \(\mathbb R^{\mathbb N}\) by the same sample limit argument above. For every finite list, the aggregate estimate and finite-dimensional separation give a probability distribution on records with \(\mathbb E y_k\ge Mr_k-\tau C_2\) on that list. The convex hull is compact in finite dimension, so there is no approximation loss here. By [compactness of probability measures](../../L37/stable/.lake/packages/mathlib/Mathlib/MeasureTheory/Measure/Prokhorov.lean#L179) and closedness of each coordinate expectation constraint, one distribution satisfies all these inequalities. The measurable supremum \(\sup_k y_k\) is bounded below by the first continuous coordinate. Its expectation is at least \(Mr-\tau C_2\). Some record reaches at least that value, since a strictly positive measurable gap everywhere would have positive integral. Choose a realizing family \(P\) for that record. Every \(y_k(P)\le\sum_v w_v q_v(P_v)\) by the individual sector bounds, proving the desired claim. This avoids assuming continuity or attainment of maximal thermal pressure and never averages the plane prices as algebraic objects.

## Scaling and translation on the plane

**Status.** Written calculations, checked against the indicated source statements. No new Lean replay. In the pinned ERH tree the only direct import and use of [Price.Scale](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Scale.lean#L3) I found is [Price.Tangent](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Tangent.lean#L6), specifically the finite-scale step of [tangent_sum](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Tangent.lean#L144) at lines 159–160. There the dilation and reciprocal are both strictly positive.

**Signed similarities.** For any finite \(S\) in the plane, real \(a\), orthogonal \(R\), translation \(z\),
\[
 \mathrm{Flat.width}(z+aRS)=|a|\,\mathrm{Flat.width}(S).
\]
The empty set is immediate. For a nonempty set the expected support formula adds the mean of a linear functional, zero under the centered Gaussian. Absorb the sign of \(a\) into the orthogonal map and change variables in the Gaussian integral as in [width_triangle](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Flat/Geometry.lean#L100), or use [flat_flip](../orb-arithmetic27/SectorPrice.lean#L28) with the angular formula. At zero scale the image is a singleton. An isometry can also pull back the plane price and its sample as in [mirror](../orb-arithmetic27/SectorPrice.lean#L37). Width invariance alone does not identify the pulled-back price with the original price. For a raw tensor, translating **all** sites costs exactly zero by [val_translation](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Convex.lean#L65). At zero scale the raw thermal price is the log magnitude of a largest entry by [val_atom](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Basic.lean#L196). A cold nonzero tensor has value zero there. Centering a moved view adds a fresh full-label site at the origin. Translating only the other sites by \(z\) can therefore change the centered price by as much as \(\|z\|\log|E|\), attained for the full copy moved from zero. This is also an upper bound by moving just the center after translating back.

**Exact domain of soft scaling.** Write \(a\odot c=\mathrm{scaleBot}(a,c)\), preserving \(\bot\) even at \(a=0\). The identity
\[
 a\odot\mathrm{soft}_w(c)=\mathrm{soft}_{aw}(a\odot c)
\]
holds whenever \(a\ge0\) or \(w\ne0\). For \(a=0\), both sides are bottom exactly when all terms are bottom by [soft_eq_bot](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Soft.lean#L162) and are zero otherwise. This covers an empty family. For \(aw\ne0\) the source algebra works with either sign. If \(a<0,\ w=0\), both sides agree precisely when the finite terms have at most one distinct value. The test \(a=-1,\ c=(0,1)\) gives \(-1\) versus \(0\). A negative algebraic width has no geometric interpretation here. A negative temperature would violate the absolute-value rule at a rational prime and its complement, since \(|p|_v^a>1\) whereas \(|1|_v^a=|p-1|_v^a=1\).

### A stronger form of sample domination

For a fixed nonzero tensor over \(A\), write \(P(f)\) and \(H(f)\) for the real prices as its sites vary by a placement \(f\). The uniform unit-ball inequality of a thermal sample is equivalent to the directional inequalities
\[
 -H(g-f)\ \le\ P(f)-P(g)\ \le\ H(f-g)
\]
for all tensors and placements. Divide by a coefficient of maximum absolute value. This preserves both price differences and permits \(P\le H\) at every placement. With \(u=f-g\), [joint convexity](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Joint/Convex.lean#L21) and cold homogeneity give for \(R\ge1\)
\[
 R(P(f)-P(g))\le P(g+Ru)-P(g)\le H(g)+RH(u)-P(g).
\]
Take \(R\to\infty\) and interchange \(f,g\). Conversely, take \(g=0\) and use the collapsed value. This allows any known cold bound on the displacement layout, including its lower rank or repeated coordinates, to control thermal changes. If \(H(g)=H(f)+H(g-f)\), the defect at \(g\) dominates that at \(f\). Thus the one-query argument for repeated temperatures works across whole faces of linearity of the cold price. For instance a common \(g\) pays for every \(f_j/t_j\) with \(H(g)=H(f_j/t_j)+H(g-f_j/t_j)\), using the same samples scaled by \(t_j\).

A direct bound using only [move](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Movement.lean#L146) minimizes \(\sum_i\|f_i-g_i-z\|\log r_i\) over \(z\), with \(r_i\) the leg cardinalities or the flattening ranks by the row compression argument above. For shared labels at three displaced sites \(u_i\), the cold bound is even sharper, namely \(\mathrm{perim3}(u_1,u_2,u_3)\log r\) for \(r\) labels and raw placements. With an equilateral unit triangle this gives \(3\log r/2\) compared with \(\sqrt3\log r\) for the optimized movement bound. The latter minimum follows by averaging the three rotations of any candidate center and using convexity. Include the zero displacement of any fixed center among the sites when applying this to a centered price.

### Reading a whole matrix valuation profile at one temperature

Use the two-site matrix notation above, with \(r>0\) and width \(w>0\). Let \(m_e\) count the elementary divisor exponents equal to \(e\). For any integer \(B>r\) take \(t=w\log B/h_v\). Then
\[
 \exp(P_v^{(t)}/w)=\sum_{e\ge0}m_eB^{-e}.
\]
Its integer part is exactly the residue rank and the successive base-\(B\) digits are all the remaining multiplicities. The expansion is finite. For a robust version choose \(B>2r+1\) and an observation of this exponential with absolute error less than \((1/2-r/B)B^{-k}\). Multiplying by \(B^k\) and rounding recovers all counts through \(k\), as the tail contributes at most \(r/B\). These are conditional identities for an observed real price, with no assertion that a receiver observes a price for free.

For a repeated-temperature diagnostic let \(e_*=\min e_{v,j}\), \(m_*=m_{e_*}\), \(\bar e=r^{-1}\sum e_{v,j}\), \(b=t h_v/w\). Then
\[
 0\le P_v^{(t)}+t h_v e_*-w\log m_*
 \le w\log\!\left(1+\frac{r-m_*}{m_*}e^{-b}\right),
 \qquad
 0\le h_v\bar e-\frac{H-P_v^{(t)}}t
 \le\frac{t h_v^2(\max e_{v,j}-e_*)^2}{8w}.
\]
The first follows by separating minimal exponents. For the second differentiate \(\log(r^{-1}\sum_j e^{-b e_{v,j}})\) twice. Its second derivative is the variance under the tilted probabilities, bounded by one quarter of the squared range by centering at the midpoint. Integrate twice from zero. The high-temperature comparison recovers the residue when \(e_*=0\). When all entries vanish modulo the prime, the leading factor instead describes the first nonzero layer after dividing out the common valuation.

## A triangle discount for the actual carry

The following is a written extension of the budget calculation. Its key point is a lower price for an extra independent label even when copies are encoded differently depending on the original data. This works at finite lane count.

### An independent label in varying alphabets

Let \(E,U\) be finite nonempty sets, \(V\) a view on \(E\) and \(p\) any plane price. At each of finitely many sites \(z_i\), put a label \(a_i(e,u)\) on \(E\times U\) such that \(u\mapsto a_i(e,u)\) is injective for every fixed \(e\). Let \(W\) consist of these copies together with \(V\) pulled back along the first projection. Then
\[
 p.\mathrm{center}(W)\ \ge\
 p.\mathrm{center}(V)+\mathrm{Flat.width}\big(\{0\}\cup\{z_i\}\big)\log|U|.
\]
In particular, the alphabets for different \(e\) can overlap arbitrarily. A common additive quotient of the alphabets is unnecessary.

**Proof.** For \(0<t<1\) enlarge \(V\) to \(V_t\) by copying the full base label \(e\) at the \(tz_i\). Let \(F_t(a)\) be the centered price with this fixed \(V_t\) and the encoded labels placed at \(az_i\). By [convexOn_center](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Convexity.lean#L148) this is convex in \(a\). One may use a disjoint union of the base sites and the copy indices as the abstract site type. At \(a=0\) the copies add nothing and \(F_t(0)=p.\mathrm{center}(V_t)\) by [surjective pullback](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/CenteredPrice.lean#L89). At \(a=t\), the pair of labels at each moved site determines \(e,u\). The view therefore agrees with the product of \(V_t\) and independent full copies of \(u\) there. By [center_prod](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/CenteredPrice.lean#L105) and [center_copies_width](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Reveal.lean#L28),
\[
 F_t(t)=F_t(0)+t\,\mathrm{Flat.width}(\{0\}\cup\{z_i\})\log|U|.
\]
The secant inequality yields the claimed lower bound for \(F_t(1)\). The extra copies at \(tz_i\) cost at most \(t\sum_i\|z_i\|\log|E|\), so send \(t\downarrow0\). The proof is related to the [shrink argument](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/MaskConvexity.lean#L161) for masks. Here it applies to arbitrary injective conditional encodings. If one site always carries the unchanged label \(u\), only the other sites need the small copies of \(e\).

### Two changes to the half construction

1. At [budget_realize](BudgetEnd.lean#L94) and [Pair.finish](../orb-arithmetic27/ChannelFinish.lean#L53), a copy on the axis can move to \(A=\theta\,\mathrm{axis}\) for any \(\theta>3/4\). For every \(P.s=1\), [coord_smul](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Momentum.lean#L76) gives \(P.\mathrm{coord}(A)=\theta\), enough for [Available.pass](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/CoreTest.lean#L72). The copy now costs \(\theta\) times the previous alphabet charge. At \(\theta=3/4\) the strict test fails.

2. Improve the **half carry** more. Keep the explicit [Channel.frame](../orb-arithmetic27/ChannelFrame.lean#L28) and set \(B=2\,\mathrm{axis}-a(L)=(-2,4L)\), its singleton tip with index 1. When no anchor has coordinate above \(3/4\), [placement](../orb-arithmetic27/ChannelFrame.lean#L186) gives \(P.\mathrm{coord}(B)>3/4\). The alternatives of the original tag proof remain available. The general Frame interface by itself does not record \(B_0<0\), so retain that extra property of this explicit frame.

Use [the carry decomposition](../orb-arithmetic27/OrbThinCarry.lean#L37) on the extended residue-read label space \(E\) of BudgetEnd. Let \(c:E\to D^n\), with \(D=\mathrm{WidthBox}\ K\ h\) and \(h=p.\mathrm{slack}+\mathrm{carryOverhead}(Q)\). Take any nonempty finite \(U\subset\mathcal O_K\) and append an independent \(u\in U^n\). Put \(c(e)-u\) at \(A\) and \(u\) at \(B\). The original base, low labels, observations and projection pull back from \(E\). If an anchor passes, use the old branch. Otherwise both new copies pass. The two integral signals \(\beta_N(c_i-u_i)\) and \(\beta_Nu_i\) are each available at their respective sites. Their sum is the exact required correction by [Pass.add](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/SpectralAlgebra.lean#L67). There is no inference that a nonlinear function of several passed signals passes. The base projection stays onto and [Good.project_of_mem](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/TagTest.lean#L59) transports the original tests.

The input charge increases by at most \(n(\theta\log|D-U|+\|B\|\log|U|)\). For **each** output context in [the comparison](BudgetEnd.lean#L118) the preceding independent-label lemma, with the old read and that context taken as the base, gives an increase of at least \(n\,\mathrm{perim3}(0,A,B)\log|U|\). The same extended sample works for all reports. Hence the net carry charge per lane is at most
\[
 \theta\log|D-U|-\gamma\log|U|,\qquad
 \gamma=\frac{\theta+\|A-B\|-\|B\|}{2}>\frac{\theta}{2}.
\]
The strict inequality follows from \(B_0<0\). The term proportional to the long tip length cancels. This argument uses the half-frame branch. For the final correction packet the original tag comparison needs availability for every direction, so retain the single copy at \(A\).

Two useful choices are \(U=\{0\}\) and \(U=D\). Write \(d=[K:\mathbb Q]\). The box satisfies \(|D-D|\le4^d|D|\). Partition \(D-D\) by the \(4^d\) residue classes modulo \(4\mathcal O_K\), using the same [ideal norm count](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Box.lean#L69) as the box lemma. In each occupied class choose \(x_0\). The map \(x\mapsto (x-x_0)/4\) is injective into \(D\) by the bound at every infinite place. Thus the half charge is at most
\[
 \theta\,\min\big(\log |D|,\ \tfrac12\log|D|+d\log 4\big).
\]

### Size of the permanent saving

Keep the witnesses selected by [budget_inputs](BudgetSeeds.lean#L168), including the inequality of [fixed_loss](../orb-arithmetic27/OrbFixedWidth.lean#L29). At \(k=1,\ A_{\rm seed}\ge1\), [pulseWidth](../orb-arithmetic27/OrbPulse.lean#L37) and \(\log 2\ge1/2\) give \(M\ge Q.C+16q+\log2-Q.c\ge Q.C+15q\), since \(Q.c=(\log q)/d\le q\). Hence \(h\ge Q.C+15q\). The representatives [Q.rep](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Defs.lean#L51) at depth \(\lfloor(h-Q.C)/Q.c\rfloor\) inject into \(D\), giving \(\log|D|\ge d(h-Q.C-Q.c)\ge14dq\). This uses the selected width witnesses. Abstract supply with arbitrary nonnegative slack does not by itself assert that lower bound.

Let \(f_1,f_2\) denote the actual two box log cardinalities, \(p_0=\log|\mathrm{Packet}(Q)|\), and \(A_0\) the sum of the two surviving precision terms in [durable](BudgetEnd.lean#L36). For the open threshold in [ByBudget.receiver](BudgetReceiver.lean#L66), choose \(\theta\downarrow3/4\) using any strict margin. The proposed permanent allowance is
\[
 L_* = A_0 + \tfrac38(f_1+f_2)+\tfrac32d\log4+\tfrac34p_0 .
\]
Compared with [newLoss](BudgetLabels.lean#L53), the extra saving is at least \(\tfrac58(f_1+f_2)-\tfrac32d\log4+\tfrac14p_0>17dq\) for \(q\ge10^6\). The [first positive-slot threshold](OrbCharge.lean#L101) therefore falls by at least \(\lfloor1700dq/\log q\rfloor\) slots relative to that specific certificate. This calculation compares witnesses retained from the existing derivation. No such quantitative promise is inferred from an arbitrary existential loss bound.

### Frame error at finite scales

For the current \(a=(4,-4L), b=(-1/L,1/L^2)\), the triangle formula gives \(2\,\mathrm{width}(C)=\|a\|+\|b\|+\|a-b\|\) for \(C=\mathrm{hull}\{0,a,b\}\). The reflected union's hull contains the triangle \(0,a,\mathrm{reflY}(a)\) of width \(\|a\|+4L\). Therefore at \(L\ge1\)
\[
 \mathrm{overlap}\le\|b\|+\|a-b\|-4L
 \le 3/L+2/L^2+5/(8L^3).
\]
Use \(\sqrt{y^2+x^2}\le y+x^2/(2y)\) twice. The leading \(3/L\) is sharp for these anchors. By the [angular formula](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Geometry/Width.lean#L24) overlap is the integral of the smaller of the two supports. It dominates the sum of the minima for the mirrored \(a\) segments and the mirrored \(b\) segments since these minima can be positive only on opposite horizontal half-planes. The resulting lower bound is \(\|a\|-4L+\|b\|-L^{-2}=3/L+O(L^{-2})\).

For any chosen positive target \(\delta(s)\), it is simpler to take \(L\) at least the [existing lower bounds](../orb-arithmetic27/ChannelFrame.lean#L132) and \(8m\log q/\delta(s)\). The proof of [wide](../orb-arithmetic27/ChannelFrame.lean#L134) retains an integral deficit at most \(8/L\), as does the original overlap estimate. Thus both initial half debits and the overlap debit can each be replaced by \(\delta(s)\) in [budget_start](BudgetWalk.lean#L145) and [overlap_fine](BudgetLabels.lean#L81). The order of choice is legitimate because [repriced_labels](BudgetLabels.lean#L138) chooses the frame after the scale and before the eventual lane count. The separate \(4\,\mathrm{penalty}/N\) terms are unaffected.

## Finite carry improvement using the existing additive read

This section is a written proof and a source audit. I have not run a Lean check of the new statements. The letters \(H,J\) denote the two cold prices, \(d=[K:\mathbb Q]\), \(q=Q.q\), \(c=Q.c=(\log q)/d\) and \(C=Q.C\). The separate natural parameter named C in [budget_realize](BudgetEnd.lean#L52) still satisfies its original assumptions.

### Direct geometry with a strict threshold

Retain a point \(B\) such that \(r.\mathrm{shares}(1)=\{B\}\) and \(B_0<0\). The [explicit frame](../orb-arithmetic27/ChannelFrame.lean#L28) in [narrow_frame](../orb-arithmetic27/ChannelFrame.lean#L255) supplies \(B=(-2,4L)\). Return this extra existential with the frame, or instantiate an auxiliary lemma at the explicit frame while picking \(L\). The general [Half.Frame](../orb-arithmetic27/WingFrame.lean#L25) interface can stay unchanged.

Let \(T=(3/4)\,\mathrm{axis}\), \(b=\|B\|\), \(t=-\langle T,B\rangle/b^2>0\), and \(A=T+tB\). Then
\[
 \langle A,B\rangle=0,\quad a^2:=\|A\|^2=9/16-t^2b^2<9/16,\quad
 \|A-B\|^2=a^2+b^2 .
\]
For every momentum in the first branch of Frame.placement, keep the direct anchor proof. In the second branch \(P=\mathrm{of}(x)\), \(x_0=1\), and the singleton forces \(\langle B,x\rangle>3/4\). Hence \(\langle A,x\rangle=3/4+t\langle B,x\rangle>3/4\) as required. This is ordinary real arithmetic even though the original momentum coordinates take extended-real values. The proof needs no division into additional angular sectors. For the explicit frame, \(t=(3/2)/(4+16L^2)\), \(A\ne0\). The [local norm calculations and triangle proof](../orb-arithmetic27/ChannelFrame.lean#L201) use plane_norm_sq, sq_le_sq₀, dist_eq_norm and Flat.Cap.width_triangle.

Writing \(w=(a+b+\|A-B\|)/2\), we get \(w-b\ge a/2\). The charge for a pair of alphabet costs \(F\ge G\ge0\) consequently satisfies
\[
 a F+bG-wG\le a(F-G/2)\le \tfrac34(F-G/2).
\]
For the separate [final packet](../orb-arithmetic27/ChannelFinish.lean#L53), keep the ordinary axis copy or use \(\theta\,\mathrm{axis}\) with \(\theta>3/4\). That packet needs the test in all directions. For a transient bound one may take \(\theta=3/4+1/s.N\) and add the packet log cardinality divided by \(s.N\) to the temporary debit. For the half carry alone even a single copy at the above \(A\) gives the exact \(3/4\) coefficient at finite scale.

### Reuse of maskCost_nonneg for the full two-site calculation

On the original three-part extended set \(E\) of [exists_carry](../orb-arithmetic27/OrbThinCarry.lean#L37) write \(c_i(e)\) for the integral carry in \(D_h=\mathrm{WidthBox}(K,h)\), where \(h=M+\mathrm{carryOverhead}(Q)\). Let \(V_0\) be the old view including the three-part read, before copying the carry. Pick any \(k\ge0\) with \(kc+C\le h\). Set
\[
 G=(\mathbb Z/q^k)^n,\qquad x(e)_i=Q.\mathrm{red}_k(c_i(e)),\qquad f=(\{A\},\{B\}).
\]
Take the new sample space [Shares (Fin 2) x](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Shares.lean#L19). This is finite, nonempty, and projects onto \(E\). Write \(\pi\) for its base map and \(u(z)=z.\mathrm{part}(1)\). By [width_rep](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Basic.lean#L32) and [WidthLE.sub_same](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Width.lean#L114) the vector
\[
 v_i(z)=c_i(\pi z)-Q.\mathrm{rep}_k(u_i(z))
\]
belongs to \(D_{h+\log2}^n\). Define the view
\[
 \widetilde V=V_0.\mathrm{comap}(\pi)\vee
 \mathrm{copy}(0,\mathrm{part})\vee\mathrm{copy}(A,v)\vee\mathrm{copy}(B,u).
\]
At \(A\) reduction of \(v\) gives part zero by the two-term sum_part and red_rep. At \(B\) we have part one directly. Thus [rel_read](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Read.lean#L50) shows that \(\widetilde V\) dominates \(V_0.\mathrm{read}(x,f)\). In the tag proof, split the old carry term into \(\beta_{s.N}v_i+\beta_{s.N}Q.\mathrm{rep}_k(u_i)\). Both pass by availability at their respective sites, and their sum is the original integral term exactly. There is no extra modular correction. Transport the original digit tags and lows by the composed projection, retaining the same number of lows and their charge via charge_comap.

For **every** context in the [output comparison](BudgetEnd.lean#L118), use the old three-share read including lows and that context as \(W\). The new output dominates \(W.\mathrm{read}(x,f)\) by the same relation proof. Apply [ColdPrice.maskCost_nonneg](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/MaskConvexity.lean#L206). This increases \(J.\mathrm{center}\) by at least \(J.\mathrm{baseline}(G,f)\). Pull [the baseline view](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Read.lean#L114) back along
\(g\mapsto\langle (),(-g,g),-g+g=0\rangle\).
Both sites then determine \(g\). By [center_comap_le](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/CenteredPrice.lean#L82), monotonicity, [center_copies_width](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Reveal.lean#L28) and the triangle identity, this baseline is at least \(w\log|G|=wnk\log q\). The sign and order of the comparison matter. One is charging the input by an upper bound and crediting the output by a lower bound.

The input increase is at most \(n(a\log|D_{h+\log2}|+bk\log q)\) by center_sup_le and center_copy_le, since the origin copy has zero cost. The representatives inject into \(D_h\), so the preceding \(F\ge G\) condition holds for the two log cardinalities. By [log_card_widthBox_le](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Box.lean#L95), one may replace the old fee per lane by
\[
 \min\left\{\tfrac34\log|D_h|,\;
 \tfrac34\left(\log|D_{h+\log2}|-\tfrac12 k\log q\right)\right\}
 \le \tfrac34\left(d(h+\log6)-\tfrac12 k\log q\right).
\]
The minimum uses the one-copy alternative. The second construction works even at \(k=0\), where that alternative can be more economical. No estimate is divided by the number of lanes.

The modified realization needs just the extra tip witness, a scalar fee in durable and budget_payout, and the above two-site view and tag proof after budget_steps. The frame is chosen once per eligible scale before the lower bound on \(n\). The seed depth depends on \(M,Q\). All choices precede the output context. The hypotheses on digit supplies, widths, lows, \(s,n\), label nonemptiness and the result type remain as in budget_realize. The new two-site argument uses the two cold prices, with no extra product formula or reduction assumption. Later simultaneous lower results retain their own assumptions.

### Quantitative comparison using the same witnesses

Take \(k=\lfloor(h-C)/c\rfloor\), so \(k\log q\ge d(h-C-c)\). Compared with the old fee \(F_h=\log|D_h|\), which is itself at least \(k\log q\), the saving per half is at least
\[
 d\left[\tfrac58h-\tfrac{11}{8}(C+c)-\tfrac34\log6\right].
\]
The [original carry overhead](../grand-rh-publish/verification/cylinder-channels/comparison/axis/collision/radix/source/AxisLedger.lean#L159) uses [allowance](../grand-rh-publish/verification/cylinder-channels/comparison/axis/collision/radix/source/AxisRadix.lean#L64), so \(h\ge M+2C+\log6\). For the witnesses of [budget_inputs](BudgetSeeds.lean#L168), evaluating [fixed_loss](../orb-arithmetic27/OrbFixedWidth.lean#L29) at gap one gives \(M\ge C+q(4\log(1+A_{\rm seed}))^4+\log2-c\). Substitution gives the lower bound
\[
 d\left[\tfrac12 C+\tfrac58 q(4\log(1+A_{\rm seed}))^4-2c+\tfrac18\log(32/6)\right].
\]
Even \(A_{\rm seed}\ge1\) yields a saving greater than \(34dq\) per half, since [Real.log_two_gt_d9](../../L37/stable/.lake/packages/mathlib/Mathlib/Analysis/Complex/ExponentialBounds.lean#L85) implies \((4\log2)^4>59\), and \(c\le q\). Across the two halves this saves more than \(68dq\) over [newLoss](BudgetLabels.lean#L53) with no packet change.

For the specific [raw seed](BudgetSeeds.lean#L46), \(A_{\rm seed}\ge\exp q\). The [localization construction](BudgetSeeds.lean#L108) retains that same value. Preserving this conjunct explicitly through supply gives a total saving greater than \(d(320q^5-4q)>319dq^5\) for \(q\ge10^6\). Since the new allowance is nonnegative, [the first usable slot count](OrbCharge.lean#L101) drops by at least \(\lfloor31900dq^5/\log q\rfloor\). The simpler one-copy version alone saves more than \(127dq^5\), using \(F_h\ge d(256q^5-2q)\). These compare the specific old and new charges at the same witnesses. Reoptimizing the seed and its slack is a separate calculation. Neither the raw existential BudgetSeeds nor an arbitrary BudgetSupply promises the larger number.

### Why the leading three eighths persists in this strategy

Assume both sites must pass in all non-anchor real directions and that the full alphabets \(D_h-U\) and \(U\) are charged separately, with only the independent-seed triangle credited. Since \(|D_h-U|\ge\max(|D_h|,|U|)\) and \(0\le w-b\le a\), the resulting charge is at least \((a+b-w)\log|D_h|\). The angular formula identifies \(a+b-w\) with the integral of the smaller of the supports of the two segments from zero. On [the sector](../orb-arithmetic27/ChannelFrame.lean#L91) \(L^{-1}\le x_1/x_0\le L,\ x_0>0\), both anchors are nonpositive. Normalizing by \(x_0\) forces both supports to be at least \((3/4)x_0\). The [existing mass argument](../orb-arithmetic27/ChannelFrame.lean#L137) now gives
\[
 a+b-w\ \ge\ \tfrac34\,\mathrm{Spread.mass}(1/L,L)\ \ge\ \tfrac38-6/L.
\]
This is a restriction on that particular full-alphabet accounting. It leaves open improvements from correlated input prices, realized support, or additional output information. The \(3/8\) coefficient is attainable to lower-order additive terms as \(h,L\) grow.

### Sharper small-box loss along the arbitrary-seed proof

The earlier secant argument permits \(U=D_h\). For the retained witnesses, the previous factor \(4^d\) on \(|D_h-D_h|/|D_h|\) can be reduced to \((2+1/(q+1))^d\) by discrete comparison. Here is the argument independent of any lattice-volume asymptotics.

Let \(D(R)\) be the integral elements with all archimedean absolute values at most \(R\). Put \(R=e^h\) and \(\rho=2e^{2C}\). Every positive integer \(m\) prime to \(q\) admits representatives for \(\mathcal O_K/m\) inside \(D(m\rho)\). Start with any finite representative list \(x\). Choose \(j\) sufficiently large for this list. For each \(x\) put \(z=Q.\mathrm{rep}_j(-Q.\mathrm{red}_j(x)/m)\), using the unit \(m\) modulo \(q^j\). The element \(y=(x+mz)/\beta_j\) is integral by red_eq_zero, and
\[
 \|y\|_\infty\le\|x\|_\infty e^{C-jc}+m e^{2C}\le m\rho
\]
by width_rep and [β_lower](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Basic.lean#L45). Distinct \(x\) modulo \(m\) force distinct \(y\) there because \(\beta_jy\equiv x\). This gives all \(m^d\) representatives.

If \(n,m\) are prime to \(q\) and \(n(2R+\rho)\le m(R-\rho)\), then
\[
 n^d|D(2R)|\le |D(n(2R+\rho))|
 \le |D(m(R-\rho))|\le m^d|D(R)|.
\]
For the first map send a representative and \(v\) to their sum after multiplying \(v\) by \(n\). For the last map recover the representative modulo \(m\), subtract it and divide by \(m\). Both maps are injective by reduction. Take \(n=q+1,\ m=2q+3\). The condition becomes \(3q+4\le R/\rho\), true since \(R/\rho\ge3e^M\) and the retained witnesses have \(M\ge15q\). Consequently the fee under the arbitrary-seed proof is at most
\[
 \tfrac38 F_h+\tfrac34 d\log(2+1/(q+1)).
\]
The same proof accepts \(n=q^j+1,\ m=2n+1\) whenever \(j\ge1\), \(3n+1\le R/\rho\), and \(q\ne3\). This route avoids the \(C+c\) additive loss of the digit-group encoding, at the expense of the more general conditional encoding lemma.

## Non-vacuity and the exact range of regular scales

**Evidence.** This section is a source-based mathematical derivation. The existing [Exponent bound](../orb-arithmetic27/RateLength.lean#L40) has its [axiom log](../orb-arithmetic27/RateLength.log#L3). It gives the weak inequality for every single scale. [Envelope.cofinal](../orb-arithmetic27/EnvelopeScale.lean#L64) and its [log](../orb-arithmetic27/EnvelopeScale.log#L2) give one parameter choice for each prime, including 2. The exact classification and transport below have not been checked in Lean in this review.

### Exact criterion

For any natural \(q\) and any [ScaleParams](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean#L56) \(P\), write \(J=P.J\ge100000,\ c=P.c>0\). Then
\[
 \mathrm{Nonempty}(\mathrm{Scale}\ q\ P)
 \quad\Longleftrightarrow\quad(\mathrm{Scale.large}\ q\ P).\mathrm{NeBot}
 \quad\Longleftrightarrow\quad q>1\ \land\ c^2J<2 .
\]
Primality is only needed for some of the stronger sampling constructions. No Frobenius estimate or prime excess is involved.

More precisely, fix \(b\ge2\) and \(m=b^J\). Suppose \(m=q^u\) with \(q>1\). Regular data at those integers with precisely \(r\) component intervals of \(H\) exist exactly when
\[
 q\le b^2,\qquad cJ\log b\le r\le (2/c)\log b,\qquad r\in\mathbb N.
\]
For \(b=q^n,\ n\ge1\), the first restriction always holds. Thus the exact finite test there is \(c\lceil cJ\log b\rceil\le2\log b\).

**Necessity.** The scale conditions force \(m>1\) and \(u>0\), so \(q>1\). The argument of [length_upper](../orb-arithmetic27/RateLength.lean#L27), applied to the fundamental band \(L\), gives \(\log q=L.\mathrm{logLength}\le2\log b\). For \(H\), [RegularH](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean#L45) and the same argument give
\[
 c^2\log m\le cr\le H.\mathrm{logLength}\le2\log b .
\]
The card upper bound \(r\le (\log m)/c\) is automatic from the displayed finite test, since \(J\ge2\).

**Sufficiency.** Use the [single fundamental interval](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/BandOps.lean#L36) \([1/b,q/b]\), contained in \([1/b,b]\). Obtain the trimmed core from [Varying.regular](../orb-arithmetic27/ArcRegular.lean#L57) and its [log](../orb-arithmetic27/ArcRegular.log#L1). For \(b=q^n\), the existing choice \([1,q]\) also works. Use [Sampling.partition](../orb-arithmetic27/WidthPartition.lean#L17) and its [log](../orb-arithmetic27/WidthPartition.log#L1) with start \(-\log b\), width \(2\log b/r\) and count \(r\). The finite test implies \(r>0\) and width at least \(c\). Its carrier is all of \([1/b,b]\). Touching endpoints are permitted by the band definition. This proves the finite criterion with the stronger full-carrier conclusion.

### Why the boundary is empty

Equality \(c^2J=2\) forces equality throughout the length chain, so \(r=c\log m\). Avoid square roots or division in the transcendence step by observing
\[
 (\log(m^2))^2=4(\log m)^2=2Jr^2 .
\]
This is an integer. In the pinned Mathlib use [Complex.transcendental_log](../../L37/stable/.lake/packages/mathlib/Mathlib/NumberTheory/Transcendental/Lindemann/Basic.lean#L241) on the natural cast of \(m^2>1\), with [isAlgebraic_natCast](../../L37/stable/.lake/packages/mathlib/Mathlib/RingTheory/Algebraic/Basic.lean#L153) and nonzero log from Real.log_pos and [Complex.natCast_log](../../L37/stable/.lake/packages/mathlib/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L79). Then [Transcendental.pow](../../L37/stable/.lake/packages/mathlib/Mathlib/RingTheory/Algebraic/Basic.lean#L381) at exponent two contradicts the natural-cast equality. It is convenient to isolate this as a lemma that for naturals \(a>1\) and \(N\), \((\log a)^2\ne N\). The only transcendence import is needed for ruling out equality.

### Cofinality and explicit choices

For \(c^2J<2\) put \(b=q^n,\ m=b^J,\ u=nJ\). Every integer
\[
 n\ge \max\left(1,\ \left\lceil c/((2-c^2J)\log q)\right\rceil\right)
\]
works with \(r=\lceil cJ\log b\rceil\). Indeed \(cr\le c^2J\log b+c\le2\log b\). The same construction works for every integer in the entire finite range of \(r\). The number of choices grows as \(((2/c)-cJ)n\log q+O(1)\). The [filter](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean#L81) is the pullback of atTop under \(b\), so the proof in Envelope.cofinal applies directly. Conversely a nontrivial filter yields a scale by Eventually.exists on True.

There is also a route from a single scale to cofinality that avoids transcendence and ceilings entirely. Given its \(b,m,u,r\), use \(b^k,m^k,ku,kr\) for every \(k\ge1\). The finite inequalities scale exactly, and the new partition has the fixed logarithmic cell width \(2\log b/r\). For large \(k\) the simple band \([1,q]\) suffices. This proves Nonempty implies NeBot independently of the endpoint exclusion.

For prime \(q\), [Peak.attain](../orb-arithmetic27/WidthImage.lean#L31) with its [log](../orb-arithmetic27/WidthImage.log#L2) preserves \(b,m,H\) while producing \(L.\mathrm{card}\le m^3\) and saturation on the small phase window. Hence [Peak.Testable](../orb-arithmetic27/WidthCofinal.lean#L19) is available at every sufficiently large power for every admissible fixed parameter. Already [Peak.example_scale and cofinal](../orb-arithmetic27/WidthCofinal.lean#L22) with [their log](../orb-arithmetic27/WidthCofinal.log#L1) give that conclusion at every positive power for \(c=1/(J\log q)\) and \(\log q\ge1\). In contrast, Envelope.cofinal takes \(c=1/(J\log(q^2))\) and gives all positive even powers. Saturation refers only to the local sampling window. It does not supply the required lower bound throughout \(H\).

### A uniform receiver threshold over all c at fixed J

The stronger transport uses only [Horizon.PriceTest](../orb-arithmetic27/HorizonChosen.lean#L29), [Admissible](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Gain.lean#L52) and [TagTest](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/TagTest.lean#L18). For fixed field, digit data, \(C,E,T\), the predicate PriceTest is unchanged when \(b,m,\mathrm{core}\) stay fixed and only \(P,H\) and their regularity proofs change. In fact it transports to a smaller target core as long as \(b,m\) remain fixed. LowOK and the width bound use only \(b,m\). For the tag assertion, rebuild a target test as a source test using its toCoreTest, q_ne, l, and core inclusion applied to mem. The Good hypotheses then agree definitionally. In Lean, constructing the source scale from the target with \(b,m,\mathrm{core}\) copied literally avoids heterogeneous casts through SpectralAlgebra.

Fix \(J\), and first apply [ByEnvelope.simultaneous_sharp](EnvelopeReceiver.lean#L117) with its [log](EnvelopeReceiver.log#L2) at the single parameter \(c_0=1/J\). For any \(b\ge2\) use \(r=\lceil\log b\rceil\), which satisfies \(r\le\log b+1\le3\log b\le2J\log b\). The full partition above therefore works at \(c_0\) for every such \(b\). Given any target scale with the same \(J\), retain its \(b,m,u,L,\mathrm{core}\), regL and powers, and use this canonical \(H_0\) to form a source scale. Unfold Scale.large and eventually_comap in the simultaneous theorem. The resulting bound on \(b\) applies to this new scale and is independent of the target \(c\). Transport both tests back with the very same witnesses. Thus for fixed \(K,Q\) satisfying the receiver hypotheses and fixed \(J\), a common \(C\), both slot counts, positive margin and lower cutoff on \(b\) work simultaneously for all positive \(c\) and all actual regular scales at that \(J\). Likewise [receiver_sharp](EnvelopeReceiver.lean#L102) gives uniform permanent losses, with a cutoff allowed to depend on a prescribed slot count and strict margin.

This also applies when \(c\) varies with \(b\) up to the finite feasibility threshold. For example, at \(b=q^n\) set \(r=\lfloor\sqrt{2J}\log b\rfloor\), positive already for \(b\ge2\), and \(c_b=r/(J\log b)\). Then \(c_bJ\log b=r,\ c_b r\le2\log b\) and \(0\le\sqrt{2/J}-c_b<1/(J\log b)\). Actual cofinal full-carrier examples arbitrarily near the parameter boundary therefore support the same pair of receiver price tests. No uniformity in \(J\), existence of a prime excess, or simultaneous use of the same sample for the two separate tests follows from this transport.

## A single physical witness for all three pulse readouts

**Scope.** The statements below are written consequences of the [Channel.actual_loss construction](PulsePayment.lean#L77) and its [axiom log](PulsePayment.log#L4). The existing [ByPulse.simultaneous](PulseReceiver.lean#L49) and its [log](PulseReceiver.log#L1) provide three tests with a common exponent and a positive margin. The following strengthens the witness order. No new Lean build was run.

Use the compatible prices fixed by [price_pair](../orb-arithmetic27/OrbInput.lean#L27) as in [ByPulse.receiver](PulseReceiver.lean#L31). Let \(M,V,L\) denote the permanent charges in descending order and \(m,v,\ell\) the three first slot counts. Here \(m\) is a slot count. Write \(m_0=s.m\) for the arithmetic shift, \(a=\log q/100\), \(D_s=L+\mathrm{remainder}(s)\), and \(Z_k=\mathrm{tops}(Q,m_0,k,y)\). For the **same** sample, denote [jointGain](../orb-arithmetic27/OrbJoint.lean#L23) of \(Z_k\) by \(g_k\).

### Use the shortest sample and actually read every longer prefix

Take the last Allows supplied by actual_loss and use [Labels](../orb-arithmetic27/ChannelLabel.lean#L51) at \(\ell\) with identity code on \((\mathbb Z/q^\ell)^n\), exactly as in [certificate](EnvelopeReceiver.lean#L36). Keep the eventual lane quantifier instead of choosing one \(n\) immediately. For every sufficiently late regular scale and every sufficiently large \(n\) there is one admissible sample, with one field extension, pair of prices, low family, view and integral vector, satisfying
\[
 \mathrm{width}(y)\le m_0Q.c+\ell Q.c+Q.C,\quad
 Z_\ell\ \text{onto},\quad
 g_k\ge g_\ell\ge a\ell-D_s\qquad\text{for all } k\ge\ell.
\]
The reason is [Half.high_trunc and Half.more](../orb-arithmetic27/WingRange.lean#L40) with [their log](../orb-arithmetic27/WingRange.log#L1). They apply to the actual arithmetic vector without any fit restriction on the *additional readout*. In particular take \(k=v,m\). All three tests use their own high-digit reports, each determined by \(y\). For every fixed \(T<a\ell-L\), the same witnesses eventually clear \(T\) at all three reports. This also works for an arbitrary family of larger slot counts chosen after the sample. Only the shortest needs to fit the input bound. The positivity of \(a\ell-L\) follows from [fits](OrbCharge.lean#L104).

By [Channel.same](../orb-arithmetic27/ChannelRange.lean#L40) and its [log](../orb-arithmetic27/ChannelRange.log#L1), the report \((Z_\ell,Z_v,Z_m)\) has exactly the same gain as \(Z_m\). The same holds for any nonempty finite list of prefix lengths with its maximum. All length-\(k\) outputs for \(k\ge\ell\) have at least \(q^{n\ell}\) distinct values. This does not assert full range \(q^{nk}\) at the longer lengths, strictly increasing gains, or that each of the three scheduled charges is realized as an equality.

### Use the longest sample for simultaneous full alphabets

If the width may rise to \(m_0Q.c+KQ.c+Q.C\), apply the same smallest-loss Allows at \(K=m\). The [Universal](../orb-arithmetic27/ChannelRange.lean#L63) conclusion follows directly by substituting the identity label, as in the end of ChannelRange.lower. For all \(k\le K\), \(Z_k\) is onto by componentwise [trunc_surjective](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Residue.lean#L61). Composition with this truncation preserves ranges by price_comp. Thus every prescribed report \(f\) on any shorter prefix has
\[
 \frac{\log|\mathrm{range}(f)|}{100n}-D_s
 \ \le\ \mathrm{jointGain}(f\circ Z_k)
 \ \le\ \frac{\log|\mathrm{range}(f)|}{100n}.
\]
The upper bound is [Channel.ceiling](../orb-arithmetic27/ChannelCeiling.lean#L50) with reduction and LowOK. The common sample now has all \(q^{nk}\) outputs and \(ak-D_s\le g_k\le ak\) for every prefix. It pays the height allowance for \(K\). The shorter-prefix height assertions do not follow from this construction alone.

There is also an exact bound on the **total missing gain** of a chain. For \(0\le i\le j\), knowledge of \(Z_i\) and the \(j-i\) remaining digits per lane reconstructs \(Z_j\) by natural quotient and remainder. Use [copy_bound](../orb-arithmetic27/ChannelCeiling.lean#L36) with the earlier final copy already in its base view. Hence on any sample \(0\le g_j-g_i\le a(j-i)\). The deficits \(\delta_k=ak-g_k\) are nondecreasing and lie in \([0,D_s]\) on the full-range sample up to \(K\). For every increasing chain \(k_0,\ldots,k_t\) in this range,
\[
 \sum_{j=1}^t\big(a(k_j-k_{j-1})-(g_{k_j}-g_{k_{j-1}})\big)
 = \delta_{k_t}-\delta_{k_0}\le D_s .
\]
In particular at most \(D_s/(\eta a)\) single-digit increments can fall below \((1-\eta)a\), for \(0<\eta<1\). [Channel.deficit](../orb-arithmetic27/ChannelTight.lean#L48) identifies the change as the difference of final-site losses divided by \(n\). All earlier losses cancel. The same product-alphabet argument allows varying prefix depths \(k_i\le K\) across lanes. The ceiling then becomes \(a\sum_i k_i/n\) and the lower bound loses the same \(D_s\), once. When multiple reports overlap on a lane, use the maximum depth reported on that lane.

### Repetition and simultaneous measurements

* With the original \(n\) lanes, repeating a report \(r\ge1\) times on the identical hidden label changes no equivalence relation at the final site. The gain is exactly unchanged.
* If the **lane vector** is repeated \(r\) times on the same hidden label and the original lows are retained once, the sample is admissible for \(rn\) lanes. The budget and number-of-lows bounds become weaker. The repeated report now has gain \(g_k/r\) because the numerator is unchanged. Repeating the lows literally as well subtracts another \((r-1)\mathrm{charge}(\mathrm{lows})/(rn)\), since their repeated residue copies convey no additional information.
* For \(r\) independent copies take the label set \(E^r\), product view, \(rn\) lanes, and each old low pulled back by its coordinate projection. The [LowOK bounds](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/LowSignal.lean#L95) and charges add. [Good.project_of_mem](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/TagTest.lean#L59) transports each tag proof because the product view contains each pulled-back view. For a tuple of component reports, [rel_withLows](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/LowSignal.lean#L169) identifies the output with the product of the component output views. Apply [center_pi](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/CenteredPrice.lean#L110) twice, following [WidthBoard.together](../orb-arithmetic27/WidthBoard.lean#L55). Total unnormalized gain adds exactly, and gain per lane is the mean of the \(r\) gains. In particular independent repetitions of the same test preserve its normalized gain.

For a report mixing independent inputs arbitrarily, the product calculation alone only handles tuples of separate reports. A fresh Universal construction at \(rn\) lanes does support arbitrary joint maps at once. It need not be the independent product of the original \(n\)-lane experiment.

## A sharper dual estimate for every carry residue class

This is a written lattice argument for the actual box and difference alphabets. It retains the digit prime \(Q\) and its prescribed maps throughout. It complements [OrbPacking](OrbPacking.lean#L30) and its [axiom log](OrbPacking.log#L1). The new injections established by counting may be chosen to reveal the same digit residue, though their formula need not be the affine label in OrbPacking.

Write \(q=Q.q,\ d=[K:\mathbb Q],\ c=Q.c=\log q/d,\ C=Q.C\). Put \(\Lambda_j=\ker Q.\mathrm{red}_j=\beta_j\mathcal O_K\) and \(\rho_j=e^{jc+2C}\), \(\rho=\rho_0\). Use the maximum absolute value over all embeddings, and let \(X(R)\) be the integral points of radius at most \(R\). Let \(D(R)=X(R)-X(R)\). The log-width \(h\) box is \(X(e^h)\). For a coset \(r\) modulo \(\Lambda_j\), write \(X_r(R)=X(R)\cap r\), and similarly for \(D\).

### Representatives for every multiple of the digit ideal

For every positive integer \(m\), **including multiples of \(q\)**, all classes modulo \(m\Lambda_j\) admit representatives of norm at most \(m\rho_j\). Their number is \(m^d q^j\) by [the natural ideal norm](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Box.lean#L69), multiplication by \(m\) and the [surjective reduction and kernel](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Residue.lean#L22).

To prove the bound, start with \(\alpha\in\mathcal O_K\). For each large \(k\), write \(\beta_k\alpha=my+t\) where \(t\) belongs to a fixed finite list of representatives modulo \(m\). Take \(z=Q.\mathrm{rep}_{k+j}(Q.\mathrm{red}_{k+j}(y))\). Then \(y-z=\beta_k v\) for some \(v\in\Lambda_j\), since [the principal ideals](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Defs.lean#L48) satisfy \((\beta_{k+j})=(\beta_k)(\beta_j)\). Thus
\[
 \beta_k(\alpha-mv)=t+mz,\qquad
 \|\alpha-mv\|_\infty\le \|t\|_\infty e^{C-kc}+m e^{jc+2C}.
\]
Use [width_rep and β_lower](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Basic.lean#L32). All sufficiently late representatives belong to the finite box of radius \(m\rho_j+1\). Some one representative occurs infinitely often, giving the exact bound upon taking the limit. Alternatively use \(\rho_j+\varepsilon\) everywhere and send \(\varepsilon\) to zero at the final real inequality. This improves the earlier coprimality-restricted construction in this note.

### Two-sided comparison without digit rounding

For every \(n\ge1\) and \(B>\rho_j\),
\[
 |X(n(B-\rho_j))|\ \le\ n^dq^j|X_r(B)|\ \le\ |X(n(B+\rho_j))|.
\]
The right injection takes \(x\in X_r(B)\) and one of the representatives \(z\) modulo \(n\Lambda_j\) to \(nx+z\). For the left injection take a lift \(r_0\) of \(r\), choose \(z\) representing the class of \(x-nr_0\) modulo \(n\Lambda_j\), and record \(z,(x-z)/n\). The second component belongs to \(X_r(B)\). In both directions equality of the encoded pairs gives equality of the inputs.

Compare this inequality with the one for \(j=0\) at radius \(A>\rho\), with an independent positive multiplier \(m\). For the upper bound use \(n(B+\rho_j)\le m(A-\rho)\) and approximate the limiting ratio from above by \(m/n\). For the lower bound use \(m(A+\rho)\le n(B-\rho_j)\) and approximate from below. This gives
\[
 \left(\frac{B-\rho_j}{A+\rho}\right)^d\ \le\
 \frac{q^j|X_r(B)|}{|X(A)|}\ \le\
 \left(\frac{B+\rho_j}{A-\rho}\right)^d .
\]
For differences, \(X(2A-2\rho)\subseteq D(A)\subseteq X(2A)\). Indeed a representative \(z\) of \(x\bmod2\) has norm at most \(2\rho\), and \(x=(x+z)/2-(z-x)/2\). Therefore, when \(2A>3\rho,\ 2B>2\rho+\rho_j\),
\[
 \left(\frac{2B-2\rho-\rho_j}{2A+\rho}\right)^d\ \le\
 \frac{q^j|D_r(B)|}{|D(A)|}\ \le\
 \left(\frac{2B+\rho_j}{2A-3\rho}\right)^d .
\]
These arguments use cardinalities and congruences alone. No equidistribution estimate is required.

### Actual pulse consequences

Set \(A=e^h,\ B=e^H,\ \Delta=H-h\ge0,\ u=\rho/A\le1/4\). For either \(Y=X,D\), at every digit depth \(jc\le\Delta\) and in **every** residue class, the preceding bounds imply
\[
 \left|\log\!\left(\frac{q^j|Y_r(B)|}{|Y(A)|}\right)-d\Delta\right|\le4du .
\]
Use \(\rho_j/B\le u\), \(\log(1+x)\le x\), and \(-\log(1-x)\le2x\) for \(0\le x\le1/2\). In particular \(j=0\) gives the full-cardinality log ratio to this same accuracy. If \(jc\le\Delta-4u\), every residue class can accommodate an injective copy of the smaller alphabet, simultaneously. If \(jc>\Delta+4u\), even unrestricted packing of \(q^j\) copies is impossible by the whole-alphabet upper bound at depth zero. This is a two-sided estimate at the original fixed radii.

For the concrete smaller pulse box, put \(t=\max(\mathrm{root}(A_{\rm seed}),R)\), with [the same good cutoff](OrbSlope.lean#L24) and [the retained seed](PulsePayment.lean#L30). We have \(4\log t\ge q\), and \(4\log t\le ct\) by goodness. Hence \(t\ge q/c\ge d\). With \(W=q(4\log t)^4\), we have \(W\ge q^5\) and \(W\ge2\log d\). The [charge](OrbSlope.lean#L31) and [carry overhead](../grand-rh-publish/verification/cylinder-channels/comparison/axis/collision/radix/source/AxisRadix.lean#L64) give \(h\ge3C+\log12+W\). Consequently
\[
 4du\ \le\ \tfrac13e^{-q^5/2}.
\]
For the actual intermediate and small permanent losses with the same exponents and packet, the two terms that change are exactly the log cardinalities of the two full carry boxes. Denoting their log-width savings by \(\Delta_1,\Delta_2\) we obtain
\[
 |(V-L)-d(\Delta_1+\Delta_2)|\le\tfrac23e^{-q^5/2}.
\]
The same statement holds after adding the identical transient remainder to both losses. Since both permanent losses are nonnegative, [first](OrbCharge.lean#L101) then gives
\[
 \left|(v-\ell)-100(\Delta_1+\Delta_2)/c\right|
 <1+\frac{200}{3\log q}e^{-q^5/2}.
\]
The final unit is a floor effect. This estimate describes the particular two **scheduled** log fees. It does not give the difference between the actual gains of two samples, and a sparse occupied support need not have this ratio.

## Explicit arithmetic blocks and the end of the high transcript

This and the next section give written refinements of the nested-read argument. The supporting lemmas are linked. I have not built the refinements. Here \(m=s.m\), \(K_0\) denotes the fitted slot count, \(d\) the field degree, \(c=Q.c\), \(C=Q.C\), and \(Z_k\) the true length-\(k\) high tuple.

### A canonical split and its integral lift

Put \(r_b(x)=(Q.\mathrm{red}_b x).\mathrm{val}\) and \(h_{b,j}(x)=\mathrm{high}(Q,b,j,x)\). For any nonnegative \(i,j\) and integral input \(x\), one has the following natural-number equality.
\[
 \mathrm{val}(h_{m,i+j}(x))=
 \mathrm{val}(h_{m,i}(x))+q^i\,\mathrm{val}(h_{m+i,j}(x)).
\]
Indeed the remainder modulo \(q^i\) is given by [high_trunc](../orb-arithmetic27/WingRange.lean#L40) and the quotient by [high_val](../orb-arithmetic27/SectorCarry.lean#L36), Nat.div_div_eq_div_mul and pow_add. Nat.mod_add_div finishes. The inverse on the two finite alphabets takes \(a,b\) to the natural cast of \(a.\mathrm{val}+q^i b.\mathrm{val}\). This is below \(q^{i+j}\) by the two digit bounds. The split is a bijection, including either zero length. No choice of a section is needed. In particular the supplement is itself an actual high reading at the new starting position.

One can choose a set-theoretic section by lifting the least nonnegative representative. For \(i,j>0\), an additive section of \(\mathbb Z/q^{i+j}\to\mathbb Z/q^i\) would have to send 1 to an element killed by \(q^i\), hence divisible by \(q^j\), which cannot reduce to 1. The split of sums is instead controlled by [high_add](../orb-arithmetic27/SectorCarry.lean#L42). If \(b_0\) is the Boolean carry at \(m\), the carry into the second block is exactly
\[
 1_{\{h_{m,i}(x).\mathrm{val}+h_{m,i}(y).\mathrm{val}+b_0\ \ge q^i\}}.
\]
Here the pass bit at \(m\) is independent of the later length by [trunc_red](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Residue.lean#L64). Thus one incoming bit suffices for all the internal boundary carries in a sum of two integral inputs. The incoming bit need not be a function of the high tuple alone. For \(m>0\), pairs of natural inputs \(0,0\) and \(q^m-1,1\) have identical separate high tuples and different carries.

For the integral lift, define
\[
 T_m(x)=x-r_m(x),\qquad D_m(x)=Q.\mathrm{div}_m(T_m(x)).
\]
By [red_eq_zero](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Residue.lean#L25) and [mul_div](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Basic.lean#L102), \(T_m=\beta_m D_m\). The value \(Q.\mathrm{red}_{m+k} T_m(x)\) has representative \(q^m h_{m,k}(x).\mathrm{val}\). Equality of length-\(k\) readings is therefore equivalent to equality of \(Q.\mathrm{red}_k D_m\), by cancellation of \((\beta_m)\) from \((\beta_{m+k})=(\beta_m)(\beta_k)\). This identifies the same finite partition. It need not identify the literal values of the two reported residues, since the chosen generator can differ from the rational lift by a local unit.

### A finite stopping depth, including lengths beyond the fit

Suppose all inputs have norm at each embedding at most \(R=e^{mc+E}\). The sufficient stopping condition
\[
 e^{(m+k)c}>2R+q^m-1
\]
makes equality of high readings at depth \(k\) equivalent to equality of \(T_m\) itself. Indeed the difference of two such tails has norm at most the right side and lies in an ideal of norm \(q^{m+k}\). Apply the principal-norm comparison in [Digit.Box](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Box.lean#L28). A shorter Lean proof uses [eq_of_map_eq](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Box.lean#L48) directly on the two tails under the slightly stronger sufficient condition \(kc>\max(E,(d-1)mc)+\log4\). Every deeper report has then exactly the same gain, by Channel.same. For \(d=1,\ E=K_0c+C\), it suffices that \(k>K_0+(C+\log4)/c\). In degree greater than one this elementary stopping depth can grow with \(m\). The result identifies the tail of the input, and retains the ambiguity from rational integers in the same low-residue interval.

A more restrictive count on all depths is available by projecting away integer translates. Let \(a=\lfloor4R\rfloor+1\). Inputs of norm at most \(R\) in the same class modulo \(\mathbb Z+a\mathcal O_K\) differ by an actual integer. Subtract a representative of that integer class of absolute value at most \(a/2\) from their difference. The remainder is in \(a\mathcal O_K\) with norm at most \(2R+a/2<a\), hence zero. There are \(a^{d-1}\) classes because the image of the rational integers in \(\mathcal O_K/a\mathcal O_K\) has exactly \(a\) elements and the quotient has \(a^d\). Along an integer translate, inputs span at most \(2R\) integer steps and \(T_m\) changes only at carries through \(q^m\). Thus every high tuple on \(n\) lanes has image cardinality at most
\[
 \left[a^{d-1}\big(1+\lceil2R/q^m\rceil\big)\right]^n .
\]
This uses no Galois or price assumption.

There is a stronger, width-based **price** constraint under the existing Galois, algebraic closure, product formula and reduction hypotheses. [Spectrum.uniform_line](../orb-arithmetic27/WidthLinearBudget.lean#L50), its [log](../orb-arithmetic27/WidthLinearBudget.log#L2), [Budget](../orb-arithmetic27/WidthBudget.lean#L36) and [Receiver.joint](../orb-arithmetic27/OrbJoint.lean#L28) give, eventually at a fixed admissibility exponent, \(g(f)\le dE/100+F_K\) simultaneously for all observations determined by the integral vector, when \(E\ge0\). Take the identity direction and precision one in Budget. On a universal witness fitted at \(K_0\) with loss \(D_s\), write \(\lambda=\log q/100\). For every \(\ell\ge K_0\) and \(k\le K_0\),
\[
 0\le g_\ell-g_k\le
 \min\{\lambda(\ell-k),\ \lambda(K_0-k)+D_s+dC/100+F_K\}.
\]
In particular the price of all further high digits beyond the fit is bounded independently of the fitted length, apart from its loss allowance. This uses the standing width theorem and no prime-excess premise. It supplies no surjectivity above the fit.

## Exact and weighted comparisons for nested digit gains

Work on a fixed nonempty finite sample with \(n>0\) lanes and cold output price \(J\). Let \(t=\mathrm{finalSite}\), \(\alpha=\|t\|=1/100\), \(W=(V.\mathrm{withLows}\ a)\vee\mathrm{copy}(t,Z_i)\). Put \(X=(h_{m+i,j}(y_b))_{b<n}\), the actual supplementary block. Denote its nominal alphabet size by \(N=q^{nj}\). The explicit split gives the exact identity
\[
 B:=n(g_{i+j}-g_i)=J.\mathrm{center}(W\vee\mathrm{copy}(t,X))-J.\mathrm{center}(W).
\]
No fit or surjectivity assumption is required for this identity. The following comparisons therefore remain valid beyond the fitted depth.

### Bidirectional equality and conditional capacity

Let \(b\) be [the whole held key](../orb-arithmetic27/ResidualKey.lean#L32) of \(W\), and \(R\) the largest number of distinct \(X\)-values in a key class. [Residual.copy](../orb-arithmetic27/ResidualCopy.lean#L48) and its [axiom log](../orb-arithmetic27/ResidualCopy.log#L2) give
\[
 0\le B\le\alpha\log R\le\alpha\log N .
\]
In particular full increment requires one price-key class containing every suffix. A collapse to one possible answer in every class forces zero increment. Even very uneven partial information beyond this key can matter, as shown below.

For a bidirectional equality test, recode \(X\) injectively within each key class into \(\mathrm{Fin}\ R\) by [Residual.encode](../orb-arithmetic27/ResidualKey.lean#L54), and call that code \(z\). It uses all \(R\) values because a largest class exists. The gain at the final site is exactly unchanged. The key and either of \(X,z\) determine the other, so each inclusion of the other label is free by [center_sup_copy](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Convexity.lean#L134). Apply the following argument either to this code or directly to the unchanged supplementary block with any valid alphabet bound.

Set \(F(r)=J.\mathrm{center}(W\vee\mathrm{copy}(rt,z))-J.\mathrm{center}(W)\) for \(r\ge0\). By [convexOn_cost_sup_scale](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Convexity.lean#L49) on \(W.\mathrm{center}\), \(F\) is convex. We have \(F(0)=0,\ 0\le F(r)\le r\alpha\log R\). Therefore \(F\) is nondecreasing, and \(D(r)=r\alpha\log R-F(r)\) is concave, nonnegative and nondecreasing. Indeed a negative secant slope would persist to infinity for a concave function, contradicting nonnegativity. Consequently
\[
 \min(1,r)D(1)\le D(r)\le \max(1,r)D(1).
\]
The original increment equals \(\alpha\log R\) **if and only if** it achieves this scaled linear upper bound at any one prescribed positive distance, equivalently at every distance. This is also equivalent to the right slope at zero being \(\alpha\log R\). At the other extreme \(B=0\) if and only if \(F\) vanishes on \([0,1]\), equivalently the left slope at one is zero. Only the original site needs the key for the recoding statement. No assertion that the same key is held at a moved site is necessary.

### Uneven summaries known on a cell

Suppose \(W.\mathrm{center}\) holds a finite summary \(h\) on a cell \(U\). Let
\[
 w=\mathrm{width}(U\vee\mathrm{seg}(t))-\mathrm{width}(U),\qquad 0\le w\le\alpha .
\]
For every occurring value \(y\) of \(h\), let \(M_y\) be an upper bound on the number of possible \(X\)-values with that summary and any **fixed** earlier key \(b\). Assume \(M_y\ge1\). Then
\[
 B\le
 \begin{cases}
 w\log\big(\sum_y M_y^{\alpha/w}\big)&w>0,\\
 \alpha\log\max_y M_y&w=0 .
 \end{cases}
\]
The bound also applies to summaries that depend on additional data. One may take its minimum with \(\alpha\log R\).

**Proof.** Form \(p\) independent copies at the level of views. Their input and output centered prices multiply by \(p\) by [center_pow](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/CenteredPrice.lean#L116). Partition the product labels by the histogram \((p_y)\) of the \(h\)-tuple. For each occurring histogram let \(A\) be its class and \(L_A\) the number of distinct summary words on that class. The restricted input price is at most \(pJ.\mathrm{center}(W)\) by center_comap_le. The restricted input still holds the summary word on \(U\), by coordinate projection, [HoldsOn.pi and pull_center](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Holds.lean#L160). Reveal it at \(t\) for at most \(w\log L_A\) by [center_reveal_width](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Reveal.lean#L56). The old key tuple is held at \(t\) too. After these two labels the remaining possible answer tuples number at most \(\prod_y M_y^{p_y}\). Apply Residual.copy to this pair of held labels. Thus the restricted output price exceeds the unrestricted input bound by at most
\[
 w\log L_A+\alpha\sum_y p_y\log M_y\le
 pw\log\sum_y M_y^{\alpha/w}.
\]
For \(w>0\) the last step is just the multinomial expansion, since the summary words of this histogram contribute \(L_A\prod_y M_y^{p_y\alpha/w}\) to the expansion. When \(w=0\) use the maximum directly.

To reassemble, the centered product output view has support in one fixed finite set containing the origin, independent of \(p\). Its coefficient 1 is the sum of the histogram indicators. Each indicator has cost exactly the restricted centered price by [cost_comap](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/API.lean#L88) on the injective inclusion, as in [price_piece](../orb-arithmetic27/WidthSpectrum.lean#L33). The [sum inequality](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Sum.lean#L24) adds at most the fixed support width times \(|\mathrm{range}(h)|\log(p+1)\). Divide by \(p\) and take the limit. This proof does not need a distribution on the physical sample or any independence of its original lanes.

For example, let \(h\) be a nonconstant deterministic function on the full supplementary alphabet, with nonempty fibre sizes \(M_y\) summing to \(N\). If \(w<\alpha\), the increment falls strictly below \(\alpha\log N\), even for an extremely uneven split. With \(p_y=M_y/N\) and \(0<w<\alpha\) the guaranteed deficit is
\[
 \alpha\log N-B\ge -w\log\sum_y p_y^{\alpha/w}
 =(\alpha-w)H_{\alpha/w}(p).
\]
Here \(H_r(p)=\log(\sum_y p_y^r)/(1-r)\) is Rényi entropy, in natural units. At \(w=0\) the expression becomes \(-\alpha\log\max_y p_y\). For \(U=\mathrm{seg}(u)\), the overlap \(\alpha-w=(\alpha+\|u\|-\|t-u\|)/2\) is positive whenever \(u\) is outside the closed ray through \(-t\). This gives a geometric obstruction to a full increment even when the ordinary final-key bound allows one.

For several disjoint digit groups, add the weighted deficits in any reveal order. Each later context retains the earlier holdings. Inside the fitted universal block the total deficit across such a chain is at most \(nD_s\) by the earlier telescoping proof. For balanced summaries of \(r_j\) actual base-\(q\) coordinates already held on cells \(U_j\), this implies
\[
  \sum_j(\alpha-w_j)r_j\log q\le nD_s .
\]
For example, if each such site is at least a fraction \(\eta\in(0,1]\) of the way from the origin to the final site on the same ray, at most \(100nD_s/(\eta\log q)\) distinct fitted digits can already be held there, allowing different sites for different digits. Along any growing fitted length with bounded loss and fixed \(\eta\), their proportion tends to zero. Overlapping queries require counting newly read groups or using conditional fibre counts after earlier reveals.

### Exact additivity across common labels

A separate equality formula holds if \(h\) is held by \(W.\mathrm{center}\) at **every** site in a finite set \(S\) containing its support, the origin and \(t\). Let \(u=\mathrm{Flat.width}(S)>0\), \(A_y=J.\mathrm{center}(W|_{h=y})\), and \(B_y\) the restricted suffix increment. Add copies of \(h\) at all these sites to input and output for free by center_sup_copies. Now every site distinguishes distinct \(h\)-classes. The exact direct law in the proof of [WidthSpectrum.spectrum](../orb-arithmetic27/WidthSpectrum.lean#L52) applies to both views. The extra copies are constant on each nonempty class. With \(\mu_y=e^{A_y/u}/\sum_z e^{A_z/u}\) this yields
\[
 B=u\log\sum_y\mu_y e^{B_y/u}.
\]
Thus the total increment vanishes exactly if every class increment vanishes. It reaches a common ceiling exactly if all class increments reach that ceiling. The requirement of a common label at all sites is essential to this particular direct-law argument. A key held only at the final site already suffices for the conditional upper bound above.

## Generators and explicit corrections for masks

The following are written arguments from the pinned 4.37.0 sources. I checked direct references in the saved [Pulse declaration graph](clients-Pulse/graph.tsv) and [import list](clients-Pulse/imports.tsv#L4651). I ran no builds. In that graph the three external users of [Generate](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Geometry/Generate.lean#L18) are span_union, span_add and span_image_smul in [Read.Representation](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Read/Representation.lean#L58). The fourth lemma, coe_hull_of_zero_mem, serves hull_add internally. The next small proof-only supplier is [Decompose](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Geometry/Decompose.lean#L29). Its external clients in the graph are Profile.exists_mask, Profile.exists_add_span and [Cell.intersection](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Geometry/Lattice.lean#L30). Cell.convexify has no client there. Axis also contributes an actual [definition](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Geometry/Axis.lean#L16).

Write \(C(s)=\mathop{\mathrm{conv}}\nolimits(\{0\}\cup s)\) as in [Cell.hull](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Geometry/Base.lean#L168). The anchored Minkowski sum has the exact form
\[
 C(s)+C(t)=C((s\cup\{0\})+(t\cup\{0\}))=C(s\cup t\cup(s+t)).
\]
Indeed the convex hull of a sum of two finite nonempty sets equals the sum of their convex hulls by multiplying convex combination weights. Consequently \(C(s+t)=C(s)+C(t)\) iff \(s\cup t\subseteq C(s+t)\). For example, opposite nonzero singleton tips have ordinary sum zero but a nondegenerate anchored sum. An empty \(s\) contributes the point zero to the anchored sum. The formula for any finite list gives the hull of all optional subsums, with the empty subsum included. For real coefficients \(r_i\), include \(r_i x_i\) in each subsum. At momentum \(P\) the resulting support is \(\sum_i h_i(r_iP)\), so the width is \(\sum_i |r_i|w_i\) by [support_smul_eval](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Geometry/Cell.lean#L128) and angular symmetry. A negative factor reflects a mask before scaling its height. Taking independent choices from finite nonempty mask families in this construction realizes sums of their profiles, since each minimum can be attained separately. An affine map \(F(x)=Lx+b\) instead sends \(C(s)\) to \(\mathop{\mathrm{conv}}\nolimits(\{b\}\cup F(s))\). This equals \(C(F(s))\) iff both \(b\in C(F(s))\) and \(0\in F(C(s))\).

### A replacement at the consumer

For \(f=\min_{i\in I}h_{K_i}\) over finitely many cells, \(I\ne\varnothing\), set
\[
 W=\sum_i K_i,\qquad U=\bigvee_i\sum_{j\ne i}K_j .
\]
Then \(f+h_U=h_W\) by subtracting each summand from the total. In a one-term family \(U=0\). For insertion of one more cell \(K\) update
\[
 (U,W)\longmapsto(W\vee(U+K),W+K).
\]
This proves [the exact shift needed by freshCost_cons](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Read/Baseline.lean#L190) directly for the given tail by hull_union and the anchored sum. No general PL decomposition is needed at that call. The correction width is \(\sum_i w(K_i)-f.\mathrm{mass}\). To handle arbitrary nonnegative homogeneous PL profiles first use [the homogeneous finite minimum representation](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/PL/Cvx.lean#L319). Every convex constituent dominates the nonnegative minimum. Adding zero to its linear generators preserves its support. For signed homogeneous functions the same max-of-omitted-sums formula gives a convex homogeneous correction \(u\). Subtract one linear constituent of \(u\) from both \(u\) and \(f+u\) to make \(u\) nonnegative while preserving convexity. This reaches exists_cvx_add_cell without the generic exists_cvx_add step. The convex case converting a finite maximum of linear forms into a cell is still needed in the intersection proof.

One correction can serve **every subfamily** of the given cells. Put \(U_*=\sum_{i<j}(K_i\vee K_j)\). For a nonempty subset \(S\), \(h_{U_*}+\min_{i\in S}h_i\) is the maximum over all orderings of the sum of the later member of every pair plus the first member of \(S\). An ordering sorted by increasing support reaches equality. For any other ordering, its excess in the extra term is paid by the pair consisting of the chosen first member and an actual minimizer in \(S\). Every other pair pays a nonnegative amount. All these candidate sums are supports of ordinary Minkowski sums. For a prescribed list of subfamilies one can omit pairs that occur together in none of them.

### The actual three-tip frame has a sharp correction

For singleton tips \(X\) take any \(e\in X\). Their mask is \(f(P)=\max(0,\min_{x\in X}\langle x,P\rangle)\). The smaller construction
\[
 U=\mathop{\mathrm{conv}}\nolimits(e-X),\qquad W=U\vee\mathrm{seg}(e),\qquad f+h_U=h_W
\]
follows since \(h_U(P)=\langle e,P\rangle-\min_x\langle x,P\rangle\). For the actual [Channel frame](../orb-arithmetic27/ChannelFrame.lean#L28), \(e=(1,0),\ a=(4,-4L),\ b=(-1/L,1/L^2),\ L\ge1\), the tips are \(e,2e-a,2e-b\). Here \(U=\mathop{\mathrm{conv}}\nolimits(0,a-e,b-e)\). Define
\[
 H(t)=\tfrac12\big(\|a-te\|+\|b-te\|+\|a-b\|\big),\qquad t\ge0 .
\]
Segment \(ab\) crosses the horizontal axis at a nonpositive abscissa, so \(\mathop{\mathrm{conv}}\nolimits(te,a,b)\) contains zero. The [triangle width formula](../orb-arithmetic27/ChannelFrame.lean#L250) and translation invariance give \(w(U)=H(1)\), \(w(W)=H(2)\). The mask joined with the anchors has support \(\max(\langle e,P\rangle,\langle a,P\rangle,\langle b,P\rangle)\), by inspecting which of the last two pairings exceeds the first. Thus the three monetary inputs of [Half.Frame](../orb-arithmetic27/WingFrame.lean#L25) are given exactly by
\[
 \mathrm{rate}=H(1/100)-H(0),\qquad
 (F\vee\mathrm{span}(\{a,b\})).\mathrm{mass}-H(0)=H(1)-H(0),\qquad
 F.\mathrm{mass}=H(2)-H(1).
\]
These are widths or profile masses. [Read.value](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Read/FreshCost.lean#L74) multiplies a mass by the natural log of the alphabet size. The shift itself cancels in the fresh-cost proof.

This correction has the **least possible width**. At \(P=(1,t)\) the mask changes active tip at \(t=3/(4L)\) and \(t=L+L^2\), each at height one. The slopes drop by \(4L\) and \(L^{-2}\) respectively. To make the sum convex, the support of any correcting polygon must have at least those upward jumps. A support is a maximum of affine functions in \(t\). At each switch its upward jump is the difference of the vertical coordinates of the two ends of an exposed edge. Their horizontal difference equals \(-t\) times that vertical difference. Traversing the polygon in this order, the two edge vectors are therefore \(\lambda(e-a)\) and \(\mu(b-e)\) for \(\lambda,\mu\ge1\). The remaining edges have total length at least the norm of their vector sum. By the triangle inequality,
\[
 \lambda\|e-a\|+\mu\|b-e\|+
 \|\lambda(e-a)+\mu(b-e)\|\ \ge\ \|e-a\|+\|b-e\|+\|b-a\|.
\]
Half the perimeter is the angular width. This follows by integrating projection lengths, since the sum of absolute edge projections is twice the projected length and each edge contributes twice its length under angular integration. The two required directions are distinct, so a point or line segment cannot supply both. The triangle \(U\) reaches equality.

The differences also avoid the sector tail estimate for these three quantities. For \(0<t\le2\), convexity of \(H\) gives
\[
 \frac{H(t)-H(0)}t\ \ge\ H'(0)
 =\frac{1-1/L}{2\sqrt{1+1/L^2}}\ \ge\ \frac12-\frac1{2L}-\frac1{4L^2}.
\]
Equivalently use the supporting unit vectors of the norms at zero, avoiding differentiation. On \([1,2]\) the first norm decreases and the second increases by at most one, giving \(F.\mathrm{mass}\le1/2\). Thus \(L\ge N\ge1\) suffices for the two lower estimates in [wide](../orb-arithmetic27/ChannelFrame.lean#L132). The window and placement arguments still apply separately.

There is a short improvement for the [mirrored overlap](../orb-arithmetic27/ChannelFrame.lean#L253) using only the same triangle theorem. Write \(a',b'\) for the reflections, \(u=1/L,\ s=\sqrt{1+u^2},\ d_+=\|a-b\|,\ d_-=\|a'-b\|\). The joint hull contains the triangle \(a,a',b\) of width \(4L+(d_++d_-)/2\). Since \(d_+^2-d_-^2=16/L\) and \(d_++d_-\ge 8\sqrt{L^2+1}\) by reflecting one difference and applying the triangle inequality,
\[
 L\,\mathrm{overlap}\ \le\ 4/(s+1)+s+1/\sqrt{L^2+1}
 =3+\frac{(s-1)^2}{s+1}+\frac1{\sqrt{L^2+1}}<4 .
\]
Here \(1\le s\le3/2\) and \(1/\sqrt2<3/4\). Hence \(4N\le L\) suffices for overlap at most \(1/N\) together with both lower estimates. The much larger independent lower bound for the window remains. This change saves a factor of two in the explicit geometric threshold, with no asserted improvement to the already normalized leading price.

## Integral blocks and what can already be priced without the direct law

These are further written consequences. The Pulse graph records [Crude.fold_of_shared](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Direct.lean#L104) and [le_block_of_shared](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Direct.lean#L139) as the respective consumers of [sum_shared and extract](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/BlockRestrictions.lean#L32). The graph also lists a [duplicate generated equation for Layout.IRes](clients-Pulse/repeats.tsv#L274). For an interface replacement the two mathematical statements and this generated equation need separate treatment.

### What the kernels permit

Let \(R\subseteq K\) be a subring of a commutative ring. [IRes](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/IRes.lean#L20) requires a pure kernel over \(R\). The source type is finite. The two original constructions factor each such kernel on the same nonempty finite set of sites containing both supports. [Pure.factor_nonempty](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Layout/Restrictions.lean#L115) absorbs its scalar at one site. No field division or assumption that \(K\) is a domain enters. In fact it suffices to supply these factorizations directly, or to allow the same pure prefactor outside the control sites in every kernel.

* In sum_shared the target can be \(\sum_i r_i U_i\) for arbitrary \(r_i\in R\). Multiply the factor at one chosen site by its local \(r_i\). Arbitrary coefficients in \(K\) can instead be put directly on the shared source's diagonal. For a nonempty set of sites there is precisely one constant tuple per index. The diagonal summation introduces no multiplicity.
* In extract allow a different \(U_j\) for each selected block. Output \((y,f)\mapsto U_{f(b)}(y)\) when \(f:s\to J\) is constant and zero otherwise, choosing \(b\in s\). This is exactly the same detector proof at [the local kernel](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/BlockRestrictions.lean#L80). Multiplying the source blocks by \(c_i\in K\) multiplies the corresponding target by \(c_{e(j)}\). Dividing this factor out locally is justified if its inverse belongs to \(R\).
* For the chosen blocks the [local disjointness](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean#L29) is needed at each output site. For discarded entries \(x\), it suffices that **some** site, possibly depending on \(x\), sees none of the selected blocks at \(x\). Equivalently, split the source as \(\sum_j T_j+D\), use pairwise disjoint local supports among the \(T_j\), and assume each \(x\in\mathrm{supp}(D)\) has such a blocking site. Then all detector products on \(D\) vanish. This also handles groups colliding internally if each group sum supplies its own restriction.
* For a common \(U\) and the full block family, integral equivalence of each \(T_i\) to \(U\) gives integral equivalence of \(\sum_i T_i\) to \(U\otimes\mathrm{shared}(s,I)\) by the two directions. A FlexPrice with [bounded subring](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/API.lean#L42) therefore gives equality to the sum of their prices by tensor multiplicativity alone. For arbitrary \(R\) the algebraic restrictions remain valid even if that price inference is unavailable.

With no input indices the sum is zero. With no selected indices and \(s\ne\varnothing\) the extraction target has empty format. An empty site set needs care because [shared](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L220) then takes value one on the unique empty tuple for **every** alphabet. Sum_shared extends to \(s=\varnothing\) under the stated support hypotheses. [Pure.factor](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Layout/Restrictions.lean#L92) makes all kernels constant, so use the sum of their scalars. Extraction cannot extend this way. With unit formats, two blocks \(1,-1\) over the integers, one selected block and \(U=1\), disjointness is vacuous while the total is zero. Similarly, duplicating one selected index across two tags need not work at two distinct sites. One input point yields a pure matrix of rank at most one there, while the shared binary target has rank two. Finally, a fold of \(m\) equal coefficients can produce the ring scalar \(m\), possibly zero in positive characteristic. Selector masks avoid such folds.

### Exact interval for a nested board under label calibration alone

This gives a separate estimate for the actual [WidthSpectrum board](../orb-arithmetic27/WidthSpectrum.lean#L25) and generalizes to several nested reports. Suppose only a [FlexPrice](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean#L37) with the given ultrametric absolute value and shared labels priced at \(w_j\log r\) on the specified nonempty site sets \(S_j\) for \(r\ge1\). One binary test per set suffices by the power sandwich above. Take finite nonempty active labels
\[
 X_0\longrightarrow X_1\longrightarrow\cdots\longrightarrow X_k\longrightarrow X_{k+1}=\{*\}
\]
with onto maps. At the sites of \(S_j\) copy \(X_j\), with \(S_0\subseteq\cdots\subseteq S_k\) and \(0\le w_0\le\cdots\le w_k\). Thus each site sees its finest available label and can compute all coarser ones. Give leaf \(y\in X_0\) a nonzero coefficient \(c_y\in K\), dropping zero leaves and empty classes in advance. The tensor has one entry per leaf in these coordinates. Let \(R_j=|X_j|\), \(w_{-1}=0\), \(M_0(y)=v(c_y)\), and recursively set
\[
 M_{j+1}(z)=
 \begin{cases}
 (\sum_{x\mapsto z} M_j(x)^{1/w_j})^{w_j},& w_j>0,\\
 \max_{x\mapsto z}M_j(x),&w_j=0 .
 \end{cases}
\]
Then the board's log price \(P\) satisfies
\[
 \boxed{\quad
 \log M_{k+1}(*)\ \le P\le\
 \log\max_y v(c_y)+\sum_{j=0}^k(w_j-w_{j-1})\log R_j .
 \quad}
\]
The all-zero board has price \(\bot\). No product formula, plane homogeneity, reduction or crude bound on sums is needed.

**Lower bound by conditional counts.** In the \(n\)-th tensor power fix a leaf histogram \(m=(m_y)\). It determines counts \(m_x\) at every coarser level. Every allowed parent sequence at level \(j+1\) has exactly
\[
 d_j=\frac{\prod_{z\in X_{j+1}}m_z!}{\prod_{x\in X_j}m_x!}
\]
children of the prescribed counts. These are integer counts of partitions of positions. There is no factorial division in the coefficient ring. Use the label at one site of \(S_0\) to discard all other histograms. At each level number the children separately for each parent sequence. Every site at this level already knows the parent. This gives a local bijection on the active entries with independent shared alphabets of cardinalities \(d_j\) on \(S_j\). In both directions the local maps can be extended by zeros on unused indices, with kernels over the smallest subring. The common coefficient is \(\prod_y c_y^{m_y}\). By multiplicativity the piece costs exactly
\[
 B_m=\sum_y m_y\log v(c_y)+\sum_j w_j\log d_j\le nP.
\]
Its recursively evaluated magnitude is \(e^{B_m}\) by the same regular branching. For \(w_k>0\), raising the root magnitude to \(1/w_k\) is subadditive under disjoint unions of weighted leaf sets. Induct up the tree using subadditivity of the powers \(w_{j-1}/w_j\le1\), with maximum on zero-width levels. The root magnitude on the full power is \(M_{k+1}(*)^n\). There are at most \((n+1)^{R_0}\) histograms. Consequently
\[
 n\log M_{k+1}(*)-w_k R_0\log(n+1)
 \ \le\ \max_m B_m\ \le\ n\log M_{k+1}(*) .
\]
For \(w_k=0\) this is exact by taking the largest coefficient. Division by \(n\) proves the lower bound. A useful equivalent criterion for equality is that the excess \(nP-\max_m B_m\) is sublinear even along one unbounded subsequence. A crude fold bound just on these histogram sums suffices.

**Upper bound by padding.** On the \(n\)-th power put \(d'_j=\lceil(R_j/R_{j+1})^n\rceil\) for \(j<k\). Partition each level-one fibre into chunks of at most \(d'_0\) leaves. This makes at most \(R_0^n/d'_0+R_1^n\le2R_1^n\) chunks. Group those chunks by their level-two parent into packets of at most \(d'_1\) each, and continue. Inductively the number remaining at level \(j\) is at most \((j+1)R_j^n\). Use an outer alphabet of size \((k+1)R_k^n\). These independent shared alphabets suffice to generate the power, since each site can follow the path from the root down to its own level. Suppress padded paths at one site of \(S_0\). Divide the coefficients by a fixed largest coefficient raised to the \(n\)-th power, so their absolute values are at most one at this same site. All valid paths give distinct leaves. The added price from rounding and padding is at most \(\sum_{j<k}w_j\log2+w_k\log(k+1)\). Divide by \(n\) and restore the common scalar.

**Sharpness on the plane.** For \(w_j=\mathrm{Flat.width}(S_j)\) the lower endpoint is attained by any given PlanePrice. Apply its direct law at each level, removing the constant coarser coordinates on each restricted class by fixed local insertions and deletions. For two levels and unit coefficients this is exactly [Spectrum.spectrum](../orb-arithmetic27/WidthSpectrum.lean#L52), with its [existing axiom report](../orb-arithmetic27/WidthSpectrum.log#L1).

The upper endpoint is attained simultaneously on all these boards by a single calibrated FlexPrice. For each nonzero tensor \(T\) on a finite layout define
\[
 P_{\rm cut}(T)=\log\max_x v(T_x)+
 \tfrac12\int_{\rm angular}\int_{\mathbb R}
 \log\mathop{\mathrm{rank}}\nolimits\!\left(T\text{ flattened across }\{\langle a,P\rangle\le t\}\right)
 \,dt\,dP.
\]
Assign \(\bot\) to the zero tensor. The [layout axioms](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L35) identify each nonempty finite format with the product of its site coordinates. The rank is a finite measurable step function of the cut pattern, and log rank vanishes outside the projection interval of the finite support. Local kernels act by matrices on the two sides of each cut, and the largest entry cannot grow under a bounded kernel by ultrametricity. Ranks and maximum magnitudes multiply under tensor products. Scaling changes only the maximum term. Thus all FlexPrice rules hold. The measure of cuts splitting \(S\) is exactly its width by [width_eq_angular](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Angular/Width.lean#L19) and reflection, since half the integral of the projection range equals the integral of its maximum. This proves calibration on **every** nonempty finite site set.

For a cut first splitting \(S_j\), the opposite side from a finest site knows exactly \(X_j\), while the finest side separates all leaves. The flattening has rank \(R_j\) since all active classes have disjoint nonzero columns. These cuts have measure \(w_j-w_{j-1}\), giving the upper endpoint. At trivial absolute value this construction even respects positive geometric dilation. When a PlanePrice is given, convex combinations of its log price with this one on nonzero tensors realize every intermediate value as calibrated FlexPrices. The direct law still singles out the lower endpoint.

**Consequence for 277.** With \(0<u<w\) the anchor and joint widths, \(H\) nonzero unit leaves and \(R\) reports of sizes \(r_i\), the interval is
\[
 \left[w\log\sum_i r_i^{u/w},\ \ u\log H+(w-u)\log R\right].
\]
The endpoints agree exactly for equal fibre sizes by strict concavity. For one ordinary block the previously established \(H=2^{81}\), \(R=6\cdot7^{26}\) and polynomial \((4+2z)(6+z)^{26}\) apply. The upper endpoint gives \(75.57619047\ldots\) effective report bits. The lower one has exactly \(H_{u/w}\) bits from the earlier section and approaches 74 as \(u/w\to1\). This quantifies the possible excess from label calibration alone on the actual geometry. The paired injective board and every balanced quotient are fixed by calibration already. The cut example supplies no replacement for a compatible arithmetic ColdPrice or the product formula.

### When calibration determines the whole price

There is a single equality test for all the nested boards above. If \(p\) is a probability distribution on the active leaves and \(p_j\) its pushforward to \(X_j\), let \(\mathrm{Ent}(p_j)\) be Shannon entropy in nats. Then
\[
 \log M_{k+1}(*)=\max_p
 \left[\sum_y p_y\log v(c_y)+\sum_{j=0}^k (w_j-w_{j-1})\mathrm{Ent}(p_j)\right].
\]
Indeed each local soft maximum at positive width \(w\) optimizes expected log magnitude plus \(w\) times entropy. Subtracting this objective from the optimum gives \(w\) times the relative entropy to the normalized weights \(M^{1/w}\). At zero width take a maximizer. Optimizing each parent separately yields the conditional entropies \(\mathrm{Ent}(p_j)-\mathrm{Ent}(p_{j+1})\), and collecting coefficients gives the display. Thus the two endpoints agree iff a distribution exists supported on largest-magnitude leaves whose pushforwards are uniform at every level of strictly increasing width. This also covers repeated site sets and one-site anchors. For the ordinary two-level board, uniform leaf weights immediately recover the 74-bit lower estimate without computing a power sum. This is a statement about the board term alone. [Full.all](../orb-arithmetic27/WidthMarket.lean#L36) is a separate arithmetic input.

## How small can the dilation parameter become?

These are written deductions from the cited sources. I ran no builds. Throughout, \(K/\mathbb Q\) is Galois of degree \(d\), \(q=Q.q\ge10^6\), \(J\ge100000\) is fixed, \(m=b^J\) and \(X=m^2b^{100}\). The [scale definitions](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean#L45) name the log width floor \(c\). This differs from the digit cost \(Q.c=\log(q)/d\).

**Every fixed lower cutoff is uniform.** Given \(0<c_0\le c\), RegularH at \(c\) implies RegularH at \(c_0\) on the very same partition. The lower count and minimum width weaken, and the upper count increases. Keep every field of the scale except these proofs and use [ByPulse.no_excess](PulseReceiver.lean#L72) at \(c_0\). Since the filter is comap of atTop by \(b\), one bound on \(b\) works simultaneously over all \(c\ge c_0\), even when \(c\) depends on the scale. This argument preserves the complete H and its exact [inverse-Frobenius test](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Excess.lean#L17). The [existing receipt](PulseReceiver.log#L3) is for fixed parameters.

### An area bound from one positive price test

A stronger conclusion uses the exact fitted width in [PriceTest](../orb-arithmetic27/HorizonChosen.lean#L29). The call to [analytic_joint](../orb-arithmetic27/RateAnalytic.lean#L98) in [clash](../orb-arithmetic27/BridgeFirst.lean#L30) discards this width, replacing it by the admissible \(C\sqrt{\log m}\) envelope, and then fixes a power less than \(c^2/d\). Keep \(E\ge0\) from PriceTest instead. Assume a fixed floor \(T>0\) and fixed \(C,E\) available eventually at just one full-carrier parameter. Fix \(\tau\ge0\) with \(\tfrac32e^{-\tau}<T\) and put
\[
 A=d(E+4d+13+\tau),\qquad
 F_m=E+1+\tau+\log(16000(A+1))+2(3C+4)\log m .
\]
For every sufficiently large \(b\), uniformly over **all** feasible \(c\), H, L and cores and all \(g\), one has
\[
 \mathop{\mathrm{vol}}\nolimits\{z:e^z\le b/X,\ 
 \mathrm{core.weight}(e^z,\mathrm{primeWeight}(g^{-1}))
 \ge\log(q)/d+F_m/m\}< A .
\]

Proof. The prime-power argument in [Sampling.parameters](../orb-arithmetic27/WidthAny.lean#L19) gives \(b=q^n\), \(n>0\). Use [all_phases](../orb-arithmetic27/WidthPhases.lean#L25) with \(c_0=1/(J\log q)\) to build a canonical scale \(s_0\) keeping the given \(b,m,L,\mathrm{core}\). The [spike set](../orb-arithmetic27/ArcMass.lean#L27) is definitionally unchanged by this operation. Work solely on \(s_0\). There is no need to transport dependent arithmetic witnesses. Apply [ready](../orb-arithmetic27/ArcInstall.lean#L64) with \(C+1\), [debit](../orb-arithmetic27/RateBudget.lean#L34) and [required_eq](../orb-arithmetic27/RateSupply.lean#L21). If the volume reached \(A\), [analytic_area](../orb-arithmetic27/RateAnalytic.lean#L37) at \(j=1,t=m\) and [Receiver.joint](../orb-arithmetic27/OrbJoint.lean#L28) would give
\[
 T\le m^{-1}+b^{-39}+\tfrac32 e^{-\tau}+\tfrac{251}{50}e^{-m},
\]
using the actual [priceBound](../orb-arithmetic27/OrbCluster.lean#L26). This eventually contradicts the strict floor. The [analytic_area receipt](../orb-arithmetic27/RateAnalytic.log#L3) uses qualitative density, with no sharp prime estimate. The threshold \(F_m\le b\) eventually since \(J\) is fixed. Alternatively for \(2\log b\ge A\), the expression is bounded by demand on \(s_0\) and [demand_fits](../orb-arithmetic27/RateBudget.lean#L72) applies.

Therefore any sustained excess satisfies, writing \(N=H.\mathrm{card}\),
\[
 c^2\log m\ \le\ c\lceil c\log m\rceil\ \le\ cN\ \le\ H.\mathrm{logLength}\ <A.
\]
Use [band_volume](../orb-arithmetic27/RateLength.lean#L46) on the target scale. Any collection of intervals of the same direction, same core and same scale is subject to the same bound on the log length of its union. No minimum component size enters this last assertion. In particular \(c\ge\sqrt{A/(J\log b)}\) excludes excess. Eventual exclusion also holds if \(\liminf c(b)^2\log m>A\).

**Choosing a slot count.** For the permanent loss \(L_*\) in [ByPulse.receiver](PulseReceiver.lean#L31), [Pays](EnvelopeReceiver.lean#L32) allows \(T<p_k=k\log q/100-L_*\). Combine [Thin.overhead](../orb-arithmetic27/OrbFixedWidth.lean#L60) and [the digit cost](../orb-arithmetic27/ChannelSlope.lean#L58). Every constant strictly above
\[
 \min_{k\in\mathbb N,\ p_k>0}
 \left[100 L_*+d(Q.C+4d+13)+100p_k+d\max(0,\log(3/(2p_k)))\right]
\]
works as an area ceiling, with a new eventual cutoff. The last two terms as a function of positive \(p_k\) decrease up to \(\min(d/100,3/2)\) and increase thereafter. It suffices to test the admissible integers bracketing that value on the affine grid, including \(k=0\) if applicable. Only the chosen fixed count and fixed margins need to be available before taking the scale cutoff.

### What bounded counts do and the longer analytic comparison

If \(N\le N_0\) independently of the scale, regularity forces \(c\le N_0/\log m\). The guaranteed part \(Nc\) of the length is then at most \(N_0^2/\log m\). The actual union can still be long, and its actual length is what the previous bound constrains.

A second, logically separate path gives a much stronger width bound by using the quantitative prime interval estimates. [Peak.uniform](../orb-arithmetic27/WidthFragment.lean#L66) and [eventually_room](../orb-arithmetic27/WidthPeaks.lean#L19) give Good with cutoffs independent of \(c\) at fixed \(J\), since \((J\log b)^D\le b\) eventually. Apply [Good.short](../orb-arithmetic27/WidthDuration.lean#L58) to the log of each individual component. Thus actual excess requires
\[
 c\le\min_i w_i\le\max_i w_i\le \frac{\log q}{b^{49}},
 \qquad H.\mathrm{logLength}\le N\frac{\log q}{b^{49}} .
\]
There is at least one component by the positive lower count. This path uses [FromWindows.intervals_from via Peak.good](../orb-arithmetic27/WidthCuts.lean#L75) and has an [existing duration receipt](../orb-arithmetic27/WidthDuration.log#L3). Its extra dependencies should remain separate from a direct Pulse argument. Retaining the numerator in [decay](../orb-arithmetic27/WidthCuts.lean#L41) before absorbing it into \(b\) replaces \(b^{-49}\) in the last display by \(C((2J+98)\log b)^M b^{-50}\) with the constants of intervals_from. Indeed the worst starting prime is \(X/b^2=m^2b^{98}\). Its reciprocal square root is \(1/(m b^{49})\), and comparison with the excess \(b/m\) gains one more inverse power of \(b\). This refinement repeats the [area integral](../orb-arithmetic27/WidthArea.lean#L51) with that smaller tolerance.

### Actual short excess at varying c

There is a direct way to turn the already checked [Peak.peaks](../orb-arithmetic27/WidthPeaks.lean#L40) and [its receipt](../orb-arithmetic27/WidthPeaks.log#L3) into a varying-parameter example. Restrict H to the phase window in [Sampling.Phase](../orb-arithmetic27/WidthAny.lean#L63) and take \(c\) at most its log length and \(1/\log m\). A single interval is regular for large \(b\). Thus a simultaneous assertion over all positive \(c\) would include genuine excess on arbitrarily large scales, even with one component.

The following stronger construction uses only qualitative density and the finite selection lemmas. It improves the log width obtainable in this way and gives a tradeoff with the height of the excess. Write \(b=q^n\), \(Z=X/b^2=m^2b^{98}\). For any integer \(1\le a\le n\) define
\[
 \delta_a=\frac1{4q^{2a}Z}.
\]
For each fixed \(0<\epsilon<1/2\), at every sufficiently large \(n\), each such \(a\) admits a regular fundamental band with at most \(m^3\) components and a regular core such that **all** \(g\) and **all** \(u\in[b(1-\delta_a),b]\) satisfy
\[
 \mathrm{core.weight}(u/X,\mathrm{primeWeight}(g^{-1}))
 \ \ge\ (1-\epsilon)\frac{2a\log q}{d}.
\]
This exceeds \(\log q/d+b/m\) eventually, already at \(a=1\). The threshold on \(n\) can be common to all \(a\).

1. In [Sampling.Frame](../orb-arithmetic27/WidthTiles.lean#L17) take auxiliary \(b'=q^a,\ r=2a-1,\ D=q^{2a-1}Z\). Its divisibility and size conditions follow from \(q\mid Z,\ Z>q\). Apply [exact_read](../orb-arithmetic27/WidthSubset.lean#L58) with every prime selected. At \(v=u/b\) its [Near test and margin](../orb-arithmetic27/WidthSelect.lean#L45) retain all \(Z\le p<q^{2a}Z\) at \(vp/(b'Z)\).
2. Divide the auxiliary band by \(b/b'\) using [Fundamental.div](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/BandOps.lean#L93). It lies in \([1/b,(b')^2/b]\), has at most \(qD\le X\le m^3\) intervals and sends the chosen points to \(vp/(bZ)=up/X\). Its retained margin is \(1/(4bD)\ge1/(4bX)\ge1/(4m^4)\). Each [cell length](../orb-arithmetic27/WidthStretch.lean#L29) after division is at least twice that margin. Repeat the trim in [regular_at](../orb-arithmetic27/WidthRetention.lean#L45) **after** rescaling, with trim \(2/m^{100}\). The buffer is \(m^{-100}\), all selected points survive, and lost log length is at most \(4m^3 b/m^{100}\le m^{-3}\). At \(a=n\) no rescaling is needed and [Frame.regular](../orb-arithmetic27/WidthRetention.lean#L88) already supplies this step.
3. Apply [qualitative](../orb-arithmetic27/RateAnalytic.lean#L28) to the single fixed band \([1,q]\), using the [Density quantifiers](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Schedule.lean#L38). For all sufficiently large \(Z\), each shell \([q^jZ,q^{j+1}Z]\) has weight at least \((1-\epsilon)\log q/d\) for every direction. The scale arguments \(1/(q^j Z)\) all lie in the same right neighborhood of zero. The endpoints are composite multiples of \(q\), so summing the \(2a\) shells counts no prime twice.
4. For **any** prescribed positive component count \(N\), use [partition](../orb-arithmetic27/WidthPartition.lean#L17) on \([\log b-\delta_a,\log b]\) in equal widths \(\delta_a/N\). The exponential image lies in the selected interval since \(e^{-\delta_a}\ge1-\delta_a\). For every \(0<c\le\delta_a/N\) the RegularH conditions hold, since \(c\log m\le1\le N\) and \(Nc\le\delta_a\le\log m\) eventually. This gives a written construction of scale data with excess simultaneously in all directions.

At \(N=1,\ a=1\) the permitted \(c\) reaches \(1/(4q^2m^2 b^{98})\), a factor \(b^3/q^2\) above the original radius \(1/(4bX)\). At \(a=n\) the permitted \(c\) is \(1/(4X)\), with a weight arbitrarily close in proportion to \(2\log b/d\). These are lower constructions. They do not identify an optimal transition between the two width regimes.

## Wider moving-c examples from collisions and arithmetic progressions

These are two written arguments. I checked the normalizations and source interfaces without running Lean. They use ordinary prime estimates and no Sharp conclusion. Fix a Galois number field of degree \(d\), a prime \(q\ge10^6\), an integer \(J\ge100000\), and \(b=q^n,\ m=b^J,\ X=m^2 b^{100},\ Z=X/b^2\). Write \(w_g(p)=\mathrm{primeWeight}(g^{-1},p)\) and \(w(p)=\log p\,(p-1)/p^2\). The following comparison keeps the minimum component length separate from the number of components.

* For every fixed \(0<\epsilon<1\) and every sufficiently large \(n\), a single common core carries weight at least \((2-\epsilon)\log q/d\) in **every** direction over a log interval of length \(\gg_{\epsilon,q,d}\log Z/Z\).
* On an unbounded subsequence of \(n\), one direction fixed along that subsequence admits weight at least \(\log q/d+\Omega_{q,d,J}(Z^{-1/3}\log^{24} Z)\) throughout a log interval of length \(\gg_{q,d,J} Z^{-2/3}/\log^{25}Z\). The surplus dominates \(b/m\) because \((J-1)/(2J+98)>1/3\). This statement selects the direction. It does not prescribe it.

The checked [Peak.High and peaks](../orb-arithmetic27/WidthPeaks.lean#L35) retain Good and Testable, all directions and arbitrarily large fixed extra height on [Phase](../orb-arithmetic27/WidthAny.lean#L63) with radius \(1/(4bX)\) around 1. Here the center of the interval moves, some primes may be discarded and the output is [BandExcess](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean#L52) itself. The new examples trade height or full coverage for longer duration.

### Common geometry

Take \(Z\le x< q^{2J+98}Z\), \(u_0=X/(bx)\) and \(u=u_0v\) with \(v\le1\) close to 1. Then \(1/b\le u\le b\) eventually. Partition \([x,qx]\) into intervals colored 0 or 1. Send each interval of color \(j\) to its image by \(t\mapsto q^j t/(b x)\). The images have disjoint interiors within \([1/b,q^2/b]\). The sum of log lengths is \(\log q\) and every positive real has a multiplicative \(q\)-translate there, by first placing it in \([1/b,q/b]\) and applying its color. Thus the resulting band is fundamental. Lower primes \(p\in[x,qx)\) use color 0 at \(vp\). Upper primes in \([qx,q^2x)\) use color 1 at \(vp/q\). Both tests send the accepted prime to \(up/X\).

The first two constructions have \(O_{q,d}(x)\le m^3\) cells of lengths bounded below by a positive constant depending on the fixed data before rescaling. Trim \(2/m^{100}\) off each end after rescaling as in [regular_at](../orb-arithmetic27/WidthRetention.lean#L45). The maximum loss of log length is \(4bm^3/m^{100}\le m^{-3}\) and the required buffer holds. This supplies [RegularL](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean#L36). Any log subinterval of the asserted length \(W=o(1/\log m)\) can be [partitioned](../orb-arithmetic27/WidthPartition.lean#L17) into **any** positive integer \(N\) of touching intervals. Every \(0<c\le W/N\) works since \(c\log m\le1\le N\) and \(Nc\le W\le\log m\). The same \(b,m,L,\mathrm{core}\) work throughout.

### Losing a few close pairs gains a logarithm for every direction

Set \(x=Z\) and \(H_0=\lfloor\epsilon(\log q)\log Z/(10^5d)\rfloor\). Discard the primes within \(H_0\) of each shell boundary. Discard upper primes \(r\) also if \(|r-qp|\le H_0\) for a lower prime \(p\). Give color 1 to the union of
\[
 [r/q-H_0/(2q),\,r/q+H_0/(2q)]
\]
over the remaining upper primes, merging touching intervals. Give color 0 to the complementary intervals and use closed endpoints for the resulting band. All endpoints are multiples of \(1/(2q)\), so each positive length is at least \(1/(2q)\). For \(1-H_0/(4q^2Z)\le v\le1\) each remaining address moves by at most \(H_0/(4q)\), leaving a margin at least this large before rescaling. All retained primes survive trimming.

Here is an explicit elementary upper sieve for the discarded pairs. For each \(0<|h|\le H_0\) count integers \(t\in[Z,qZ)\) with \(t,qt+h\) both prime. Zero shift cannot contribute. Use \(Y=\lfloor Z^{1/5}\rfloor,\ P=\prod_{\ell\le Y,\ \ell\nmid 2qh}\ell\) over primes. For \(a\mid P\), the fractions of residue classes with \(a\mid t(qt+h)\) are \(\nu(a)=2^{\omega(a)}/a\), by two distinct roots at each prime. The discrepancy in an interval of integers is at most \(2^{\omega(a)}\). Put
\[
 g(a)=\prod_{\ell\mid a}\frac2{\ell-2},\quad
 G=\sum_{a\mid P,\ a\le Y}g(a),\qquad
 \lambda_a=\frac{\mu(a)}{\nu(a)G}
      \sum_{a\mid k,\ k\mid P,\ k\le Y}g(k).
\]
Here \(\lambda_1=1\) and \(|\lambda_a|\le1\), since \(G\) includes all products of a divisor of \(a\) with each contributing \(k/a\) and \(g(a)/\prod_{\ell\mid a}(1+g(\ell))=\nu(a)\). Squaring the sum of \(\lambda_a\) over \(a\mid P\) dividing \(t(qt+h)\) majorizes the desired indicator. The main coefficient is
\[
 \sum_{a,e}\lambda_a\lambda_e\nu([a,e])
 =\sum_{l\mid P}g(l)^{-1}
     \left(\sum_{l\mid a}\lambda_a\nu(a)\right)^2
 =G^{-1}.
\]
The first equality expands \(1/\nu((a,e))\) over common divisors. The inner sum is \(\mu(l)g(l)/G\) for \(l\le Y\) by Möbius inversion and zero otherwise. The total discrepancy is at most \(Y^4\), using at most \(Y^2\) ordered pairs with \([a,e]\le Y^2\). Pinned Mathlib has the [square majorant](../../L37/stable/.lake/packages/mathlib/Mathlib/NumberTheory/SelbergSieve.lean#L252) and [quadratic identity](../../L37/stable/.lake/packages/mathlib/Mathlib/NumberTheory/SelbergSieve.lean#L378).

For the denominator group the terms of \((\sum_{j\le\sqrt Y}1/j)^2\) by the product of the distinct good primes dividing the two indices. That product is at most \(Y\). Extending exponents independently gives a factor \((1-1/\ell)^{-2}-1\le 2/(\ell-2)\) for each good prime in the product. Bad primes contribute \(C(h)=\prod_{\ell\mid 2qh}(1-1/\ell)^{-2}\). Thus \(G\ge(\log Y)^2/(4C(h))\). Expanding the bad-prime factors into squarefree divisor weights and counting multiples gives
\[
 \sum_{h=1}^{H_0}C(h)\le4(1-1/q)^{-2}H_0
 \exp\left(\sum_{\ell\ge3}\frac{2\ell-1}{\ell(\ell-1)^2}\right)
 \le4(1-1/q)^{-2}H_0 e^{5/4}\le16H_0 .
\]
The middle inequality uses \(2.5/(\ell(\ell-1))\) summed over all integers from 3. Using both signs and \(\log Y\ge(\log Z)/6\) eventually, the pair count is at most \(5000qZH_0/\log^2Z\). By [primeWeight_le](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/FrobAPI.lean#L92), each discarded upper prime costs at most \(2\log Z/(qZ)\) in any direction. The total collision cost is at most \(10^4 H_0/\log Z\le\epsilon\log q/(10d)\). Boundary losses are \(o(1)\). Each shell contributes at least \((1-\epsilon/4)\log q/d\) before deletions by [qualitative](../orb-arithmetic27/RateAnalytic.lean#L28) and [its receipt](../orb-arithmetic27/RateAnalytic.log#L1), uniformly over the finite group. This proves the first assertion.

### A polynomial gain if the direction can be selected

The arithmetic here is scalar. For sufficiently large primes, [unramifiedness](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/FrobRestrict.lean#L23), [existence and uniqueness of Frobenius](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/FrobRestrict.lean#L39), and [sum_weight_pPlaces](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/FrobAPI.lean#L40) give \(\sum_g w_g(p)=w(p)\). Inversion permutes the group. No uniform estimate for Dirichlet twists of individual Frobenius classes is used.

**Picking the scale.** There are arbitrarily large real \(x\) at which
\[
 W(x)=\sum_{x\le p<q^2 x}w(p)>2\log q-x^{-2/5}.
\]
Indeed the Mellin integral of \(2\log q-W(x)\) on \([1,\infty)\) against \(x^{-1-s}\) for \(\Re s>0\) is
\[
 \frac{2\log q}s-\frac{q^{2s}-1}sD(s)+\text{an entire endpoint correction},\qquad
 D(s)=-\frac{\zeta'}{\zeta}(1+s)
 -\sum_{p,\ k\ge2}\frac{\log p}{p^{k(1+s)}}-\sum_p\frac{\log p}{p^{2+s}} .
\]
The correction is from finitely many primes below \(q^2\). Both series converge locally normally on \(\Re s>-1/2\). The simple pole at zero cancels and zeta has no zeros on the positive real axis by the alternating series on \((0,1)\) and the Euler product above 1. So the transform is analytic near every real \(s>-1/2\). An eventual deficit at least \(x^{-2/5}\) would make the tail nonnegative with a real abscissa of convergence \(\sigma\in[-2/5,0]\). The Taylor series at a real point just to the right of \(\sigma\) then converges at a point to its left by analyticity there. Expanding in the leftward displacement gives the nonnegative moments with factors \((\log x)^j/j!\), so monotone convergence forces the integral to converge to the left of \(\sigma\), a contradiction. Choose \(n=\lfloor\log x/((2J+98)\log q)\rfloor\) for these \(x\). This gives precisely the common geometry above. Constants in replacing \(x\) by \(Z\) may depend on \(q,J\).

**Producing a weak additive bias.** Set \(R=x^{1/3}/\log^{24}x\) and \(e(t)=\exp(2\pi i t)\). There is a prime \(r\in[R,2R]\) such that, simultaneously for both fixed shells \(I=[x,qx),[qx,q^2x)\), all \(k\in\{1,q,1/q\}\) and \(0\le s\le1\), with \(v=1-sr/x\),
\[
 \sum_{p\in I} w(p)e(kvp/r)
 =-\frac{1}{r-1}\sum_{p\in I} w(p)\xi_k(p)e(-ksp/x)+o(1/r).
 \tag{1}
\]
Here \(\xi_1=\xi_q=1\), while \(\xi_{1/q}(p)=e(\bar r p/q)\), \(\bar r\) denoting the inverse of \(r\bmod q\).

For a short proof take Vaughan's basic mean value theorem as stated in [Ferrari, Theorem 1.1](https://arxiv.org/pdf/2005.09543#page=1), with upper limit \(q^2x\) and conductor bound \(2qR\). Restrict the sum to \(\chi_r\psi_q\) where \(\chi_r\) is nonprincipal modulo \(r\) and \(\psi_q\) is arbitrary modulo \(q\). For principal \(\psi_q\) the primitive conductor is \(r\) and only the prime \(q\) is removed from the prime sum. All other conductors are \(rq\). These primitive characters occur without repetition. Removing prime powers costs \(O_q(\sqrt x\log^2x)\) per character. There are \(\gg R/\log R\) eligible primes \(r\), by ordinary prime density on a fixed ratio interval. Hence for at least one such prime
\[
 \sum_{\chi_r\ne1,\ \psi_q}
 \max_{y\le q^2x}\left|\sum_{p\le y}\log p\,\chi_r(p)\psi_q(p)\right|
 \ll_q \log^5 x\,(x/R+x^{5/6}+\sqrt{x}R)=o(x/\sqrt R).
\]
For \(k=1/q\) split \(e(p/(qr))=e(\bar q p/r)e(\bar r p/q)\) using the two modular inverses. On the nonzero residues modulo \(r\), each nontrivial additive frequency has multiplicative principal coefficient \(-1/(r-1)\) and nonprincipal coefficients of modulus \(\sqrt r/(r-1)\) by the Gauss sum formula. Expand the remaining \(q\)-factor over characters modulo fixed \(q\). Summation by parts against \((1-1/p)e(-ksp/x)/p\), with supremum and variation \(O_q(1/x)\) on a shell, proves (1).

**Two colors.** At a normalized address \(t\) prescribe lower-color probability
\[
 f(t)=\tfrac12+\tfrac14\big(\cos(2\pi q t/r)-\cos(2\pi t/r)\big).
\]
For each \(g\), form the ideal real response \(F_g(s)\) by summing \(w_g(p) f(vp)\) on the lower shell and \(w_g(p)(1-f(vp/q))\) on the upper one, with frozen endpoints. The aggregate has constant part \(W(x)/2\). Its oscillating part at \(s=0\) is, by (1),
\[
 \frac{1}{4(r-1)}
 \sum_{qx\le p<q^2x} w(p)\big(1-\cos(2\pi\bar r p/q)\big)+o(1/r).
\]
The two lower-shell principal terms cancel. Each upper factor in parentheses is at least \(1-\cos(2\pi/q)>0\), and the ordinary upper-shell weight has a positive constant lower bound. On \(0\le s\le1\) the principal terms vary by \(O_q(s/r)\), using \(W(x)=O_q(1)\) from the elementary Chebyshev upper bound. Thus some constants \(a_q>0,\ 0<s_0<1\) give
\[
 \sum_g F_g(s)\ \ge\ \log q+a_q/r\qquad(0\le s\le s_0)
\]
for all large selected \(x\). The deficit \(x^{-2/5}\) is \(o(1/r)\).

**Freezing a direction.** Each \(F_g\) is a sum of cosines in \(s\) with frequencies and total absolute coefficients bounded in terms of \(q\), since \(p/x\le q^2\). Taylor polynomials of degree \(\lceil\log x\rceil\) therefore approximate all responses uniformly to \(o(1/r)\), by the factorial remainder. At every \(s\) one polynomial exceeds \(\log q/d+a_q/(2dr)\). Partition \([0,s_0]\) at the roots of all nonzero polynomials obtained by subtracting that threshold. There are at most \(d\lceil\log x\rceil\) such roots. In a longest open part pick any polynomial above threshold and retain the closed middle half. The same \(g\) then gives \(F_g\ge\log q/d+a_q/(3dr)\) throughout an interval of \(s\)-length \(\gg_{q,d}1/\log x\). By finiteness the direction can be fixed along a further unbounded subsequence.

**Realizing the colors with the actual buffer.** Discard candidates within \(3q^2 R\) of each endpoint of their own shell, costing \(O_q(R\log x/x)=o(1/r)\), so all remaining moving addresses stay safely inside \([x,qx]\). Fix a large integer \(K_0=K_0(q,d)\). Take an integer \(M\asymp_q x\) above \(3q^3x\), and use interior cuts \((j+1/M)/(K_0q)\) at least \(h=1/(K_0q)\) from the two endpoints. Cell lengths lie in \([h,2h]\). Color each cell independently, with lower probability \(f\) at its midpoint. The Lipschitz bound \(O_q(1/r)\) gives a uniform expected loss \(O_q(1/(K_0r))\), made smaller than \(a_q/(20dr)\) by fixing \(K_0\) large enough.

At each phase each half-open cell contains at most one candidate from each shell because \(2h<v/q\). The squared ranges of its independent cell contributions sum to \(O_q(\log^2x/x)\). The elementary Hoeffding inequality gives failure probability \(\le2\exp(-\Omega_{q,d}(x/(r^2\log^2x)))\) for deviations larger than \(a_q/(10dr)\). Only \(O_{q,d}(x^2)\) assignments need be tested because a moving address crosses a cut at most once. Endpoints can be tested separately. The union bound gives one deterministic coloring throughout.

Finally the remaining normalized addresses are \(vA/q\) with distinct integers \(A=qp\) or \(p\) below \(M\). A cut is crossed at \(v=(Mj+1)/(K_0 M A)\). These values for different pairs are distinct by cross multiplying and reducing modulo \(M\). Their spacing is \(\gg_{q,d}x^{-3}\) using the common factor \(K_0 M\) in the denominators. The physical trim affects a crossing only within \(O_q(b/m^{100})=o(x^{-3})\) of its phase, so at most one selected candidate can be lost at a time. Its weight is \(O_q(\log x/x)=o(1/r)\). The surviving log interval in \(u\) has length \(\gg_{q,d} r/(x\log x)\), proving the second assertion.

### All shells together improve the full-height case too

The sieve above gives a larger simultaneous family. Take any \(2\le k\le2n\) and, for example, an integer \(1\le T\le\log^3 Z\). Partition the normalized \([Z,qZ]\) with \(k\) possible colors, each sent to \(q^j t/(bZ)\) as before for \(0\le j<k\). For **every** direction and **every** \(b(1-T/(4q^k Z))\le u\le b\) one can retain at least
\[
 \sum_{Z\le p<q^kZ} w_g(p) -\frac{20000\,T}{\log Z}-o(1)
 \tag{2}
\]
on a single regular core. Here the error is uniform over \(k,T\). In particular with \(k=2n\) and \(T=\lfloor\epsilon k(\log q)\log Z/(10^5 d)\rfloor\) the permitted log width is \(\gg_{\epsilon,q,d,J}\log^2 Z/X\) while retaining at least \((1-\epsilon)2\log b/d\) for every fixed \(0<\epsilon<1/2\) eventually. Taking \(T=\lfloor\log^2 Z/\log\log Z\rfloor\) gives a retained fraction tending to one. For fixed \(k\) sufficiently large compared to any prescribed extra height, (2) gives that height simultaneously on width \(\gg_{k,q,d}\log Z/Z\).

For the proof discard primes within \(T\) of shell boundaries at total cost \(O_q(T\log Z/Z)=o(1)\) per direction. If a prime \(r\) in shell \(j\) has \(|r-q^{j-i}p|\le T q^{j-k+1}\) for any prime \(p\) in a lower shell \(i<j\), discard the **higher** prime. This direction of deletion matters. The sieve with \(q^{j-i}\) in place of \(q\) has exactly the same bad primes and the same local root counts. Its interval of summation has length at most \(q^{i+1} Z\), so the number of candidate pairs is bounded by
\[
 5000q^{i+1}Z\lfloor T q^{j-k+1}\rfloor/\log^2Z .
\]
If the floor is zero the count is zero by primality. The discrepancy \(2\lfloor T q^{j-k+1}\rfloor Y^4\) is absorbed uniformly. The cost per higher prime is at most \(2\log Z/(q^j Z)\) because \(q^k Z\le X\le Z^2\). Summing the losses uses
\[
 \sum_{j=1}^{k-1}q^{j-k+1}\sum_{i=0}^{j-1}q^{i+1-j}\le (1-1/q)^{-2}<2.
\]
This is the source of the coefficient in (2). Treating every pair of shells at the same price would lose up to \(k^2\).

Retained normalized addresses \(p/q^j\) in different colors are more than \(T/q^{k-1}\) apart. Place radius \(T/(2q^{k-1})\) around each, merge touching pieces of the same color and give unused intervals any color. Endpoints lie on the \(1/(2q^{k-1})\) grid, so the band has at most \(2q^k Z\le2X\le m^3\) pieces eventually. Each physical width is at least \(1/(2bq^{k-1}Z)\), and each retained moving address stays at physical distance at least \(T/(4bq^{k-1}Z)\) from its assigned endpoints. This suffices for the same trim. All colors stay in \([1/b,q^k/b]\subset[1/b,b]\). Finally the qualitative lower bound holds uniformly on all \(k\) shells by taking every \(q^j Z\) above its single fixed threshold.

### Aggregating disjoint high intervals for the selected direction

The polynomial argument preceding (2) yields a stronger simultaneous version. Put \(D=\lceil\log x\rceil\). Assign each component between consecutive polynomial roots to any direction whose polynomial is strictly above the threshold there. Select a direction receiving total length at least \(s_0/d\). Remove components shorter than \(s_0/(2d(1+dD))\) and keep the closed middle halves of the rest. Their combined \(s\)-length is at least \(s_0/(4d)\). Rounding works on all of them with one coloring. Thus a single \(H\) with at most \(1+dD\) separated pieces has
\[
 H.\mathrm{logLength}\gg_{q,d} r/x,\qquad
 \min_i \mathrm{logLength}(H_i)\gg_{q,d}r/(x\log x)
\]
at the same surplus and with the same fixed direction after passage to a subsequence. Both cardinality conditions follow immediately for \(c\) at most the minimum length. Taking \(D=\lceil 2\log x/\log\log x\rceil\) works as well by \(D!\ge(D/e)^D\), improving the minimum length by a factor of order \(\log\log x\). This also improves the single-interval statement.

These examples constrain any proposed uniform aggregate exclusion before the price comparison. A condition depending only on the number of intervals can be defeated by subdivision. A bound depending on total length must permit the preceding lower examples. For any fixed \(g\) a prescribed direction is available in (2). The polynomial example only gives existence of a direction and only on a cofinal subsequence. Neither construction supplies an excess hypothesis for a fixed positive \(c\).

### A direct fixed-shell proof of the mean estimate used in (1)

For this application a maximal character theorem can be bypassed. The following argument still uses the classical Vaughan convolution identity. Write \(Y_0=q^2x,\ U=x^{1/3}\), and let \(\mathcal C\) consist of the products \(\chi=\chi_r\psi_q\) above for prime \(R\le r\le2R\). For either fixed shell \(I\) and integer \(l\ge0\), one has
\[
 \sum_{\chi\in\mathcal C}\left|
 \sum_{p\in I} w(p)(p/Y_0)^l\chi(p)\right|
 \ll_q \frac{4^l\log^6 x}{x}
 \big(x^{1/3}R^{5/2}+x+x^{5/6}R+\sqrt x R^2\big).
 \tag{3}
\]
The needed elementary tools follow from [character orthogonality](../../L37/stable/.lake/packages/mathlib/Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean#L82) and the [primitive Gauss sum norm](../../L37/stable/.lake/packages/mathlib/Mathlib/NumberTheory/LSeries/Nonvanishing.lean#L463).

1. For any interval, \(\left|\sum\chi(n)\right|\ll_q\sqrt R\log R\). Split into classes modulo \(q\), expand \(\chi_r\) into additive characters modulo \(r\) with nonzero frequencies and coefficient modulus \(1/\sqrt r\), and sum geometric progressions. Multiplication by \(q\) permutes the nonzero frequencies, whose bounds sum to \(O(r\log r)\).
2. For arbitrary coefficients supported on \([1,2M]\),
\[
 \sum_{\chi\in\mathcal C}\left|\sum_m a_m\chi(m)\right|^2
 \ll_q (M+R^2)\sum_m |a_m|^2.
\]
For each fixed \(\psi_q\) absorb it into the coefficients. The Gauss expansion and orthogonality modulo each \(r\) bound the left side by sampling \(|A(t)|^2\), \(A(t)=\sum_m a_m\psi_q(m)e(mt)\), over the reduced fractions \(j/r\). These are separated on the circle by at least \(1/(4R^2)\). Average on disjoint arcs of that length centered there and bound the changes by integrating \(2|A A'|\). Parseval and Cauchy give the displayed bound.
3. Replace the prime sum by a von Mangoldt sum with multipliers \((n/Y_0)^{l-1}/Y_0-(n/Y_0)^{l-2}/Y_0^2\). Before division by the outer denominators, all prime powers of exponent at least two cost \(O_q(R^2\sqrt x\log^2x)\) across the family. Expand
\[
 \Lambda=\mu_{\le U}*\log -\mu_{\le U}*1*\Lambda_{\le U}
              +\Lambda_{\le U}+\mu_{>U}*1*\Lambda_{>U}.
\]
This follows by splitting \(\mu*1*\Lambda\) and using \(\mu*1\) equal to the convolution identity. The third term vanishes on \(I\). In the first term use the first tool on the inner sum for each outer index up to \(U\). In the second combine \(\mu_{\le U}*\Lambda_{\le U}\) and do the same for the combined indices up to \(U\). Their coefficients have modulus at most \(\log n\). On the shell both powers have bounded supremum and total variation \(O_q(1)\) uniformly in \(l\), since the normalized argument is in \([1/q^2,1]\). A logarithm multiplier costs \(O_q(\log x)\) by partial summation. The total cost of these parts is \(\ll_q x^{1/3} R^{5/2}\log^3 x\).
4. All remaining terms are bilinear sums with \(mn\in I\) and \(U\le m,n\le q^2x^{2/3}\), after grouping \(\mu_{>U}*1\) in the last term. The two coefficient sequences are bounded by \(1,\log n\) or the divisor count \(\tau(n)\). On dyadic boxes of sizes \(M,N\) their squared norms are \(\ll M\log^3 x,\ll N\log^3 x\) respectively, by \(\tau^2\le d_4\) and the harmonic sum bound. Split the powers as products of powers of \(m/M,n/N\) and \(MN/Y_0\). For nonempty boxes \(MN\asymp_q x,\ MN\le Y_0\), so this costs at most \(O_q(4^l)\) in the product of the norms.
5. For the restriction \(mn<y\), decompose the allowed prefix of the \(n\)-indices for each \(m\) into dyadic intervals, at most one per length. At a fixed length the distinct \(n\)-intervals are disjoint, and so are the corresponding groups of \(m\)'s. Cauchy over these rectangles and the characters, followed by the second tool on each factor, gives a cost per length and box bounded by
\[
 O_q\left(4^l\log^3 x\sqrt{MN(M+R^2)(N+R^2)}\right).
\]
The square root is \(O_q(x+x^{5/6}R+\sqrt xR^2)\) since \(M,N\ll_q x^{2/3}\). Sum \(O(\log x)\) lengths and \(O_q(\log^2 x)\) boxes, subtract the two endpoint cuts and restore the outer denominators. This proves (3).

Now sum (3) for both shells and over \(l\) with weights \((2\pi q^3)^l/l!\), which dominate the Taylor coefficients for all the smooth twists in (1). Average over \(\gg R/\log R\) primes \(r\). Multiplying the mean by \(\sqrt R\) yields the bound
\[
 O_q\left(\log^7 x\big(R^2 x^{-2/3}+R^{-1/2}
             +R^{1/2}x^{-1/6}+R^{3/2}x^{-1/2}\big)\right)=o(1).
\]
Hence one prime handles all the required weighted nonprincipal sums with combined bound \(o(1/\sqrt R)\). The nonprincipal Gauss coefficient adds another \(O(1/\sqrt R)\), as needed in (1). This supplies a second written derivation using elementary progressions, separate from the cited maximal theorem.

### The actual readout forces the onset scale to move

Fix a digit prime \(Q\) above \(q\). The [Feasible.uniform source](ScaleUniform.lean#L102) and [axiom log](ScaleUniform.log#L5) supply one compatible price pair and constants \(C,I,I',L\) for **all** the varying parameters above at fixed \(J\). On each sufficiently late constructed scale put
\[
 k_m=\left\lfloor\frac{C\sqrt{\log m}-Q.C}{Q.c}\right\rfloor,\qquad
 R_s=\mathrm{remainder}(Q,I,I',s).
\]
Here \(Q.c=\log q/d\) differs from the minimum window width \(c\). The [overhead](../orb-arithmetic27/OrbFixedWidth.lean#L60) inequality in that theorem ensures \(C>0\) and the admissible lower slot cutoff is met. Apply [Nested](PulseChain.lean#L36) at \(k_m\). For every lane count \(n'\) above a threshold depending on the scale, there is an admissible sample on which every receiver of physical budget \(B\) and temperature \(\tau\), in **any** direction, satisfies
\[
 B+\tfrac1{50}e^{-\tau}
 \ \ge\ \mathrm{jointGain}(\mathrm{tops}_{k_m})
 \ \ge\ \frac{k_m\log q}{100}-L-R_s
 \ \ge\ \frac{d C}{100}\sqrt{\log m}
      -\frac{d\,Q.C+\log q}{100}-L-R_s .
 \tag{4}
\]
The first inequality is [Receiver.joint](../orb-arithmetic27/OrbJoint.lean#L28) since equality of the physical tuples forces equality of tops. The second uses the identity report and [ByBudget.value](BudgetReceiver.lean#L61). The [remainder](BudgetLabels.lean#L56) tends to zero uniformly here by [transient](BudgetReceiver.lean#L29) on the standard rebanded scale. Its formula involves only \(b,m,N=mb^2\), unchanged under [reband](ScaleUniform.lean#L31). The two [joint](../orb-arithmetic27/OrbJoint.log#L1) and [budget](BudgetReceiver.log#L1) receipts concern these existing suppliers. The chosen witness depends on the lane count and the scale. The same witness works for all receiver directions, also for every deterministic report on the fitted prefix via the range-price clause of Nested. For a prescribed report replace \(k_m\log q/100\) in the middle inequality by its actual log image size divided by \(100n'\).

Consequently a pointwise upper bound by any fixed \(\epsilon>0\) as in [actual_joint](../orb-arithmetic27/OrbJoint.lean#L45), uniform over the moving widths on the strength of excess alone, encounters a diverging lower bound on these examples. This applies even if the upper bound can select the direction after seeing the admissible sample. The theorem with \(c\) fixed remains unchanged.

For a quantitative version write \(A=2J+98\). Let \(b_0(c)\) be any eventual cutoff for no excess, or for such a fixed upper bound on all admissible joint gains whenever there is excess, at the displayed fixed \(C\). Then the first construction forces
\[
 b_0(c)\gg_{Q,K,J}\left(\frac{\log(1/c)}{c}\right)^{1/A}
 \qquad(c\downarrow0).
\]
Indeed select the largest \(n\) for which \(c\le a\log Z/Z\), for a small fixed \(a>0\) in the first construction. Failure of this inequality at \(q^A Z\) gives \(Z>a\log(q^A Z)/(q^A c)\). In particular \(\log Z\ge\log(1/c)-O(1)\). The constructed scale forces \(b_0(c)\ge b=Z^{1/A}\). For any fixed positive number of separated intervals one may replace \(c\) by twice that number times \(c\) and leave gaps of equal length. For the second construction the single selected direction gives
\[
 \limsup_{c\downarrow0}
 \frac{\log b_0(c)}{\log(1/c)}\ge\frac{3}{2A}
\]
by taking \(c\) equal to a constant times \(Z^{-2/3}/\log^{25}Z\) along its subsequence. This last bound concerns a cutoff uniform in the direction, or one for the particular recurring direction.

## Supplier order after the two geometry cuts

This is a source and ledger comparison. I used the sealed [Scale-stage graph](step-Scale/graph.tsv.gz), [imports](step-Scale/imports.tsv) and [duplicate table](step-Scale/repeats.tsv). The calculations follow the indexed dependency lists in [stage.graph and cut](stage.py#L45), taking the reverse closure outside resident declarations. They describe that particular graph before the next cuts. No new Lean process or replay was run. The mathematical extensions below are written proofs.

| Historical supplier | Graph rows | Rows used externally | External consumers | Edges | Consumer modules | Reverse closure including supplier |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Price.BlockRestrictions | 4 | 2 | 2 | 2 | 1 | 150 |
| Price.IResAPI | 6 | 5 | 9 | 10 | 4 | 847 |
| Price.View.Restrictions | 23 | 12 | 12 | 13 | 3 | 837 |
| Price.View.API | 34 | 23 | 66 | 80 | 25 | 865 |
| Tensor.Layout.Restrictions | 36 | 30 | 160 | 229 | 52 | 2647 |

Every listed edge is a term dependency. All withdrawn rows here are theorems in this snapshot. The [cost and center definitions](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Cost.lean#L18) are different. Their two rows have 653 direct external edges including 427 signature edges. The existing [interface checker](CheckInterface.lean#L49) compares theorem types and universe parameters, so a definition replacement would need a distinct audit of definitional equality. The data structures, projections and recursors for [Layout](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L35), [FlexPrice and Price](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean#L37) remain predecessors. The critical predicates [Pure, Res](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L169) and [IRes](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/IRes.lean#L20) are definitions over existential witnesses.

**Best small new cut.** I would take [Price.IResAPI](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/IResAPI.lean#L3) immediately alongside or before BlockRestrictions. It has six short public theorems, no private row, and reaches almost the full reverse closure of View.API. Keep its two public imports Price.IRes and Tensor.Layout.Restrictions. Keep BlockRestrictions independent, with the two original public imports Price.Defs and Price.IRes and ordinary import Tensor.Layout.Restrictions. The latter's new proofs can use the control construction below. Both suppliers separately emit [Layout.IRes.eq_1](step-Scale/repeats.tsv#L274) in this graph. The surviving owner is BlockRestrictions. Preserve unfolding of Layout.IRes in both isolated artifacts. An assigned owner in the merged graph alone does not enumerate the isolated public obligations.

**The longer route.** Proceed through View.Restrictions and then View.API if the goal is to test previously repaired clients. Use only the original direct predecessors at each step, with retirement substitutions. The [View.API imports](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/API.lean#L3) are View.Restrictions, View.Cost and Price.Basic. Preserve the exposed public section, gcongr on cost_mono, simp on cost_zero and all 32 written theorems. In this graph the extra assigned rows are View.pi.congr_simp and View.pow.eq_1. The former has two external term users. The isolated artifact also has duplicated Price.cost.eq_1 and Price.cost.congr_simp, as shown by the [two earlier rows](step-Scale/repeats.tsv#L14) and the [later owners](step-Scale/repeats.tsv#L184) and [second equation occurrence](step-Scale/repeats.tsv#L298). Regenerate them locally. Activation.Arch.ProductFormula and Pressure.Bose.Dominance need no mathematical import here. The isolated theorem producer should still avoid OrbCentered, OrbViewSum and OrbLayoutSum, all of which use this module's results. In the repaired graph OrbViewSum uses cost_mono, cost_comap, cost_push and cost_smul. OrbLayoutSum uses cost_view and cost_realize. This makes the cut a useful direct check of the earlier substitutions.

### A coefficient-change proof of IResAPI

The following stronger closure statement uses only the original predecessors and a commutative ring \(K\). If \(R,R'\) are subrings of \(K\), an inclusion \(R\le R'\) transports an integral restriction by applying the inclusion to the very same kernel. Likewise, a homomorphism \(K\to K'\) carrying \(R\) into \(R'\) transports the source and target tensors together when \(X\) is finite. Use [Pure.hom](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Layout/Restrictions.lean#L84) with the induced subring map, then map the finite sums. The same-ambient inclusion requires no finiteness because the summands are unchanged as functions into \(K\). Taking the subtype map into \(K\) proves IRes.res. Codrestrict the identity to the top subring for ires_top. The original ires_iff uses the explicit Fintype on \(X\). IRes.map carries exactly the same kernel and changes sites by [Pure.map](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Layout/Restrictions.lean#L79), with no injectivity assumption.

For transitivity one can combine **different** coefficient subrings \(R_1,R_2\) inside any common overring \(R\), in particular their join. Given kernels \(F,G\), choose both before any target point. On \(((x,z),y)\) take the product of their inclusions \(F(x,y)G(y,z)\), pure over \(R\) by the two local projections and multiplication. Contract \(y\) by [Pure.contract](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Layout/Restrictions.lean#L176), obtaining a single kernel for every \(z\). Commuting the two finite sums gives the desired identity. Only the source and intermediate formats need be finite. For IRes.pull one can simultaneously multiply the pulled answer by an \(R\)-pure factor \(a(y)\) on the target. The kernel is \(a(y)1_{x=f(y)}\) by [pure_eq](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Layout/Restrictions.lean#L136), using local projections and the prescribed local map \(f:Y\to X\). Setting \(a=1\) recovers the original. This needs finite \(X\), arbitrary \(Y\), no nonemptiness, and no field division.

There is a useful exact bridge to [mono_kernel](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean#L47). For a field \(K\) and nonarchimedean \(v\), use \(R_v=\{a:v(a)\le1\}\). On a **finite layout** \(D\), every \(K\)-pure function \(F\) taking values in \(R_v\) is pure over \(R_v\). For \(F=0\), including an empty format, take a constant kernel. Otherwise factor \(F=c\prod_{i\in s}f_i\), and choose a maximizing input for \(v(f_i)\) at each site. All these maxima are nonzero. By [glue](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L39), a single point \(z\) realizes them simultaneously. The factors \(f_i/f_i(z)\) have norm at most one and the new scalar is \(F(z)\), also of norm at most one. Extend unused factors by 1. Applied to a product layout this identifies bounded pure kernels exactly with integral kernels over \(R_v\). Thus val_le_of_ires for this one ring already implies the original mono_kernel comparison under its own finiteness hypotheses. A smaller prescribed subring may lack these quotients.

### Control labels can be arbitrary finite layouts

Here is a common proof of the two [BlockRestrictions](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/BlockRestrictions.lean#L32) directions which makes the price of a control explicit. Use a finite layout \(N\) on \(P\), labels \(\gamma:I\to P\), arbitrary coefficients \(\beta_i\in K\), finite source \(X\), arbitrary target \(Y\), and finite index \(I\). Fix \(s\ne\varnothing\) containing the supports of the source \(L\) and target \(M\).

**Folding.** Suppose restrictions \(T_i\to U_i\) over \(R\) admit kernel factors \(G_i(x,y)=\prod_{a\in s}g_{i,a}(x,y)\) with the following compatibility. If \(\gamma(i),\gamma(j)\) agree at \(a\) in \(N\), then \(g_{i,a}=g_{j,a}\). The factorizations are chosen once, before varying \(x,y\). Then there is an integral restriction
\[
 (L\times N,\ B(x,p)=\sum_{\gamma(i)=p}\beta_iT_i(x))
 \quad\longrightarrow\quad (M,\ \sum_i\beta_i U_i).
\]
At site \(a\) look for any \(i\) whose control agrees with \(p\) at that site. Use its local factor, or 1 if none exists. The compatibility makes the result locally well defined. Form their product and expand the input sum, interchanging the finite label and source sums. The Kronecker test \(p=\gamma(i)\) leaves precisely \(G_i\). No cancellation or disjointness hypothesis is required. The original case uses \(T_i=T,\ \beta_i=1,\ P=(s\to I)\), with constant tuple labels and the shared layout. Compatibility then holds for **any** choice of factors, available by [factor_nonempty](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Layout/Restrictions.lean#L115). A tuple has exactly one index in the fiber when constant and none otherwise because \(s\ne\varnothing\). This recovers the original shared input even for empty \(I\). In the stronger version the factor compatibility is an extra hypothesis, distinct from having individual restrictions.

**Extracting.** For disjoint blocks \(T_i\) and selected indices \(e:J\hookrightarrow I\), suppose \(T_{e(j)}\to U_j\). Use any \(\gamma:J\to P\) with \(N.\mathrm{supp}\subseteq s\), allowing collisions. The tagged output is
\[
 (y,p)\longmapsto\sum_{\gamma(j)=p}\beta_{e(j)}U_j(y)
\]
from input \(\sum_i\beta_iT_i\). Each site tests whether it sees an input in the support of a selected block \(T_{e(j)}\) locally equivalent to \(x\). If there is such a \(j\), it is unique by the block property and injectivity of \(e\). Multiply its factor by the test \(N.\mathrm{rel}(a,p,\gamma(j))\). Use zero if no such index exists. On every \(x\) where \(T_i(x)\ne0\), all detectors select the corresponding \(j\), or all reject if \(i\) was discarded. The product of the output tests is exactly \(1_{p=\gamma(j)}\) by separation and the support condition on \(N\). Now sum over \(x,i\). This avoids choosing a distinguished site and the old split on constant versus nonconstant output tuples. In the original type \(J\) has no finite instance provided. Derive it from \(e\) and finite \(I\) before summing. Neither construction requires finite \(Y\), which matters before passing to price comparisons.

**Exact price consequence.** If all \(T_i=T\) in the folding problem, put \(D(p)=\sum_{\gamma(i)=p}\beta_i\). Folding costs at most \(\mathrm{val}(L,T)+\mathrm{val}(N,D)\) when \(Y\) is finite, \(R\) is bounded at \(v\) and a FlexPrice is supplied. If the \(U_i\) are locally disjoint blocks and each restricts back to \(T\) over that same ring, extraction supplies the reverse inequality for \(N.\mathrm{supp}\subseteq s\). Thus the price of the sum is exactly the displayed expression. For independent choices \(I=\prod_{a\in s} I_a\) with nonempty finite alphabets, unit coefficients and the local factor at \(a\) depending only on \(i_a\), take \(N\) to be the product of the individual site atoms and \(\gamma\) the identity. Then \(D=1\) and the folding overhead vanishes by [val_one](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Basic.lean#L141). A genuine shared tag can require positive width. This gives a precise test for when local choices alone suffice. It does not make an arbitrary correlated report free.

### A support bound for every FlexPrice, including sparse views

There is a stronger price consequence even when no exact integral factorization was supplied. The [warning in View.Pure](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Pure.lean#L12) matters here. On the three pairs \((0,0),(0,1),(1,1)\) with the row and column visible at distinct sites, the values \(1,2,1\) are pure over \(\mathbb Q\) via row factors \(1,1/2\) and column factors \(1,2\). They all have 2-adic norm at most 1. No integral pure factorization gives them, since the two diagonal units force the scalar and every appearing row and column factor to be units. A full layout would also contain the missing corner with value \(1/2\). The following argument still gives a price inequality on such partial supports.

Let \(p\) be any [FlexPrice](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean#L37), \(L,M\) layouts on finite \(X,Y\), \(T:X\to K\), and \(F:X\times Y\to K\) pure on \(L\times M\). Put \(U(y)=\sum_xT(x)F(x,y)\). Then
\[
 \left(\forall x,y,\ T(x)\ne0\ \Longrightarrow\ v(F(x,y))\le1\right)
 \quad\Longrightarrow\quad p.\mathrm{val}(M,U)\le p.\mathrm{val}(L,T).
 \tag{5}
\]
The hypothesis checks the kernel only on active source rows. It still checks every output column. The proof uses product powers, the original globally bounded kernel law and a fixed finite control alphabet. No Fold, direct sum law, valuation ring or integral restriction theorem is needed.

1. The zero source or zero output cases follow from val_eq_bot. Otherwise both formats are inhabited. Fix \(F=c\prod_{a\in s}f_a\) with the given local factors. If \(s\) is empty the constant kernel is bounded globally and (5) follows immediately.
2. For \(\ell\ge1\) put \(n=2^\ell-1\). At site \(a\), the product \(d_a=\prod_{j=1}^n f_a(x_j,y_j)\) takes at most \((n+1)^{|X||Y|}\) values. A multiplicity function on \(X\times Y\) determines that product by commutativity. Hence the tuple of local products has at most \(|A|^\ell\) possibilities, where \(A\) is one fixed alphabet of size \(2^{|s||X||Y|}\). Choose an injection of the product of these ranges into \(A^\ell\), once for this \(\ell\).
3. Supply \(T^{\otimes n}\) together with \(\ell\) copies of the fixed [shared tensor](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L220) on \(s\) with alphabet \(A\). Each site \(a\) sees its own control string. Its local factor checks that the string is a valid code and that the decoded coordinate at \(a\) is the product \(d_a\) computed there. One fixed site also multiplies by \(c^n\prod_{a\in s}d_a\) computed **from the decoded tuple** if its norm is at most one, and by zero otherwise. On invalid strings the local factor is zero. The resulting product kernel is pure and bounded for *all* control assignments, including inconsistent strings, since the scalar is clipped at one site.
4. Summing against the shared tensors leaves just synchronized strings. For fixed source and output words there is exactly one accepting synchronized string before clipping. Whenever the input word has nonzero coefficient the scalar is \(\prod_j F(x_j,y_j)\) and passes the norm test. Thus the contraction is precisely \(U^{\otimes n}\) by the finite product-of-sums identity. There is no characteristic-dependent multiplicity.
5. Write \(B\) for the real value of that fixed shared tensor, which has a nonzero entry. By [val_tpow and val_tmul](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Basic.lean#L234),
\[
 (2^\ell-1)\big(p.\mathrm{real}(M,U)-p.\mathrm{real}(L,T)\big)\le \ell B.
\]
The elementary estimate \(2^\ell\ge\ell^2\) for \(\ell\ge4\) now suffices. In particular this proof does not require an explicit logarithmic formula for the cost of the tag.

A geometric variation replaces the common label by separate binary [wires](../../L37/port-source/work/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L212) to a chosen site \(a_0\). For each \(a\ne a_0\), encode \(d_a\) in \(\ell |X||Y|\) bits. Check each string at \(a\), read the other ends at \(a_0\), compute \(d_{a_0}\) there and use the same clipped scalar. The finite overhead is then at most
\[
 \ell |X||Y|\sum_{a\in s,\ a\ne a_0}
        p.\mathrm{real}(\mathrm{wireLayout}(a,a_0),\mathrm{wire}(\mathrm{Bool},K)).
\]
For a plane price with the calibrated wire law, the sum becomes \(\log 2\) times the sum of the corresponding two-point widths. The hub may be chosen to minimize it. This variation is optional and makes the geometric cost visible before taking powers.

**View consequences.** In [cost_mul](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/API.lean#L143), replace the integral multiplier by a \(K\)-pure function \(m\) on \(V\) with \(v(m(x))\le1\) whenever \(T(x)\ne0\). Use [comap_encode](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Push.lean#L175) and [Pure.exists_extend](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Pure.lean#L104) to extend \(m\) to a pure function \(m'\) on \(V.\mathrm{layout}\) using [pure_view_iff](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Pure.lean#L162). An active entry of \(V.\mathrm{expand}(T)\) has an active original contributor, so \(m'\) is bounded on those entries. On the layout use (5) with kernel \(m'(z)1_{z=z'}\). Expansion commutes with this multiplication by the fiber-sum formula. Thus
\[
 p.\mathrm{cost}(V,Tm)\le p.\mathrm{cost}(V,T).
\]
It is enough to test the multiplier at labels for which the **sum over their entire encoding fiber** is nonzero. If the multiplier has fixed norm \(v(b)>0\) on those fibers, normalize by \(b\) and apply the same result to its reciprocal on the output, using pointwise inversion with \(0^{-1}=0\). Purity is preserved because inversion is multiplicative in a commutative field. The reverse product recovers the original expansion even on canceled fibers. Consequently the exact difference is \(\log v(b)\) for a nonzero expansion, with both costs bottom otherwise.

The same argument gives the active-source form of [cost_append](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/API.lean#L148) by starting from \(T\otimes1\) on \(V\) times the target layout's view. A nonempty target contributes zero by val_one, while an empty one gives bottom. Push along \((x,z)\mapsto(f(x),z)\) for cost_kernel_image, and take \(f=\mathrm{fst}\) for cost_kernel as in [the restriction identities](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Restrictions.lean#L174). For the mixed kernel the condition is \(v(k(x,y,z))\le1\) for all \(z\) whenever \(T(x,y)\ne0\). No condition on unused rows or on the scalar ring away from these entries is necessary. The strengthening is useful at nontrivial absolute values. A cold price already has the trivial bound on all scalar entries.

These arguments only license new **price** inequalities from the weaker support conditions. They do not convert an arbitrary sparse factor into an integral one-shot kernel. For a drop-in replacement keep the exact original restrictions and explicit bounded-subring assumptions, specializing the stronger estimate to them if desired. The proofs of the view transport laws still precede this strengthening, and need no later price module.

### The concrete sector comparison can pay a combined score

The sole outside user of cost_kernel_image in the inspected graph is [Transform.cost_piece](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Comparison.lean#L68). Here is a direct payoff of (5). Retain the finite types, map \(\phi\), kernel purity, coefficient identities, support finiteness and local data in [Transform](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Transform.lean#L63). In a **new** comparison theorem one may replace its fields hv and hscore simultaneously by the single hypothesis
\[
 a.\mathrm{coeff}(l,d)\phi(U(l,d,e,j))\ne0
 \quad\Longrightarrow\quad
 b.\mathrm{score}(e)+\log v(\phi(U(l,d,e,j)))
       \le a.\mathrm{score}(d)+\eta .
\]
The old fields imply this by nonpositivity of the second term. The combined hypothesis allows positive log norm when the score decreases, and can use negative log norm to compensate for a score increase. It leaves unused entries unconstrained.

Indeed, for the piece indexed by a source total \(d\), with \(m\) target blocks each of length \(n\) and degree \(e\), multiply the \(mn\) kernel entries as in [the original purity computation](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Comparison.lean#L57), then apply \(\phi\) directly into \(K\). On every nonzero source row the product kernel either vanishes or each of the combined hypotheses applies. Summation using [sum_deg and additivity of the scores](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Transform.lean#L135) bounds its log norm by
\[
 D=a.\mathrm{score}(d)+mn\eta-m\,b.\mathrm{score}(e).
\]
If there is no active nonzero product then that piece vanishes. Otherwise divide the whole pure product kernel by a maximizing active nonzero entry. The strengthened cost_kernel_image applies with bound one. Restore that scalar with cost_smul. This proves
\[
 p.\mathrm{cost}(\mathrm{dstView},\mathrm{piece}_d)
    \ \le\ a.\mathrm{cost}(p,mn,d)+\uparrow D.
\]
There is no need for a scalar of norm exactly \(e^D\). Substitute the last inequality at [the final comparison in pick](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Comparison.lean#L119). The two scores now cancel by the [sector rate definition](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Defs.lean#L80). The same finite sector counts and limiting argument yield \(b.\mathrm{pressure}(p)\le a.\mathrm{pressure}(p)+\eta\). Finiteness of the active source degrees still uses the separate support hypothesis hfin. In this generalization the original unscored cost_piece inequality and the original separate score inequality need not hold individually.

A normalization check uses a row degree coordinate \(d_i\) and a nonzero field scalar \(z\). Replace each coefficient by \(z^{d_i}\) times itself and subtract \(d_i\log v(z)\) from its score. A whole sector at total degree \(d\) is multiplied by \(z^{d_i}\), so every nonzero rate and the pressure are unchanged exactly. This also follows from the combined bound in both directions with \(\eta=0\) via the degree-preserving kernel. The latter factors as the local equality tests on the degree legs times a power at one row site. Conversely a separate global bound on the scalar map would exclude multiplication by \(z\) in one direction whenever \(v(z)\ne1\). This is an extension to a consumer, separate from the exact-interface repairs above.
