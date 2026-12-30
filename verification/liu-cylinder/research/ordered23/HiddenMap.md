# How long does the orientation stay useful?

Nick proposed carrying the ordered third factor through reduction. This map, developed with Carl (OpenAI Codex), incorporates the successive-reading argument in the note Nick supplied. It distinguishes two ways to use a sign. The direct calculation has one output. The mirror method aims to produce many outputs and a large gain through a pulse.

**Main result.** With independent labels for the visible digit and the hidden sign, one packed low and one signed output, the exact normalized gain is $\Delta w\log 2$ when both destinations coincide. At zero source width it is $\log(2)/100$. This proves a price identity. A positive witness still needs admissibility and a product-formula price. A binary word alone also fails the much stronger mirror test for $q>2$ with a common decoder.

## 1. Direct route for the splitting field of the cubic

| Question | Lean result | What it buys |
|---|---|---|
| What does order preserve? | [cyclic_separation, shared, only_two](Oriented23.lean) | The two cyclic readings are $+9,-9$, distinct if $18\ne0$. Every power reading is $B_j$ times the reading at 2. Over an integral domain the entire sequence has at most two choices across ordered triples. |
| Can a low be too small? | [code_bound, large_signal](comparison/OrientationCost.lean) | A profitable admissible family has a positive width increase somewhere with more than $q$ full integral values. |
| Can destination knowledge ruin that count? | [after_residue](comparison/OrientationLift.lean) | For at least one low, even adding its residue to the initial view must leave its full signal unavailable at its destination. |
| Can an ordered sign survive that test? | [packed, packed_card](comparison/OrientationLift.lean) and [sourced, sign_price](comparison/OrientationGain.lean) | Yes, on a product of free labels. It has $2q$ values, a real source, and strictly positive residual price at a positive width gap. |
| How much survives the charge? | [colocated, ordered_gain, ordered_witness](comparison/OrientationTest.lean) | A fixed amount survives with one output. The last theorem feeds the exact data into [Above](comparison/Margin.lean) conditional on admissibility and [OnePrice](comparison/SinglePrice.lean). |

Let $Q$ be the digit prime, $q$ its residue cardinality, $\alpha$ its chosen element with zero residue, and $r$ its representative map. These digits are separate from the varying primes in the [determinant calculation](README.md). On labels $(A,\epsilon)\in\mathbf F_q\times\{-,+\}$ use

$$x=r(A)+\alpha d\,s(\epsilon),\qquad s(\epsilon)=\pm9,\qquad d\ne0.$$

Reduction gives $A$. Subtract $r(A)$ and cancel the nonzero factors to recover the sign from the full value. The identity $x-\alpha d\,s(\epsilon)=r(A)$ also explains which difference is recoverable for free. These labels let the order vary independently of $A$ by design. The proof does not produce independent Frobenius orientations at arithmetic primes. Fixing a convention for the root order matters. A sign change under reversal of the power frame differs from choosing one of the two cyclic shifts. See [OrderedRead](OrderedRead.lean) and [Primes/Digit/Residue](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Residue.lean#L32).

Write $U$ for the convex hull of the source sites with zero, $u$ for the destination and $\Delta w=\mathop{\mathrm{width}}\nolimits(U\vee[0,u])-\mathop{\mathrm{width}}\nolimits(U)$. A centered view includes the whole label at zero. Holding a reading permits local deterministic computation and convex interpolation. For any injective encoding of **all** independent pairs $X\times D$, give the source the full signal and the destination $X$. Revealing the full signal there increases any supplied centered cold price by exactly $\Delta w\log|D|$. This follows by splitting the two product views. Positive cost proves that closure had not already recovered the reading. See [exact_hidden](comparison/OrientationGain.lean), [Label/Holds](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Holds.lean#L16), [Label/CenteredPrice](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/CenteredPrice.lean#L105) and [Label/Reveal](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Reveal.lean#L28).

Now give the initial source all label information. Place one low residue and the final tuple at the same site $u=(1/100)\,\mathrm{axis}$. If together they recover the label, then for $X=\mathbf F_q$ and $n>0$ the exact ledger is

$$n g=\Delta w\log(q|D|)-\Delta w\log q=\Delta w\log |D|.$$

The first term uses the two prices on complete copies, whose costs agree for every supplied pair. The second is the actual low charge. One shared sign diluted over $n$ outputs gives only $\Delta w\log 2/n$. A full independent sign vector recovered jointly would give $\Delta w\log 2$ per output under these same assumptions. No construction of an admissible vector of this kind is assumed. See [Comparison/Charge](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Charge.lean#L17) and [Comparison/Gain](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Gain.lean#L39).

More generally, any finite code $C_j$ available on low $j$'s cell which completes the information at its destination obeys, for compatible prices and admissible data,

$$ng\le\sum_j\Delta w_j(\log|C_j|-\log q).$$

The code can use a different alphabet at each low. If all lows can already be completed by their own residues, the right side vanishes. This gives the [after-residue test](comparison/OrientationLift.lean) even with other side information.

**What to prove next for the single low.** At source cell zero the output is the signed integer itself. For the proposed frequency band and a uniform size parameter, check the weighted angular allowance, cardinals, reciprocal frequency and height. Then show every good spectral test sends that sign through level $m$ at every momentum with horizontal component 1. Its low premise only certifies level 1 for the full packed signal under the specified frequency and gap restrictions. Algebraic cancellation of $\alpha d$ in the integers gives no such implication in an arbitrary test. Check [Comparison/LowSignal](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/LowSignal.lean#L93), [Comparison/TagTest](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/TagTest.lean#L26) and [Comparison/Gain](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Gain.lean#L52). A proof for all relevant scales would still need an independently supplied product-formula price. The conditional [single_price](comparison/SinglePrice.lean) already gives a different route from that price for large enough $q$.

## 2. OpenAI's many-lane route

Here $Y$ is the hidden **word** and $b=Y\circ\pi^{-1}$ is its permuted output. A free binary sign in the direct construction need not work as this word.

1. OpenAI allows the full label $(Y,\pi,A)$ and uses the pair $(r(Y), r(A)+\alpha r(Y))$ in each lane. The low residue reveals $A$. The difference between the full input and $\alpha$ times the leading input is exactly $r(A)$. See [Resonance/Integration/Foundation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Integration/Foundation.lean#L42) and [Resonance/Integration/Digits](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Integration/Digits.lean#L147).
2. Copying $A$ costs exactly the stated toll at the start. The common product factor cancels when comparing two reveals. The construction controls the **difference** after extension with loss $n/B^{120}$. See [Resonance/Integration/Realization](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Integration/Realization.lean#L177) and [the extension estimates](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Integration/Realization.lean#L212).
3. Their controlled-vector argument takes powers and selects **some** histogram with high price. Words with that histogram can be paired through actual permutations. Counting a large histogram alone gives no price lower bound. See [Reflection/Mirror/TwistControlled](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/TwistControlled.lean#L70), [Reflection/Mirror/TwistMatching](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/TwistMatching.lean#L94) and [Reflection/Mirror/Bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/Bound.lean#L65).
4. At the mirror, $Y$ is already available. The point $(-1,1)$ lies in the input cell by weighting $(-W,0),(W,W),0$ with $2/W,1/W,1-3/W$. The new cost measures how hard it is to reveal $b$ there. See [tip_mem and pair_code](comparison/MirrorCode.lean) and [Resonance/Secant/Spec](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Secant/Spec.lean#L26).
5. A successful mirror feeds saturation, with pulse and scale hypotheses. Propagation uses a tag for a multiple of the full output and a separate freely readable difference at **every** digit precision. Their prescribed low depth is $10k$, unlike the direct calculation above. See [Resonance/Propagate/LowSpec](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/LowSpec.lean#L29), [Comparison/DigitCircuit](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/DigitCircuit.lean#L33), [DigitSum/Carry](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Carry.lean#L155) and [DigitSum/UnboundedGain](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/UnboundedGain.lean#L22). The large lane requirement below is compatible with taking sufficiently many lanes after the other data are fixed.
6. A price satisfying the product formula is a further input to the field comparison. Consult [Price/Global](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Global.lean#L13), [Price/Height/Close](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Close.lean#L18) and [Price/Envelope/Close](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Close.lean#L44). The present calculation supplies no independent replacement for it.

### Necessary capacity

Use natural logarithms. For OpenAI's setup with prime $q$, parameters $B,W=B^{5000}$, finite nonempty labels and a supplied cold price $J$, write

$$c=(\sqrt2-1)/2,\quad w=(\sqrt2+\sqrt{(W-1)^2+1}-W)/2,\quad T_* = n(c\log q-B^{-110})/w.$$

The [cone and triangle calculation](comparison/MirrorCone.lean) gives $c\le w\le c+1/(2(W-1))$. For each input $y$ let $S_y$ be the set of attainable **distinct output words** for that input. Among them choose a largest set of size $M$. Encode the index within each set using the same $M$-letter alphabet. The input is free at the mirror, so this suffices to decode. Under the mirror budget, for $n>0$,

$$\log M\ge T_*,\qquad n\log q-\log M\le 10n/B^{110},\qquad n\ge B^{110}\log(q)/10.$$

The last inequality uses the preserved sum to recover one missing coordinate. At least one rich input uses every residue. For $q>2$ even independent signs in every lane fail if the word uses a common binary decoder across those lanes. That decoder can vary with the label. Lane-dependent coefficients producing different alphabets need their own count. See [ranked and drop_one](HiddenRange.lean), [capacity, rich_fiber and lanes](comparison/MirrorLimit.lean) and [all_digits and binary_excluded](comparison/MirrorAlphabet.lean).

### Successive readings from Nick's note

**Written counting argument.** On one maximizing input choose $b$ uniformly among its $M$ attainable words. Let $Z_i$ be deterministic readings of $(Y,b)$. If $m_z$ words give the full tuple $z$, then

$$T_*\le\log M=\sum_i H(Z_i\mid Z_{<i})+\sum_{z:m_z>0}(m_z/M)\log m_z.$$

Indeed the successive conditional probabilities multiply to $m_z/M$. Average their negative logs and add the last term. A reading constant in every previous group contributes zero. At most $K$ joint readings leave some group of at least $\lceil e^{T_*}/K\rceil$ words. For input counts $h_a$, $M\le n!/\prod_a h_a!$ by counting all distinct arrangements of that maximizing word. Restricting permutations to blocks gives the product of the corresponding within-block bounds. These entropy and multinomial statements are paper arguments.

**Lean price argument.** For an earlier tuple $a$ already held at the mirror in an enlarged view, let $M(u\mid Y,a)$ count the largest number of distinct next readings at fixed $(Y,a)$. If $a,u$ are determined by $(Y,b)$, [after_read](comparison/MirrorChain.lean) bounds the actual next centered price increment by $w\log M(u\mid Y,a)$. There is no mirror lower-bound assumption in this upper bound. Under the mirror budget, [partial_price](comparison/MirrorChain.lean) also gives

$$\Delta J(a)\ge w\big(T_*-\log M(b\mid Y,a)\big).$$

Here $\Delta J(a)$ is measured from the original view. Different stages can have different maximizing groups. No equality between Shannon entropy and centered price is used. An independent derivative requires a source and a price for obtaining it unless it can already be computed from the pair.

### A sufficient price test

[compare, with_aux and sufficient](comparison/OrientationJoint.lean) go in the opposite direction. Let $W_0$ be OpenAI's [reference view](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/Spec.lean#L24) on **all** words and permutations. Choose any independent finite nonempty auxiliary label set with view $U$. Write $V^+$ for the candidate view after its output is copied to the mirror. For fixed parameters and price, for every sufficiently large $n$, the following suffice for the candidate's mirror budget.

- Choose a map from reference labels times auxiliary labels to candidate labels. It need not be onto.
- After pulling $V^+$ back along this map, recover the reference and auxiliary views at their prescribed sites and hold the reference permuted word at the mirror.
- Bound the candidate's **whole** starting price by $J(W_0)+J(U)+n/B^{120}$.

Restriction cannot increase centered price. The pulled-back final price covers the reference reveal plus $J(U)$. Subtract the initial bound and the auxiliary cost cancels exactly. The local Lean port's FieldTarget.AxisMirror.mirror supplies the reference bound. This argument allows any auxiliary cost that occurs on both sides. An encoding of one large fiber alone need not recover the reference view.

## 3. Order of future tests

1. Specify which labels are genuinely free, which transform together, what the destination knows and how the reading is acquired. Collapse functions of a shared sign before counting.
2. For the direct construction, attack the universal tag on the single signed output first. A failing good test would reject this candidate even though the price is positive.
3. For a mirror variant, keep the sign as a possible auxiliary label. Seek a separate source of many distinct residues. Bound conditional counts on each preserved block before trying the reference-view comparison. If that succeeds, check the pulse, all digit differences, physical heights and tag.
4. Keep the [residual numerator problem](README.md) separate. No new lower bound on valuations after denominator cancellation follows from these prices.

## Verification and attribution

The parent [ordered23 scope](../../../lean437/scopes/ordered23.json) contains 14 independent arithmetic modules, including Oriented23 and HiddenRange. The [supplement](comparison/README.md) uses the local 4.37.0 port and additional project dependencies. [Source hashes](comparison/OrientationSources.tsv), [external imports for this addition](comparison/OrientationImports.txt), [dependency walk](comparison/OrientationWalk.lean) and [audit](comparison/OrientationAudit.txt) record the local checks. The GitHub arithmetic scope omits these supplemental imports. The 37 selected proof roots include conditional results. An axiom audit does not discharge their hypotheses.

OpenAI source links above refer to the cited math revision. The port and the adaptations of the price, geometry and mirror arguments use the [Apache 2.0 license](comparison/UPSTREAM-LICENSE.txt). The successive-reading proposal and finite counting observations came from the conditional mirror readings note supplied by Nick. The Lean arguments here use conditional ranks, product prices and the stated comparison hypotheses.
