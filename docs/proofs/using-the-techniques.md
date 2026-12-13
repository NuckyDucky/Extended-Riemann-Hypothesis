# How I use the reciprocal lift, Super Zeta and the prime cylinder

At $853$ I have four primes with weight $+1$ and two with weight $-2$. Add them up and I get zero. Have I found a zero of my signed prime sum? I can settle that question with one integer comparison.

~~~math
541\cdot577\cdot601\cdot673=126259078261
    < (829\cdot853)^2=500042736769.
~~~

The log weight survives. In the degree-24 field my score is $8\log(126259078261/500042736769)\simeq-11.010860766$. The sextic has already changed sign at $829$. I’ll show you how to get both answers, then use the very same primes to measure the contribution of distant pairs.

![Two signed prime sums against the integer cutoff. The sextic crosses zero at 829 and the degree-24 score at 853. The common window covers the 48 cells from 829 through 876.](../figures/cylinder-signs.svg)

The horizontal coordinate is the integer $m$ in $m/2<p\le m$. The two vertical scales differ. Each sum uses natural logarithms. In the older convention $x/2\le p<x$, use $m=\lceil x\rceil-1$, so the step labeled $829$ starts **just after** $x=829$. The dashed line is the mean from the [preceding block](#three-measurements-on-one-window).

Run the [example](../../tools/erh_examples.py) from the root of this checkout with Python 3.11 or newer. The second command prints the changes in the figure.

~~~sh
python -B tools/erh_examples.py
python -B tools/erh_examples.py --start 817 --stop 881 --events
~~~

For the [interactive version](cylinder-lab.html), download the HTML file and open it in a browser. The code counts roots modulo each prime by direct substitution. Try small windows. The counts, matrix inversion and products use integers. The height and the weighted sums are numerical examples.

**Jump to a calculation** · [Dottie height](#what-the-marked-dottie-orbit-gives-me) · [Pole and odd samples](#what-to-subtract-from-super-zeta) · [Root sums](#reading-the-pole-from-the-roots) · [Recover the Dottie number](#recovering-the-dottie-number-with-the-real-root-hidden) · [Paint](#how-to-keep-the-gaussian-reading-while-painting-a-point) · [Places at 73](#two-places-at-73) · [Cubic primes](#which-primes-survive-the-change-of-field) · [Matrix](#how-i-read-twelve-classes-from-three-quaternions) · [Powers](#how-to-remove-powers-without-losing-a-prime) · [Window](#three-measurements-on-one-window) · [Two radicals](#why-i-use-two-radicals-at-853) · [Field theorem](#the-nonidentity-commutator-test) · [Twelve channels](#what-becomes-of-the-twelve-channels)

## How the order of two exponentials gives the fold

I keep one logarithm $L$ and both stages $E_\pm(z)=\exp(\pm Lz)$. The first step from $(1,1)$ is $(e^L,e^{-L})$. The second step at $L=\log 2$ gives $(\sqrt2,1/4)$. The two orders have already separated.

There is a way to pass a whole orbit from one order to the other. Write $R_+=E_+\circ E_-$ and $R_-=E_-\circ E_+$. Then $E_+\circ R_-=R_+\circ E_+$. Apply $E_+$ to every point of an $R_-$ cycle. Applying $E_-$ to the result gives the original cycle advanced by one place. That shift is a bijection on the cycle, so the transfer keeps its primitive period. [Paired returns](../../lean/SuperZeta/Reciprocal.lean) · [Recovering the order](../../stable-ports/lean/SuperZeta/SignWords.lean) · [Weighted turn words at 73 and 89](../../validation/quaternion-place-paths/ordered-turn-words.md)

At a fixed pair put $U=LQ$ and $V=-LP$. Each scalar return has multiplier $UV$. Here is one way to locate the fold by hand. Solve $d=\cos d$ in $(0,\pi/2)$ and take

~~~math
L=i e^{-\sin d},\qquad P=e^{\sin d+id},\qquad Q=\overline P.
~~~

Then $LQ=\sin d+id$ and $-LP=\sin d-id$. Their product is $\sin^2 d+d^2=1$. This puts the fold near $0.509864i$ in the $L$ plane. The [fold proof](../../lean-ideal73/SuperZeta/Dottie.lean) gives the curvature as well.

## What the marked Dottie orbit gives me

I hold $y=0.509892982511772$ fixed and compare $iy$ with $\pm x+iy$, where $x=4.749479070945369\times10^{-8}$. The [interval replay](../../verification/dottie-height/README.md) checks the marked orbits and winding. With primitive scalar periods $320$ the [ordered pair returns after 640 updates](../../lean-ideal73/DottieMarkedHeight.lean). For 320 occurrences of one stage, the accumulated log ratio of the parameter magnitudes is

~~~math
\Delta=320\log\frac{|x+iy|}{y}=160\log(1+(x/y)^2).
~~~

I ask when $e^{iT\Delta}$ first completes a positive turn of $2\pi$ radians. The answer is $T_D=2\pi/\Delta\simeq4526119322477.945393$. Keep extra digits in the logarithm. My example uses 55-digit decimal arithmetic. The [inverse height rule](../../lean-ideal73/DottieHeightTransport.lean) gives the flank back. A height tells me where to measure. To exclude a zero I still need a region containing the input and a bound on the reading there.

## What to subtract from Super Zeta

Allow complex $L$ and impose $UV=1$. The [signed cosine equation](../../lean-ideal73/SuperZeta/Quartet.lean) is $u=\pm\cos u$ for $u=(U-V)/(2i)$. Opposite roots give the same square. My [unit spectrum](../../lean-ideal73/SuperZeta/UnitSpectrum.lean) uses the real square once and the conjugate pair of squares at each positive quartet level. The original proof identifies the sum on $1/2<\Re s<1$. [Analytic continuation of the sum](../../verification/cylinder-channels/comparison/source/OddConvergence.lean#L83) gives the equality for every $\Re s>1/2$.

On the negative ray I divide $\cosh^2\sqrt t+t$ by $\cosh^2\sqrt t$. The logarithm of the quotient gives the [Mellin correction](../../lean-ideal73/SuperZeta/Reference.lean) $J(s;1)$. Each squared cosine zero $[\pi(n+1/2)]^2$ occurs twice in the reference determinant. Thus, initially for $\Re s>1/2$ in the reference sum,

~~~math
2\sum_{n\ge0}[\pi(n+1/2)]^{-2s}
=2(2/\pi)^{2s}\sum_{n\ge0}(2n+1)^{-2s}
=2\pi^{-2s}(2^{2s}-1)\zeta(2s).
~~~

This is the continued difference $C(s)=\mathcal Z(s;1)-J(s;1)$. At the first positive half-integer, $2s=1$. The ordinary zeta pole has residue one in the $w$ coordinate, and $w-1=2(s-1/2)$. Therefore

~~~math
\lim_{s\to1/2}(s-1/2)\,C(s)
=\frac{2}{\pi}\cdot\frac12=\frac1\pi.
~~~

Adding the entire function $J$ leaves the same residue for $\mathcal Z$. The usable number here is the residue. My finite odd half-integer samples begin at $3/2$. [Original pole calculation](../../lean/SuperZeta/Reference.lean#L209) · [Full and corrected limits](../../verification/cylinder-channels/comparison/source/OddHalf.lean)

Let $r=1/\pi$ be that first reading. Now I can use the residue to normalize the next one. The example sums $16r^3\sum_{k=0}^{N-1}(2k+1)^{-3}$ for $N=100000$, giving $C(3/2)\simeq0.5427545144$. By the integral test the omitted sum with its prefactor is at most $4r^3/(2N-1)^2$, about $3.23\times10^{-12}$ before floating-point roundoff. Dividing by $14r^3$ gives $\zeta(3)\simeq1.2020569032$. This calculation uses the reference spectrum directly.

* **Check a normalization.** At $s=2$ the reference contributes $30\zeta(4)/\pi^4=1/3$. Add [the integer value](../../lean-ideal73/SuperZeta/MellinContinuation.lean) $J(2;1)=3$ to get $10/3$.
* **Read an odd zeta value.** At $s=3/2$ multiply $C(3/2)$ by $\pi^3/14$ to recover $\zeta(3)$. The next two multipliers for recovering $\zeta(5)$ and $\zeta(7)$ are $\pi^5/62$ and $\pi^7/254$.
* **Test an ordinary zero.** For $0<\Re s<1/2$ the factor of $\zeta(2s)$ never vanishes, so $C(s)=0$ detects the ordinary zero at $w=2s$ with its multiplicity. For the separate [cumulative-count theorem](../../verification/quartic-kernel/source/QuarticHeightAssembly.lean), supply arbitrarily high checkpoints, a finite set containing **every** ordinary strip zero through each absolute height and equality of each set’s total cardinality with the cardinality on the critical line. Then `spectral_matches_on_line_of_cofinal_counts` puts every such spectral match on $\Re s=1/4$. The three [marked-height samples](reciprocal-constructions.md#eleven-simple-critical-line-zeros-in-the-three-height-windows) cover eleven zeros in those windows.

I can go the other way too. After subtracting the first $n$ upper-root terms from $J(1/4+iT;1)$, the remainder divided by the next term tends to one. In a height increment $h$ that term changes by $\exp(2h\arg u-2ih\log|u|)$. Its size gives the angle. To keep the full phase I take the derivative of the limiting ratio $G(h)$ at zero. Then $G'(0)=-2i\log u$ and $u=\exp(G'(0)/(-2i))$. [Limit and recovery rule](mellin-root-peeling.md) · [Recursive recovery](../../stable-ports/lean/SuperZeta/MellinRootPeeling.lean)

## Reading the pole from the roots

I can read the same $1/\pi$ from the roots themselves. The [unordered sum](../../verification/cylinder-channels/comparison/source/OddBoundary.lean#L52) diverges at $1/2$, but the contribution from the new pairs each time I double the number of levels tends to $2\log 2/\pi$.

Write $d$ for the real Dottie root. In this calculation I index from zero, so $v_n=x_n+it_n$ is the first-quadrant root at [level $n+1$](../../lean-ideal73/SuperZeta/UnitSpectrum.lean#L17). Put $b_n=\pi(n+1/2)$. At $1/2$ the two squared roots contribute $p_n=1/v_n+1/\overline{v_n}=2x_n/(x_n^2+t_n^2)$. Let $P_N=d^{-1}+\sum_{n=0}^{N-1}p_n$. The [two cutoff limits](../../verification/cylinder-channels/comparison/source/OddCutoff.lean#L68) tell me what I keep by subtracting two prefixes and what I keep by subtracting a logarithm.

~~~math
\frac{P_{2N}-P_N}{2\log 2}\longrightarrow r=\frac1\pi,
\qquad P_N-2r\log(\pi N)\longrightarrow a+J(1/2;1).
~~~

Here $a=2r(\gamma+2\log 2-\log\pi)$ is the [constant term of the corrected function](../../verification/cylinder-channels/comparison/source/OddFinitePart.lean) after I remove $r/(s-1/2)$. The $\pi$ inside the logarithm matches this choice of coordinate. So the two corrected coefficients give me $\gamma=a/(2r)-2\log 2+\log(1/r)$.

I can also subtract the reference pair **at each level**. Using principal complex powers, I get

~~~math
J(s;1)=(d^2)^{-s}+\sum_{n=0}^{\infty}
\left[(v_n^2)^{-s}+(\overline{v_n^2})^{-s}-2(b_n^2)^{-s}\right],
\qquad \Re s>0.
~~~

The [differences are summable](../../verification/cylinder-channels/comparison/source/OddDifference.lean#L92) even at $s=1/4+it$. I can [evaluate the correction there](../../verification/cylinder-channels/comparison/source/OddRelative.lean#L83) while the uncorrected series diverges. At $1/2$ put $J_N=P_N-\sum_{n=0}^{N-1}2/b_n$. The [tail bound](../../verification/cylinder-channels/comparison/source/OddHalfBracket.lean#L96) gives $J_N-(\pi+4)/(\pi^2 N)\le J(1/2;1)\le J_N$ for $N\ge1$.

Try [the calculation](../../verification/cylinder-channels/comparison/half_example.py) from the repository root.

~~~sh
python -B verification/cylinder-channels/comparison/half_example.py 4096
~~~

I get $0.289888984642\le J(1/2;1)\le0.290065643518$. The last 2,048 pairs divided by $2\log 2$ give about $0.31825348$, compared with $1/\pi\simeq0.31830989$. Python encloses the finite terms with outward rounding. Lean supplies the tail bound and the limits.

## Recovering the Dottie number with the real root hidden

I used $d$ to locate the fold. Can I get it back if you hide that entry? Try one of three experiments. I use $u_k=v_{k-1}$ here, so $k=1$ means the first nonreal level.

### Give me the first two blocks

Keep the first $2N$ levels. I use the second block to measure the scale of the first. Write $u_k=x_k+it_k$ and $r_k^2=x_k^2+t_k^2$.

~~~math
q_N=\frac{\sum_{k=N+1}^{2N}2x_k/r_k^2}{\sum_{k=N+1}^{2N}2/k},\qquad
S_N=\prod_{k=1}^N\frac{k^2}{q_N^2 r_k^2}.
~~~

In the original units $q_N$ approaches $1/\pi$ from below. At $N=32768$ the exact harmonic denominator makes the error about 1,500 times smaller than using $2\log 2$. The [sign and bound](../../verification/cylinder-channels/comparison/source/OddIntegerBand.lean) hold for every $N\ge1$. The improvement factor is from that run.

Why does this product work? Shift the reference from $\pi(k-1/2)$ to $\pi k$. The new [paired sum](../../verification/cylinder-channels/comparison/source/OddIntegerSeries.lean) reaches past zero. Its derivative vanishes there. The derivative of the real term contributes $-2\log d$, so the other terms have to contribute $2\log d$. This gives the [product](../../verification/cylinder-channels/comparison/source/OddDottieProduct.lean) $\prod_{k\ge1}(\pi k)^2/r_k^2=d$. Replacing $\pi$ by $1/q_N$ gives $S_N$. I need the quantitative band estimate because I use that replacement $N$ times.

Now multiply every coordinate by $1000$. The measured $q_N$ divides by $1000$, the radii multiply by $1000$, and **the same answer survives at every cutoff**. The [real-scale theorem](../../verification/cylinder-channels/comparison/source/OddScaleFree.lean) gives a finite enclosure even when I have no idea what common nonzero real factor you used.

~~~sh
python -B verification/cylinder-channels/comparison/integer_example.py 32768
python -B verification/cylinder-channels/comparison/dottie_product.py 4096
python -B verification/cylinder-channels/comparison/root_only.py 2048 --scale 1000
~~~

The generator uses $\pi$ to construct the boxes. The last estimator sees only the ordered blocks. Its output in this run gives $0.719770331231\le d\le0.745750381033$. The [derivation](../../verification/cylinder-channels/comparison/Recovery.md#let-the-roots-supply-the-unit) explains why the error allowance is larger when I hide the unit.

### Give me the determinant and no root data

Take the unit determinant $D(v)=\cos^2\sqrt v-v$. Form the series $-vD'(v)/D(v)$. The coefficient of $v^m$ is the full inverse moment $p_m$ of the squared roots. For instance, $p_1=2$, $p_2=10/3$. [Newton's recurrence for this spectrum](../../verification/cylinder-channels/comparison/source/OddNewtonConvolution.lean) computes every one. I can multiply by $(2m)!$ and use integers throughout.

~~~math
\left|p_m-d^{-2m}\right|\le 4(4/9)^m.
~~~

So a single moment gives two bounds on $d^{-2m}$. Inverting reverses them. Taking the positive $2m$-th roots gives a bracket for $d$. If I have a few pairs, I can first subtract their signed contributions and pay only for the remaining tail.

~~~sh
python -B verification/cylinder-channels/comparison/moment_example.py 12 32
python -B verification/cylinder-channels/comparison/trace_example.py 180
~~~

The first script encloses $d$ to a width of $10^{-39}$. The second uses no root coordinates. Its two endpoints share 110 decimal places. Lean gets [that same integer floor](../../verification/cylinder-channels/comparison/source/OddFirstDigits.lean) both from [the moment](../../verification/cylinder-channels/comparison/source/OddTraceExact.lean) and from [alternating cosine bounds](../../verification/cylinder-channels/comparison/source/OddDottieCheck.lean).

### Shuffle the squares and hide a complex multiplier

Remove $d^2$, multiply every other **square** by $c=2+3i$, break up all the pairs and shuffle the list. I retain only $A=\sum_j 1/w_j$ and $B=\sum_j 1/w_j^2$ from your list of entries $w_j$. The first two moments tell me what is missing.

~~~math
c A=2-d^{-2},\qquad c^2 B=10/3-d^{-4}.
~~~

The ratio $B/A^2$ loses the scale and rotation together. Put $R=\Re(B/A^2)$. Then I can [solve these two equations](../../verification/cylinder-channels/comparison/source/OddUnordered.lean).

~~~math
a=\frac1{3+\sqrt{3(5-R)/2}},\qquad d=\frac1{\sqrt{2-a}},\qquad c=\frac aA.
~~~

~~~sh
python -B verification/cylinder-channels/comparison/shuffled_example.py 2048 --scale=2+3j --seed 73
python -B verification/cylinder-channels/comparison/shuffled_example.py 2048 --scale=2+3j --seed 73 --omit 1
~~~

The first run gives about $0.7390840344$ and $2.00110+3.00166i$. In the second I threw away the first two entries **before** shuffling. The root estimate moves to $0.7400962747$ even though the imaginary part of $B/A^2$ is tiny in both runs. That is why I specify the input carefully. The [convergence proof](../../verification/cylinder-channels/comparison/source/OddShuffledLimit.lean) permits every ordering of the full nonreal list, each entry exactly once. It gives no common rate for all shuffles. The displayed finite estimates are numerical.

[Full derivation and bounds](../../verification/cylinder-channels/comparison/Recovery.md) · [Regression tests](../../verification/cylinder-channels/comparison/test_recovery.py) · [Independent kernel replays](../../verification/cylinder-channels/comparison/README.md#recovering-the-real-root)

## Choosing one sum at each half-integer

At $3/2,5/2,\ldots$ I have two convergent sums. Their differences, together with $r$, are algebraically independent over the algebraic numbers. I use [OpenAI’s joint theorem for $\pi$ and the odd zeta values](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L13-L17). Retaining $\pi$ makes the [rescaling](../../verification/cylinder-channels/comparison/source/OddCorrected.lean#L53) reversible, and I can [invert that first entry](../../verification/cylinder-channels/comparison/source/OddHalf.lean#L53) to get the residue. [The assembled theorem](../../verification/cylinder-channels/comparison/source/OddHoffman.lean#L65) applies this input directly.

Now I keep $r$ and replace one difference at a time. I hold all previous choices and all later differences fixed. If both current sums were algebraic over the field generated by those fixed entries and the algebraic numbers, so would be their difference. I can therefore [keep one of the sums](../../verification/cylinder-channels/comparison/source/OddChoices.lean#L36) while preserving independence. Any polynomial relation would involve only finitely many choices, all fixed by some finite step. That gives me one simultaneous selection and hence [an infinite independent subfamily on at least one side](../../verification/cylinder-channels/comparison/source/OddHoffman.lean#L28). The side can vary from one choice to the next.

## How to keep the Gaussian reading while painting a point

The quartic $E=\mathbb Q(i,\sqrt{-5045155+1027708i})$ has [factorization](gaussian-field-target.md) $\zeta_E=\zeta\beta L_{\rm G}$. At a candidate zero where the first two factors are nonzero I need the Gaussian factor at exactly the same $w$. In the [injective chart](../../lean-ideal73/SuperZeta/QuarterLine/QuarterOriginalUnivalent.lean) I recover $w$ from $\mathcal Z(w/2;1)$. At that point put the completed Gaussian reading $a$ in $Q=a+(b+\eta)j$ with a known $b$ and my paint $\eta$.

Write $D(Q)=jQk-kQj$. Then $D(Q)=2i\bar a$ and $D(jQ)=-2i(b+\eta)$. Try $a=3+4i$, $b=1$ and $\eta=2-i$. The two differences are $8+6i$ and $-2-6i$. Recover $a=i\overline{D(Q)}/2$ and $\eta=iD(jQ)/2-b$. Changing the paint leaves the first answer intact. [Quaternion readout](../../lean-ideal73/ArchivedQuarticOrders.lean) · [Same-input field test](../../lean-ideal73/ArchivedQuarticSpectralAddress.lean)

For an actual sign, take $w=1/2+1/20+i/4$. The [low-height certificate](../../verification/quartic-kernel/source/QuarticVerifiedKernel.lean) gives an imaginary part greater than $400000/(20\cdot4)=5000$ for the completed kernel. At a high measuring circle the [boundary test](../../lean-ideal73/ArchivedQuarticZeroTransport.lean) uses two bounds on the **whole** right circumference. The retained and omitted imaginary parts together give at most $(-190+189)(\Re w-1/2)S_0\le-S_0/2048$ after normalization, with $S_0>0$. The maximum principle carries the sign inside. The functional equation supplies the reflected disk. [Exact inputs at the marked height](../../validation/dottie-score/DottieProductionField.lean)

I also tried freezing the weight before measuring a different field. At $c=129/256+203i$ the [Super Zeta slope enclosure](../../verification/painted-disk-203/spire_predictor.md) rounds to $q=-9/8-5i/8$. Set $W(w)=i(1-q(w-c))$. Given a **uniform** error at most $1/100$ between the specified polynomial and $10^{414}$ times the completed sextic reading on $|w-c|\le31/8192$, [the certificate](../../verification/painted-disk-203/PaintedDisk203Certificate.lean) gives imaginary part below $-29$ for the weighted, scaled reading throughout that disk.

## Two places at 73

In the $1,j$ plane I have $73=(3+8j)(3-8j)$. Modulo $73$, take $j=27$ and $j=-27$. Since $27^2\equiv-1$, the first factor reads $(0,6)$ and the second reads $(6,0)$. Cubing gives $(0,70)$ and $(70,0)$. The odd Gaussian logarithmic-derivative coefficients cancel as $-1+1=0$ before their common $\log73$. I can still tell which place is which.

Both $q=i+k$ and $q=i+2k$ anticommute with $j$. Conjugation by either swaps the places and applying it twice restores them because $q^2=-2$ or $-5$. The determinants $2$ and $5$ remain units at every depth $73^r$. [Matrices](../../validation/quaternion-place-paths/QuaternionPlaceMatrices.lean) · [Compatible lifts](../../validation/quaternion-place-paths/QuaternionPlaceLifts.lean) · [Power coefficients](../../validation/quaternion-place-paths/QuaternionPrimePowerPaths.lean) · [Exchange of exponential orders](../../validation/quaternion-place-paths/QuaternionDottieSwap.lean)

Can I make a word of turns select one place? For a centered return $F$, replacing it by $F(wz)/w$ preserves its first derivative and multiplies $F''(0)/F'(0)$ by $w$ when the denominator is nonzero. Use weights $1,3,3,1$ at positions $0,36,72,108$, exchanging the two marked turns at alternate positions. With initial difference one, these 109 turns produce $(1-d^{36})^3$ in the common multiplier $d$. Evaluate this polynomial at the two lifted entries. Since $6^{36}\equiv1\bmod73$, the value at the entry above six vanishes modulo $73^3$. The value at the other entry is one modulo $73$. [Weighted turns and proof](../../validation/quaternion-place-paths/ordered-turn-words.md)

## Which primes survive the change of field

For the discriminant $-23$ sextic $H$ I count roots of $X^3-X-1$ modulo $p$, excluding $23$. For $p>3$ away from $23$ the factor degrees give the Frobenius permutation. I use its **negative** standard trace, which is one minus the number of fixed roots.

| Roots | Action | Coefficient $c_p$ | Example |
| ---: | --- | ---: | --- |
| 3 | Identity | $-2$ | $59$ has roots $4,13,42$. |
| 1 | Swap | $0$ | $67$ fixes one corner. |
| 0 | Turn | $+1$ | $193$ has no root. |

The sextic reading adds $c_p\log p$. Adjoin a primitive twelfth root to get $L=H(\zeta_{12})$. Splitting in this cyclotomic part requires $12\mid p-1$. I lose $59$ since $12\nmid58$. I keep $829$ since $828=12\cdot69$ and the roots are $82,218,529$. [Field at 59](../../verification/stable-split-at-59/source/SplitAt59.lean) · [Frobenius and direction](../../validation/dottie-score/dedekind-mixed-theta/discriminant23-frobenius-gram.md)

The smaller field $B=\mathbb Q(\sqrt{-23},\zeta_{12})$ has degree eight. For primes in the shell with $m\ge46$, take the degree of $B$ if the prime splits completely there and subtract the degree of $L$ if it splits completely there. Multiply by $\log p$. That is the **base minus upper** convention. The result is

~~~math
a_p=8\,\mathbf 1_{p\equiv1\bmod12}\, c_p\log p,\qquad
S_m=\sum_{m/2<p\le m}a_p.
~~~

An identity surviving the residue test contributes $(8-24)\log p$, a turn contributes $8\log p$ and a swap contributes zero. The factor eight and the minus sign now have an arithmetic meaning. [Field weights](../../verification/formal-target-integration/local/prime-pairs/SignedPrimePairTower.lean) · [Shell equality](../../verification/cylinder-channels/source/ChannelField.lean)

## How I read twelve classes from three quaternions

Take $x=1$ for residue one modulo three, $-1$ otherwise, and $y=1$ for residue one modulo four, $-1$ otherwise. Paint a number $b$ as $b(1+xi+yj-xyk)$. For $q=q_0+q_1i+q_2j+q_3k$, add $q_0+q_1+q_2-q_3$. A single prime gives $b(1+x)(1+y)$, so the answer is $4b$ at residue one modulo twelve and zero at the other three units. Take $b=2c_p\log p$ to recover $a_p$. [Quaternion filter](../../verification/formal-target-integration/local/prime-pairs/SignedPrimePairTwistPaint.lean)

The order matters. Put $n=(i-j)/\sqrt2$ and $h=-(i+k)/\sqrt2$. At $q=1+i+j-k$ the readout $2\Re(nqh)$ gives $4$. Reversing the frame to $2\Re(hqn)$ gives $-2$. [Ordered products](../../verification/formal-target-integration/local/prime-pairs/CylinderOrderedPaint.lean) · [Frame definitions](../../verification/formal-target-integration/local/prime-pairs/CylinderTriplePaint.lean)

The residue and trace alone cannot tell me which way the triangle turned. In the [display convention](../../verification/formal-target-integration/local/prime-pairs/CylinderOrientation.lean), $127$ and $151$ are both $7\bmod12$ and both have $c_p=1$. The first is a reverse turn and the second a forward turn. If I need direction I keep that extra observation before adding the marks.

Now paint $b$, the permutation sign times $b$, and $c_pb$. I get three quaternion sums. To read all twelve coordinates together, use the matrices

~~~math
Q=\begin{pmatrix}
1&1&1&-1\\1&-1&1&1\\1&1&-1&1\\1&-1&-1&-1
\end{pmatrix},\qquad
A=\begin{pmatrix}1&1&-2\\1&-1&0\\1&1&1\end{pmatrix},
\qquad M=Q\otimes A.
~~~

For each residue $1,5,7,11$ in order, list the three **raw** masses for identity, swap and turn in a column $v$ of length twelve. Read $Y=M^\mathsf T v$ in groups of mass, sign and trace. The rows of $M$ are orthogonal with squared lengths $24,8,12$ repeated four times. Recover class $i$ by taking row $i$ dotted with $Y$ and dividing by its squared length. When I want mass **per group element**, I divide instead by $24$ for every row. The class sizes are $1,3,2$. [Matrix and Gram identity](../../verification/cylinder-channels/source/CylinderTwelve.lean) · [Decoding the three sums](../../verification/cylinder-channels/source/ClassReadout.lean)

Try $b=1$ at $m=853$. The 65 primes give the following table. Each row of the left half represents a residue. Each row on the right is a coordinate of the quaternion sums.

| Residue | Identity | Swap | Turn | Coordinate | Mass | Sign | Trace |
| ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: |
| 1 | 2 | 8 | 4 | $1$ | 65 | −3 | −2 |
| 5 | 4 | 9 | 4 | $i$ | −1 | 3 | 4 |
| 7 | 3 | 8 | 7 | $j$ | −3 | −3 | −6 |
| 11 | 2 | 9 | 5 | $k$ | 5 | 5 | −4 |

Apply the first row of $Q$ to each column on the right and divide by four. I get mass $14$, sign $-2$ and trace $0$ in the residue-one class. Thus $(14-2-2\cdot0)/6=2$ identities. If I only want the field score I use twice the signed sum of the four trace coordinates, $2(-2+4-6+4)=0$. Change $b$ to $\log p$ and the same operation gives the negative score at the start of this guide. [Single projection](../../verification/cylinder-channels/source/ProjectedTrace.lean)

I keep order separately when I need it. For example, let $D(g,c,z)$ have diagonal ones and entries $g,c,z$ in positions $(1,2),(2,3),(1,3)$ respectively, with zeros below the diagonal. Multiplying by $D(h,d,w)$ gives upper-right entry $z+w+gd$. Reversing order changes the cross term to $hc$. The [ordered shell matrix](../../verification/cylinder-channels/source/PrimeCylinderMatrix.lean) uses consecutive log gaps and changes of the suffix count, so the upper-right entry of the product is the log-weighted shell score.

## How to remove powers without losing a prime

The same $73$ that split into two Gaussian places is a turn for this cubic and is $1\bmod12$. For the degree-24 comparison at $p^k$ test the residue $p^k\bmod12$ and use the permutation $g^k$. When $g$ is a turn, $g^3$ is the identity. Omit the common $\log73$.

| Exponent $k$ | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Original | 8 | 8 | −16 | 8 | 8 | −16 |
| After the square and cube corrections | 8 | 0 | 0 | 0 | 8 | 0 |
| After Möbius inversion | 8 | 0 | 0 | 0 | 0 | 0 |

Every unit modulo twelve squares to one and every permutation here has sixth power one. The [smaller-field formulas](../../verification/cylinder-channels/source/CylinderPrimePowerInversion.lean) reproduce the even and triple contributions, so I subtract both and restore their overlap at multiples of six. For $(k,6)=1$ the original prime mark survives. Calling the resulting coefficient $b_k$, the last line uses

~~~math
\sum_{\substack{d\mid k\\(d,6)=1}}\mu(d)b_{k/d}.
~~~

At five this is $8-8$. In general either every remaining term is zero or the prime mark is multiplied by $\sum_{d\mid k}\mu(d)$. Only exponent one survives. This is a coefficient identity. The [finite energy experiment](../../verification/cylinder-channels/experiments/README.md) keeps the intermediate sifted model as well, which is why it can still see the pulse at $127^5$.

## Three measurements on one window

Use $U=\log829$, $V=\log877$, $\delta=V/U-1$ and $\varepsilon=\log24/U$. Then $V=(1+\delta)U$ and the exact integer cutoff is $H=\lfloor e^{\varepsilon U}\rfloor=24$. I use the integer directly to avoid losing one to rounding. The full cells are $829\le m<877$.

1. **Positive score area.** At $829$ the active turns are $541,577,601,673$ and the one identity is $829$ in residue one. This gives $S_{829}=96.969291994\ldots$. The next nonzero change in the restricted score is $-16\log853$. Only cells $829$ through $852$ contribute positive area. The result is $2S_{829}(829^{-1/2}-853^{-1/2})$.
2. **Previous block area.** Put $k=\lfloor\sqrt{\lfloor m/2\rfloor}\rfloor$. Here $k=20$. Replace every $S_m$ in the test window by the weighted mean of $S_n$ for $722=2(19)^2\le n<2(20)^2=800$, with weights $1/(n(n+1))$. The weights sum to $1/722-1/800$. The resulting value $297.125526071\ldots$ uses only earlier cells. [Four endpoint readings](../../verification/formal-target-integration/local/prime-pairs/SignedPrimePairRiesz.lean) · [Block transfer](../../verification/formal-target-integration/local/prime-pairs/SignedPrimePairBlocks.lean)
3. **Distant pairs.** Sum $a_p a_q$ over ordered pairs in the same shell with $|p-q|>24$. The pair $577,601$ drops out in both orders. So does $829,853$ when both are active. At $m=853$ the sum is $-61983.740173407\ldots$. The full-cell integration weight is $1/m-1/(m+1)$. [Cell weights](../../verification/formal-target-integration/local/prime-pairs/SignedPrimePairCells.lean) · [Strict separation](../../verification/formal-target-integration/local/prime-pairs/SignedPrimePairDistance.lean)

| Quantity on the same 48 cells | Numerical value | Comparison |
| --- | ---: | ---: |
| Positive score area | 0.095434794 | $\le24$ |
| Positive block area | 0.572759909 | $\le24$ |
| Signed distant integral | −2.593420614 | $<18$ |

For the first two rows I integrate $e^{-u/2}\max(f_{\lfloor e^u\rfloor},0)$ over $[U,V]$. For the third row I integrate $e^{-u}$ times the signed distant sum. If either endpoint cuts a cell, clip the integral there. To see the pairs at equality return, rerun with `--distance 23`. The last row becomes $-1.504659887$.

The sign at $853$ also gives an integer experiment. Let $A$ be the product of the four turns and $B$ the product of the two identities. The [power comparison](../../verification/cylinder-channels/comparison/source/PowerCylinder.lean) separates the exact identity $S_m/8=\log(A/B^2)$ from the estimate using abc. For $k=1$ the auxiliary difference is $373783658508=2^2 3^5\cdot13\cdot19\cdot1009\cdot1543$. With $k>0$ and $A\ne B^2$, the [abc implication](../../verification/cylinder-channels/comparison/source/PowerRadical.lean) bounds $\max(A,B^2)^k$ by $K_\eta(AB\,\mathrm{rad}|A^k-B^{2k}|)^{1+\eta}$ for every $\eta>0$. The radical multiplies each distinct prime once. This measures which extra prime factors the difference needs. The signed area has its own estimate.

## Why I use two radicals at 853

Can I recover the sign of $S_m$ from the distinct prime factors of a difference? For each shell $m/2<p\le m$ I form $A$ and $B$ as at $853$, using the primes congruent to $1$ modulo $12$. No prime occurs on both sides, so the products are coprime. The [rational reduction and finite obstruction from OpenAI’s abc proof](../../verification/cylinder-channels/comparison/source/PowerInput.lean#L11) supply the bound above. The [limit](../../verification/cylinder-channels/comparison/source/PowerRate.lean#L67) of $\log\mathrm{rad}(|A^k-B^{2k}|)/k$ is $\log\max(A,B^2)$. That maximum alone leaves me guessing which side won. So I compare each side with $1$.

~~~math
S_{m,k}=\frac8k\log\frac{\mathrm{rad}(A^k-1)}{\mathrm{rad}(B^{2k}-1)}
\longrightarrow 8\log(A/B^2)=S_m.
~~~

For an empty product the base is $1$. The Lean convention $\mathrm{rad}(0)=1$ gives a zero logarithm on that side. At $853$, try $k=1$. Factor the numerator and denominator separately and discard repeated primes.

~~~math
\begin{aligned}
\mathrm{rad}(126259078261-1)&=2\cdot3\cdot5\cdot7\cdot300616853=63129539130,\\
\mathrm{rad}(500042736769-1)&=2\cdot3\cdot29\cdot127\cdot131\cdot2699=7813167762.
\end{aligned}
~~~

I get $S_{853,1}\simeq+16.71502646$. The limit is $-11.01086077$ to eight decimal places. Even the sign can change. The [signed limit and the positive-area limit](../../verification/cylinder-channels/comparison/source/PowerSigned.lean#L12) let me use one sufficiently large exponent across a fixed finite window. [How I choose the window](#when-the-fourth-area-fits-the-same-window)

## The nonidentity commutator test

What selects a prime weight if I start with a proposed field zero? Let $L/\mathbb Q$ be Galois of degree $d$, $G$ its Galois group, $D=[G,G]$ the subgroup generated by commutators and $B=L^D$ the largest abelian subfield. A prime splitting completely in $B$ has Frobenius in $D$ when unramified. A prime splitting completely in $L$ has Frobenius equal to the identity. Removing the identity leaves precisely the elements I want to test. For the sextic, $G=S_3$ and $D=A_3$. This leaves the two turns.

In $1/2<\Re z<1$, write $r_g(z)$ for the residues in the Frobenius prime expansions, with the sign for the negative logarithmic derivative. The [residue calculation](../../verification/cylinder-channels/comparison/source/NonidentityResidues.lean) is

~~~math
\sum_{g\in D}r_g(z)=0,\qquad
r_1(z)=-\frac{\mathrm{ord}_z\zeta_L}{d},\qquad
\sum_{g\in D\setminus\{1\}}r_g(z)=\frac{\mathrm{ord}_z\zeta_L}{d}.
~~~

The first equality uses the [rational Dirichlet input for the abelian base](../../stable-ports/validation/prime-cylinder/DirectAbelianScope.lean). The second reads the whole field at the identity. For example, a zero of order two in degree 24 would leave a sum of $1/12$. At least one nonidentity term would survive. I also get a nonnegative real part of the sum at every real point in the interval, which is what the [selection argument](../../verification/cylinder-channels/comparison/source/PositiveSelection.lean) needs.

The next step is analytic. An individual nonzero residue starts the argument. The [Gaussian explicit formula and selection](../../verification/cylinder-channels/comparison/source/NonidentitySelect.lean) give, for **each** auxiliary prime $q$, a fixed nonidentity element of $D$ and fixed scale parameters with excess arbitrarily far out. The implementation inverts the selected element to match the convention for arithmetic Frobenius. The [upstream excess test](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean) requires a lower bound $\log(q)/d+b/m$ for the specified weighted core at **every** shift in its band. It uses [place mass](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Frob.lean) times $(p-1)\log p/p^2$. The dyadic score $S_m$ by itself measures a different sum.

Now choose one suitable auxiliary prime for the field. The [arithmetic bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Theorem.lean) caps a normalized gain on excess scales. The [geometric lower bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/UnboundedGain.lean) supplies admissible data exceeding that cap on sufficiently late scales. Fix the element and parameters above. After both thresholds there can be no excess, contradicting the selection. The thresholds may depend on that element and those parameters. [Comparison in Lean](../../verification/cylinder-channels/comparison/source/CommutatorComparison.lean) · [Reflection of a left-hand zero](../../verification/cylinder-channels/comparison/source/NonidentityField.lean)

For an arbitrary field I pass to Galois overfields containing it, the sextic and a primitive twelfth root. I need the comparison for each required overfield. [Descent](../../verification/cylinder-channels/comparison/source/DerivedReceiver.lean) and the [assembly](../../verification/cylinder-channels/comparison/source/DerivedComparisonERH.lean) give `ExtendedRiemannHypothesis.Statement`. The [formal target](../../verification/formal-target-integration/FormalTargets/ExtendedRiemannHypothesis.lean) asks for an entire function agreeing with $(s-1)\zeta_K(s)$ on $\Re s>1$ whose zeros with $\Re s>0$ all lie on the line. The [project equivalence](../../verification/formal-target-integration/local/ninth-pass/ERHAssemblyLinked.lean) connects that to the strip formulation for every number field.

These steps use substantial results from OpenAI’s [pinned ERH library](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis), including its Frobenius analysis and both intermediate bounds. The [compiled dependency trace](../../verification/cylinder-channels/comparison/evidence/assembly.json) checks that the local selector is reached and records which named upstream final results are absent. The [return to ordinary, Hecke and Artin functions](../../verification/cylinder-channels/comparison/source/HeckeArtinReturn.lean) also uses upstream implications. The [exact L-function statements](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/EulerFactors.lean) give analyticity and nonvanishing off the critical line in the open strip, and analyticity throughout that strip for the Hecke functions.

## Why the three estimates can use one window

Take the same base-minus-upper weight for $B=L^D$ and $L$ in an arbitrary rational Galois extension. The [sharp estimate](../../verification/cylinder-channels/comparison/source/SharpAssembly.lean) returned from field RH is $|S_m|\le C_\eta m^{1/2+\eta}$ eventually for each $0<\eta<1/2$. I can also use only primes splitting in $B$ and failing to split in $L$. Let $N_m$ be their log mass, $d_B=[B:\mathbb Q]$ and $w_m=m-\lfloor m/2\rfloor$. The [one-sided test](../../verification/cylinder-channels/source/GeneralReceiver.lean) measures the positive area of

~~~math
dN_m-(d/d_B-1)w_m.
~~~

The abelian estimate lets me replace the degree-weighted split mass of $B$ by $w_m$ in that criterion. In degree 24 the score above becomes $24N_m-2w_m$. Equivalently I can use the excess of twelve times the turn mass over $w_m$, or the deficit of twenty-four times the identity mass below $w_m$. [Exact balance](../../verification/cylinder-channels/source/TurnBalance.lean) · [Transfer of the three area tests](../../verification/cylinder-channels/source/TurnReceiver.lean)

The sharp estimate controls the [first two areas](../../verification/cylinder-channels/comparison/source/SharpSameWindow.lean) for every sufficiently late start and every width $0<\delta\le1$. For distant pairs, controlling the **exact** separation is harder. A single near sum can have mixed signs. Add the near sums for cutoffs $0,\ldots,T-1$. A pair at distance $d'$ now appears $\max(T-d',0)$ times. That is the number of translations of a length-$T$ integer interval containing both primes. The total is a sum of squares of interval sums and is nonnegative. [Triangular identity](../../verification/cylinder-channels/comparison/source/TriangularPairs.lean)

I need the cutoff to move with the start. The [varying sum](../../verification/cylinder-channels/comparison/source/VaryingSelection.lean) and [schedule](../../verification/cylinder-channels/comparison/source/CutoffSchedule.lean) use a common right endpoint and starts $U_H=\log H/\varepsilon$ for $H\ge1$, so $e^{\varepsilon U_H}=H$ exactly. Strict slack makes a successful width stable under small changes at the right endpoint. The [Baire argument](../../verification/cylinder-channels/comparison/source/BaireWidths.lean) keeps one width through arbitrarily late starts. [Exact separation proof](../../verification/cylinder-channels/comparison/source/FarExact.lean)

Here is the scope of [`FourRoutes.rh_iff_together`](../../verification/cylinder-channels/comparison/source/FourRoutes.lean). For each $0<\varepsilon<1/2$ and each $0<l<r<1$, choose **one** $\delta\in(l,r)$. For every requested lower bound on the start there is a later positive $U$. On that **same** $[U,(1+\delta)U]$,

* both positive areas are at most $e^{\varepsilon U}$,
* the signed distant integral is strictly below $3e^{\varepsilon U}/4$ at separation $|p-q|>\lfloor e^{\varepsilon U}\rfloor$.

There is no absolute value on that last integral. The 48-cell calculation shows how to evaluate the three tests once. Their stated quantifiers give a criterion equivalent to RH for $L$. The [dependency check for the equivalence](../../verification/cylinder-channels/comparison/evidence/equivalence.json) separates it from the comparison proof of field RH. The applications `via_pairs`, `via_blocks` and `via_one_sided` share that field result.

## When the fourth area fits the same window

For my degree-24 field I can [characterize Dedekind RH using the radical score alone](../../verification/cylinder-channels/comparison/source/PowerTogether.lean#L15). In the positive score area above, replace $S_m$ by $S_{m,k}$, keeping the same cell weights. The [precise condition](../../verification/cylinder-channels/comparison/source/PowerSigned.lean#L74) is that for each $0<\varepsilon<1/2$ I can fix one $\delta>0$ and find arbitrarily late starts $U\ge0$ such that on $[U,(1+\delta)U]$ this area is strictly below $e^{\varepsilon U}$ for **all sufficiently large** $k$. I choose the window first. The threshold for $k$ can depend on it.

Taking the limit gives the ordinary positive-area bound with $\le$. Going back I use the smaller exponent $\varepsilon/2$ to leave room below $e^{\varepsilon U}$ at positive starts. The [dependency trace](../../verification/cylinder-channels/comparison/evidence/radical.json) records the abc input to this equivalence and shows that the proof uses neither the derived all-field result nor the two comparison bounds `arithmeticBound` and `gainLowerBound`.

I then apply the field result to obtain [all four estimates together](../../verification/cylinder-channels/comparison/source/PowerTogether.lean#L29). I can prescribe $0<l<r<1$ and take the same $\delta\in(l,r)$ and the same arbitrarily late positive starts as for the three tests above. The extra room for the fourth estimate leaves the pair cutoff at $\lfloor e^{\varepsilon U}\rfloor$.

## What becomes of the twelve channels

For this last calculation I use the band weight $(p-1)\log p/p^2$ and the [centered readings](../../verification/cylinder-channels/README.md). Of the twelve coordinates, four come from mass and four from permutation sign. After restoring the quaternion axis sign, these eight are [Dirichlet readings modulo 276](../../verification/cylinder-channels/source/AbelianRows.lean). Only the untwisted mass is principal. At the same optimal offset, for $0<\delta<10^{-3}$ and fixed length $\ell>0$, the [energy comparison](../../verification/cylinder-channels/source/EightChannels.lean) gives $I_4\le E_{12}\le I_4+e^{\delta T}$ for all sufficiently large $T$. Here $I_4$ is the integrated square contribution of the four trace coordinates.

Why can I bound the four that remain? A real character on the units modulo twelve satisfies $\chi=2\mathbf1_{\ker\chi}-1$. [Realize the kernels by subfields](../../verification/cylinder-channels/comparison/source/TraceSubfields.lean) and express each twist as a [difference of normalized splitting scores](../../verification/cylinder-channels/comparison/source/TraceMarks.lean). Apply the field estimates to those actual fields. This gives [`four_trace_bound`](../../verification/cylinder-channels/comparison/source/TraceGood.lean), namely $I_4\le e^{\delta T}$ eventually.

There is a useful uniform version. Fix $B,\ell>0$ and the same range of $\delta$. Put $R=(\delta/1000)(T/2-\delta T)$ and $N=\lfloor e^{2T}\rfloor$. For every sufficiently large $T$, **all** place choices $P$ and **all** integer separations $H\ge0$ satisfy

~~~math
B\,\mathrm{test}(P,N,H,T,R,\ell)\le \frac{\ell^2}{2}e^{2\delta T}.
~~~

Here [`test`](../../verification/cylinder-channels/source/CylinderEscape.lean) is the centered class collision statistic. [`eventual_ordered_test`](../../verification/cylinder-channels/comparison/source/TraceEvery.lean) identifies it with the packet and Gram calculations and with twice the strictly chronological sum plus its centering term. Its $H=0$ case yields [`Good`](../../verification/cylinder-channels/source/OrderEscape.lean). For each label, measurable band in $[-R,R]$ of measure at most $B$, and allowed interval of shifts of length $\ell$, there is a shift in that interval where the decoded mass per group element is below $B/24+\exp(-T/2+\delta T+R)$. The shift may depend on the label and the band. The common threshold is what lets me change places and separations at a fixed large scale.

[Return to the README](../../README.md) · [Finite window enclosures](../../verification/cylinder-channels/experiments/README.md) · [Lean reports, source checks and linked rebuild instructions](../../verification/cylinder-channels/comparison/README.md)
