# Liu’s Dedekind zeta theorems and the remaining field estimate

Baiying Liu’s Lean repository proves the critical-line statement for the Dedekind zeta of each totally real or CM number field, using two stated literature inputs. Its theorem types give a continuation off $w=1$, agreement with the original series for $\Re w>1$, and $\Re w=1/2$ for every zero with $\Re w>0$ away from the pole. The build and theorem audit passed at commit `ee6ba57de4dc211545a69dda5ffbf61a92501088`. [Public theorems](https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/ee6ba57de4dc211545a69dda5ffbf61a92501088/src/Main.lean#L17-L24) · [Statements](https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/ee6ba57de4dc211545a69dda5ffbf61a92501088/src/Statements.lean#L10-L20) · [GitHub Actions](https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/actions/runs/46411964693)

The two inputs are the integral Brumer–Stark theorem of Dasgupta, Kakde, Silliman, and Wang, Theorem 1.1, and the strong Brumer–Stark theorem away from $2$ of Dasgupta and Kakde, Theorem 1.3. These are the two literature axioms permitted by Liu’s audit. Averaged Colmez is absent from that list. The project credits the Alpöge and Sernau formalizations for the theta-lift argument and Axiom Math for the odd class-group bound used in the published Lean route. [Statements of the literature inputs](https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/ee6ba57de4dc211545a69dda5ffbf61a92501088/src/Lib/Unformalized.lean) · [Permitted axioms](https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/ee6ba57de4dc211545a69dda5ffbf61a92501088/comparator.json) · [Liu’s account of the dependencies](https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/ee6ba57de4dc211545a69dda5ffbf61a92501088/README.md)

## The Dottie input

Our disk theorem takes an entire function $F$ agreeing with $(w-1)\zeta_K(w)$ for $\Re w>1$. The pole-removal theorem gives such an $F$ from the continuation $Z$ in Liu’s statement. Throughout $1/2<\Re w<1$, the multiplier $w-1$ is nonzero. The zero conclusion for $Z$ therefore supplies the nonvanishing required for $F$. This covers the CM input of the Dottie reduction when Liu’s theorem is supplied on its two literature inputs. The Lean transfer here uses the same theorem type on our pinned toolchain. Liu’s package builds on its own newer toolchain. [Pole-removed disk criterion](DedekindPoleRemovedDottie.lean) · [Regularization](DedekindZetaRegularization.lean)

For $F_0=\mathbb Q(\sqrt{-23})$, this supplies the quadratic base in $\zeta_H=\zeta_{F_0}L_\chi^2$. The sextic $H$ has Galois group $S_3$, with complex conjugation a transposition. This conjugation is noncentral, so $H$ is outside the CM field hypothesis. The existing height-$31$ reduction then asks for nonvanishing of the class factor for $1/2<\Re w\le7/8$ and $\Im w>31$. [Sextic factor and height-$31$ reduction](DedekindPoleRemovedDottie.lean) · [Liu’s field construction](https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/ee6ba57de4dc211545a69dda5ffbf61a92501088/src/New/Main.lean#L36-L79)

For the prime-area route, the corresponding Lean implication takes ordinary RH and the CM theorem in Liu’s form. It asks for the cofinal area bound only for Galois non-CM fields containing a primitive twelfth root of unity. The existing Galois descent and cyclotomic enlargement then give the conclusion for every number field. [Transfer and remaining premise](DedekindLiuCMTransfer.lean)

## The prime comparison

Liu also proves Aramata–Brauer for any finite Galois extension $L/K$. The continuation for $L$ is the continuation for $K$ times an entire quotient away from $1$. This gives a second proof of the same-input zero ascent used by our existing reduction to Galois fields. [Liu’s quotient and descent](https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/ee6ba57de4dc211545a69dda5ffbf61a92501088/src/Lib/Analytic/AramataBrauer.lean#L139-L205) · [Our normal-closure reduction](DedekindCyclicZetaDescent.lean)

In a Galois field $K/\mathbb Q$ of degree $n$, every prime ideal above an unramified $p$ has the same residue degree. If that degree is one, $p$ splits completely and there are $n$ such ideals. At sufficiently late cutoffs the finite set of ramified primes is outside the cell. The score then has the form

$$
B_m=\sum_{m/2<p\le m}\log p
     -n\sum_{\substack{m/2<p\le m\\p\ {\rm splits\ completely\ in}\ K}}\log p .
$$

The positive part measures a shortage in the completely split prime mass. Liu’s unramified prime-power identity uses the same split-prime indicator at exponent one. His analytic argument estimates a Riesz remainder using prime powers and the weight $(1/k-1/x)_+$. The determinant inequality bounds that smoothed expression at sufficiently large cutoffs. Its inputs include the pairing of embeddings with their conjugates and central complex conjugation in the group used for the weighted Frobenius identity. A direct transfer to our positive-area estimate in non-CM fields would need an estimate for those fields as well as a passage from the Riesz remainder to the positive part of the dyadic score. [Unramified coefficient identity](https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/ee6ba57de4dc211545a69dda5ffbf61a92501088/src/New/Reduction/NonAbelianFrobenius.lean) · [Determinant inequality](https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/ee6ba57de4dc211545a69dda5ffbf61a92501088/src/New/Reduction/MainInequality.lean#L25-L41) · [One-sided estimate](https://github.com/liubaiying101/riemann-hypothesis-totally-real-CM/blob/ee6ba57de4dc211545a69dda5ffbf61a92501088/src/New/Reduction/OneSidedBound.lean#L218-L262) · [Our prime-area criterion](dedekind-prime-area.md)


## Reproducibility

Use both the [prime-area replay](dedekind-prime-area.md#reproducibility) and the [Axiom Dottie transfer replay](axiom-dottie-transfer.md#replay). Include both compiled output directories alongside their original import paths. Run

~~~
& ./replay-discriminant23-prime-areas.ps1 -LiuCMTransfer -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -OutputFolder '<fresh-output>'
~~~

This checks the transfer with the continuation theorem given as an explicit premise. Liu’s own GitHub run checks the source theorem on Lean `4.37.0-rc1`. [Build and axiom audit](dedekind-index-and-cm-replay-and-axioms.txt)
