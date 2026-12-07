# Grant's two-scale estimate and the discriminant −23 sextic

[Theta lifts and reinforcement map](theta-lift-reinforcement-map.md) connects the upper and lower theta-lift estimates, the character interface, and the coefficient and determinant identities below. It records the next required statement for each proposed connection.

For the splitting field of $t^3-t-1$, the prime cylinder assigns a weight to each unramified rational prime. A completely split prime contributes $-2\log p$, a three-cycle contributes $+\log p$, and a transposition contributes zero. Alex Grant uses a quadratic character to select nonsplit primes and prime powers in a progression. We can apply both constructions at exactly the same real cutoff and calculate what each prime contributes to their difference. [Sextic trace](../../validation/prime-cylinder/PrimeCylinderAudit.lean#L68) · [Grant's prime sum](https://github.com/grantaj/math/blob/b2ede9d2215c9b9a5b9c5228b0cc47e759e193d7/papers/two-scale/src/New/Endgame/PrimeError.lean#L22)

## Two primes with the same quadratic reading

Both 101 and 193 are $9$ modulo 23, and $9=3^2$. The factor $1-\chi_{23}(p)$ vanishes at both primes. This holds for **every** progression modulus $M$. The cubic has three roots modulo 101 and zero roots modulo 193. The ordered quaternion marks record, respectively, a step that fixes all three labels and a step that moves all three. [Two prime computations](../../validation/prime-cylinder/TwoScalePaint.lean#L25) · [Recovering the weight from a marked corner](../../validation/prime-cylinder/CylinderQuaternionCorners.lean#L130)

| Prime | Residue modulo 23 | Grant weight at $d=23$, any $M$ | Grant weight at $d=7$, $M=1$ | Sextic weight |
|---:|---:|---:|---:|---:|
| 101 | 9 | 0 | $2\log 101$ | $-2\log 101$ |
| 193 | 9 | 0 | 0 | $+\log 193$ |

Lean proves that **no function of the residue modulo 23 and the single weight at auxiliary prime 23** can return the normalized sextic score for every unramified prime. There would have to be two different values at the input $(9,0)$. Switching the auxiliary prime to 7 separates this pair because 101 is a nonsquare and 193 a square modulo 7. This calculation uses Grant's coefficient definition directly. The hypothesis on auxiliary data for his asymptotic bound is a separate theorem. [Impossibility for the single reading](../../validation/prime-cylinder/TwoScalePaint.lean#L52) · [Auxiliary prime 7](../../validation/prime-cylinder/TwoScalePaint.lean#L68) · [Grant's asymptotic hypotheses](https://github.com/grantaj/math/blob/b2ede9d2215c9b9a5b9c5228b0cc47e759e193d7/papers/two-scale/src/Exit.lean#L146)

## The exact coefficient difference

For $x>0$ put $S_x(c)=\sum_{1\le n\le x} c(n)(1/n-1/x)$. Write $W(n)$ for the sextic prime log weight, zero away from unramified primes. Write $\lambda(n)$ for Grant's original weight, including prime powers, $R(x)$ for his centered prime remainder and $P(x)$ for the sextic cutoff potential. Grant's proof gives $R(x)=S_x(\lambda)-\log x/\varphi(M)-c_{d,M}$, with $c_{d,M}=\Re\,\mathrm{logDerivMean}_{d,M}(1)$. The archived sextic calculation gives $P(x)=-2S_x(W)$. Thus for every real multiplier $a$, with $E(n)=2W(n)-a\lambda(n)$,

$$
P(x)-P(2x)=a\left(R(2x)-R(x)+\frac{\log 2}{\varphi(M)}\right)+S_{2x}(E)-S_x(E).
$$

This formula keeps the starting reading $R(x)$ with its sign. At each index $n$, the ordered marks immediately before and after $n$ recover precisely the $W(n)$ in $E(n)$. Over successive doublings, the sextic endpoint differences telescope. The archived cubic factorial and gcd formula reads those same differences with a total rounding allowance independent of the number of doublings. Grant's weighted factorial gcd is a separate result in Appendix A of his paper. [Exact finite identity](../../validation/prime-cylinder/TwoScalePrimeWeights.lean#L68) · [Ordered paint in both sums](../../validation/prime-cylinder/TwoScalePaint.lean#L95) · [Cubic gcd rounding bound](../../validation/dottie-score/dedekind-mixed-theta/Discriminant23CutoffTelescope.lean#L95) · [Grant, Appendix A](https://github.com/grantaj/math/blob/b2ede9d2215c9b9a5b9c5228b0cc47e759e193d7/papers/two-scale/paper/main.tex#L654)

## What a two-scale estimate gives the sextic

In Grant's argument $x$ is the arithmetic cutoff and $q$ controls the scale of the geometric construction. For admissible data his eventual upper bound for $R(x)$ has leading power $x^{5\varepsilon-q/2}$ with coefficient $(23+\eta)\varphi(M)$ and an additional $x^{-10^6}$. The number 23 in his coefficient comes from the estimates in his proof. Our modulus 23 comes from the discriminant of the cubic. [Grant's sharp estimate](https://github.com/grantaj/math/blob/b2ede9d2215c9b9a5b9c5228b0cc47e759e193d7/papers/two-scale/src/Exit.lean#L146)

Lean checks that controlling **the sextic endpoint difference** by this family of powers for every $1/2<q<1$ and $0<\varepsilon<q/100$ is equivalent to its existing cofinal cutoff criterion. Each choice has a fixed $\delta>0$ and a constant. The bound must hold throughout $[X,X^{1+\delta}]$ for arbitrarily large $X$. The linked Dirichlet proof supplies the quadratic-base input. [Exact quantifiers and equivalence](../../validation/prime-cylinder/TwoScaleSextic.lean#L48) · [Dedekind conclusion](../../validation/prime-cylinder/TwoScaleSextic.lean#L76)

There is a one-sided way to use Grant's upper bound. Take $a=1$ above. After removing $R(2x)$ from the right-hand side, the remaining quantity is exactly
$$
S_{2x}(2W-\lambda)-S_x(2W-\lambda)+\frac{\log 2}{\varphi(M)}-R(x).
$$
An upper estimate with the same powers on this quantity, on cofinal sextic windows, adds to the upper estimate at $2x$. Lean then concludes Dedekind RH for this splitting field. The proof accepts the published error bound with η set to 1, including the term $x^{-10^6}$. It absorbs that tail at the doubled cutoff. The complementary estimate has its own constant. [Complementary change](../../validation/prime-cylinder/TwoScalePrimeWeights.lean#L86) · [Tail at the doubled cutoff](../../validation/prime-cylinder/TwoScalePrimeWeights.lean#L98) · [One-sided field implication](../../validation/prime-cylinder/TwoScaleSextic.lean#L85)

## Following a hypothetical zero through the project

* **Dirichlet and Gaussian quartic.** Grant proves nonvanishing for every rational Dirichlet character to the right of one-half, with the principal pole excluded. Our current field proof also inhabits that published Lean type. Applying the type to a cyclotomic embedding supplies the quadratic field $\mathbb Q(\sqrt{-23})$. In the Gaussian chart the ordinary zeta and modulus-four beta factors occupy the same input $w=2s$ as the completed Gaussian factor. The quartic certificate relates that remaining reading to the two ordered quaternion products at $w$. [Grant's terminal proof](https://github.com/grantaj/math/blob/b2ede9d2215c9b9a5b9c5228b0cc47e759e193d7/papers/two-scale/src/FixedZero.lean#L117) · [Field transfer](../../validation/prime-cylinder/TwoScaleSextic.lean#L17) · [Both cofactors at the spectral input](../../validation/prime-cylinder/TwoScaleSextic.lean#L154) · [Gaussian chart](../../validation/alpoge-super-zeta/AlpogeAdapters.lean#L54)
* **Theta determinant and ordered coordinates.** Grant compares the losses for a single family of selected rows. Our matrix theorem identifies the paired Gram matrix before and after the two specified basis changes. Using an upper estimate in the painted coordinates and a lower estimate in the original coordinates therefore gives Grant's scalar inequality for exactly the same columns. The hypotheses specify the inverses, both estimates, positive row parameter, and nonnegative height. [Grant's row selection](https://github.com/grantaj/math/blob/b2ede9d2215c9b9a5b9c5228b0cc47e759e193d7/papers/two-scale/src/Scalar.lean#L161) · [Paired determinant comparison](../../validation/prime-cylinder/TwoScaleSextic.lean#L33)
* **Dottie, Super Zeta and the ordered prime cylinder.** Fix a hypothetical sextic zero with real part $\beta$ strictly between one-half and one. Grant's exponent choice gives $q,\varepsilon,\theta$ with $1+6\varepsilon-q/2<\theta<\beta$ and $\theta>1/2$. On every sufficiently late window of each fixed positive width, both the largest rise and the largest fall of the signed prime count exceed $X^\theta/[4(\log X+2)]$. On the same range the smaller volume measured with the spire-root phases exceeds $X^{\theta-1/2}$ minus the explicit projection loss $32\pi |h|(\log X+2)/\sqrt X$, where $h$ is the height shift. The field proof accepts the mark-error inequality established on the spire pin. The original Dottie disk exclusion continues to apply at the zero's spectral input. [Ordered swings](../../validation/prime-cylinder/TwoScaleSextic.lean#L106) · [Marked volume](../../validation/prime-cylinder/TwoScaleSextic.lean#L127) · [Spire-root mark](../../lean/SuperZeta/MellinCylinderShell.lean#L33) · [Dottie disk exclusion](../../validation/prime-cylinder/SexticContributionAudit.lean#L37)

The all-field application uses the same Dirichlet conclusion on the maximal abelian subfield of each rational Galois overfield in the descent. Its signed split-prime score uses that overfield's Frobenius classes and degrees. The two-scale identity above uses the coefficients of the splitting field of $t^3-t-1$. The all-field theorem specifies exactly which overfield coefficients enter the corresponding calculation. [Abelian comparison and field family](../../validation/prime-cylinder/DirichletFieldApplications.lean#L38)

## Source and replay

Alex Grant, *Arithmetic and Geometric Scales in the Alpöge–Claude Argument*, revision `b2ede9d2215c9b9a5b9c5228b0cc47e759e193d7`. Grant credits Alpöge and Claude for the original argument and the Sernau compact edition for the upstream Lean development. His publication audit records the complete terminal proof on Lean 4.35.0. [Project and attribution](https://github.com/grantaj/math/tree/b2ede9d2215c9b9a5b9c5228b0cc47e759e193d7/papers/two-scale) · [Author's audit](https://github.com/grantaj/math/blob/b2ede9d2215c9b9a5b9c5228b0cc47e759e193d7/papers/two-scale/verification/PUBLICATION_AUDIT.md)

The local replay recompiles Grant's original `Statements.lean` and `New.Endgame.PrimeError` on the field pin, Lean 4.35.0-rc3. It compares the latter compiled object byte for byte with the compact proof dependency used by the bridge. It also compares the two excerpted proof bodies with Grant's pinned source, checks all reported axiom dependencies and independently replays the selected modules with LeanChecker. The full terminal build on Lean 4.35.0 is recorded in Grant's audit. [Replayed proofs](../../validation/prime-cylinder/GrantTwoScale.lean) · [Local receipt](../../validation/prime-cylinder/two-scale-replay.txt)

With the [field import setup](../../validation/prime-cylinder/PRIME-CYLINDER-AUDIT.md#reproduction), include the complete compact proof's field-pin library in the import manifest. Run from the repository root with the author checkout at the revision above.

```sh
python validation/prime-cylinder/replay.py two-scale --lean "$LEAN" --mathlib "$MATHLIB" \
  --imports "$FIELD_IMPORTS" --source-deps --two-scale-source "$GRANT_MATH/papers/two-scale" \
  --receipt validation/prime-cylinder/two-scale-replay.txt
```

