# Original Super Zeta predictor at height 203

For \(S(w)=\mathcal Z(w/2;1)\) at \(c=129/256+203i\), Arb encloses the logarithmic derivative in

\[
 \frac{S'(c)}{S(c)}\in [-23/20,-109/100]+i[-33/50,-3/5].
\]

The target circle has radius \(31/8192\) in the \(w\) coordinate. Each interval lies strictly inside one rounding cell for the predeclared multiple of \(1/8\) rule. The frozen predictor is \(q=-9/8-(5/8)i\), with ties toward even. A linear weight that cancels this predicted slope to first order is \(1-q(w-c)\). The predictor uses the original unit-coupling spectrum and no field-function samples or coefficients. [Arb output](spire_predictor.json)

## Derivation

Write \(s=w/2\), \(s_0=c/2\), and \(F(s)=\mathcal Z(s;1)\). The first upper root is \(u_1=x(y_1)+iy_1\), where \(\theta(y)=\arccos(-y/\sinh y)\), \(x(y)=\cosh y\sin\theta(y)\), and \(2(\theta(y_1)+x(y_1))-\pi=2\pi\). Arb certifies opposite signs for the residual at the bracket ends and each bisection step. The proved strict monotonicity on positive heights identifies the root throughout. [Spectral continuation](../../lean-ideal73/SuperZeta/UnitSpectrum.lean#L35) · [First-level specification](../../lean-ideal73/SuperZeta/UnitSpectrum.lean#L21) · [Root parametrization](../../lean-ideal73/SuperZeta/RootBounds.lean#L11) · [Strict monotonicity](../../lean-ideal73/SuperZeta/QuartetLevels.lean#L58)

Put \(L(s)=u_1^{-2s}\) and \(e(s)=F(s)/L(s)-1\). The Cauchy disk centered at \(s_0\) with radius \(r=15/512\) lies in \(7/32\le\Re s\le9/32\), \(t=\Im s\ge100\). The proved absolute remainder is \(70(t+2)e^{11t/10}\). Dividing by the exact norm of \(L\) gives the pointwise relative estimate

\[
 |e(s)|\le 70(t+2)\exp\!\left((11/10-2\arg u_1)t+2\Re(s)\log|u_1|\right).
\]

Arb bounds the right-hand side on the entire Cauchy disk, yielding an upper bound \(M<1\). The derivative estimate then gives

\[
 \left|\frac{S'(c)}{S(c)}+\log u_1\right|
 =\left|\frac{e'(s_0)}{2(1+e(s_0))}\right|
 \le \frac{M}{2r(1-M)} < \frac{1}{38}.
\]

The factor \(1/2\) differentiates in \(w\). The script checks the rational output intervals and their strict placement within the rounding cells. [Absolute remainder](../../lean-ideal73/SuperZeta/QuarterLine/QuartetBandDominance.lean#L11) · [Exact leading norm](../../lean-ideal73/SuperZeta/QuarterLine/QuartetBandParts.lean#L13) · [Cauchy derivative argument](../../lean-ideal73/SuperZeta/QuarterLine/QuartetBandCauchy.lean#L39)

## Replay

From the repository root, run with `python-flint` 0.9.0.

```sh
uv run --with python-flint==0.9.0 python verification/painted-disk-203/spire_predictor.py --bits 192
uv run --with python-flint==0.9.0 python verification/painted-disk-203/spire_predictor.py --bits 256
```

Both precisions produce the same bracket, rational enclosure and predictor. The original analytic estimates are proved in Lean. The finite numerical checks in this receipt run in Arb. [Replay source](spire_predictor.py)
