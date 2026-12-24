# Exact reduction of the centered prime-pair count

[Lean source at $J=100000$](GreenGridExact.lean) · [Proof receipts and kernel replay](GreenGridTranslationChecks.md) · [Earlier direct estimates](GreenGridDirect.md)

**Result.** The two requested survivor counts are equivalent to the following two signed single-prime bounds. The equivalence is proved for every admissible $J$. The arithmetic bounds themselves remain open in this argument.

## The arithmetic statement

For $K=\mathbb Q$ test the identity. For $K=F$ test every nonidentity $g$. Keep the original scale record $P$ with $P.J=J$ and $c=P.c>0$. Write

$$
b=q^k,\quad m=b^J,\quad X=m^2 b^{100},\quad
A=\frac{\log q}{[K:\mathbb Q]},\qquad e=\frac bm,
\qquad
W_g(t)=\sum_{p:tp/X\in\mathrm{core}}\mathrm{primeWeight}(g^{-1},p).
$$

For each $P$, choose one integer $q>1$ and one real $0<\alpha<1$. For arbitrarily large $k$, every admissible scale at $b=q^k$ and each tested $g$ must admit some $t\in H$ with

$$
\boxed{W_g(t)<A+\alpha e.}
$$

This is [`MarginGuard`](GreenGridTranslate.lean). The base and margin may differ between the two fields. The margin must be chosen before the successful powers. At $J=100000$ the error allowance is $\alpha b^{-99999}$. The original unstrengthened guard has coefficient $1$. A strict inequality at each scale alone need not give a uniform $\alpha<1$.

## Why the count implies the bound

Suppose [`RowCheck`](GreenGridDense.lean#L66) supplies $\epsilon\in(0,1)$. Set $\alpha=1-\epsilon/4$. If $W_g(t)\ge A+\alpha e$ throughout $H$, the positive branch of the centered response is active. The [partition](GreenGridDense.lean#L22) identifies the response with $(W_g(t)-A)^2$ minus the selected prime-pair weight. The [sparse row estimate](GreenGridRows.lean#L65) eventually bounds that weight by $\epsilon e^2/2$, uniformly on $H$. Therefore the remaining response is at least

$$
(\alpha^2-\epsilon/2)e^2=(1-\epsilon+\epsilon^2/16)e^2\ge (1-\epsilon)e^2.
$$

The original shifted grid would have at least $c\log m$ surviving segments, a contradiction. [Lean proof](GreenGridTranslate.lean#L21).

## Why the bound implies the count

Apply the single-prime bound with regularity parameter $c/4$, keeping $J$ fixed. Use grid segments of log length $c/2$, with starts $y_j=-\log b+a+jc/2$ for any $0\le a<c/2$. Take $T=\alpha e$ and $L=T^2$. Write $F_R(u)$ for the signed-branch response after deleting the permitted pairs at $t=\exp u$.

If $W_g(\exp u)<A+T$ anywhere on one segment, it stays below this level nearby. Indeed only finitely many primes can enter the core locally. The core is closed, so nearby active sets can only lose primes relative to that point. [Local support proof](GreenGridRefine.lean). Choose $0<t_0<T$ above the positive part of $W_g(\exp u)-A$. Throughout that neighborhood every allowed deletion has $F_R(v)<t_0^2$.

Use the [recursive quaternion quadrature](GreenQuatGuardTree.lean#L13) on $L-F_R$. Its price is the sum over dyadic leaves of the width times the positive part at the right endpoint. Pick one dyadic child of positive length $w$ contained in the neighborhood. At every finer depth the price is at least $w(T^2-t_0^2)>0$. This uniform lower bound is the key to the [integrated certificate](GreenGridQuadrature.lean). It does not require arbitrary deletion choices to be measurable.

A surviving segment has zero deficit price. In fact for each fixed scale and phase, any sufficiently small positive tolerance works simultaneously across the finite grid, the tested directions and all deletion choices, once the depth is sufficiently large. The tolerance and depth need not be uniform over scales.

If at least $(c/4)\log m$ segments have such small price, their exponentials form an admissible dilation band with parameter $c/4$. Their interiors are disjoint, and there are at most $4\log b/c\le4\log m/c$ of them. Every point satisfies $W_g\ge A+T$, contradicting the assumed bound. See [packing](GreenGridPack.lean), [reconstruction](GreenGridCount.lean), [integrated count](GreenGridAreaCount.lean) and [uniform quantifiers](GreenGridExact.lean). Taking phase zero and removing all pairs within $b^{99}$ proves the original count with $\epsilon=1-\alpha^2$.

## Scope

[`area_iff_rows`](GreenGridExact.lean) and [`rows_iff_margin`](GreenGridTranslate.lean) prove the equivalences without a tensor-price comparison or a prior RH result. The local sampling theorem also holds for arbitrary positive thresholds. The preserved strict margin is the quantitative issue. An unconditional survivor bound at $100000$ or at unbounded exponents does not follow from these equivalences.
