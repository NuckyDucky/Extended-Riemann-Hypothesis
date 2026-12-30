# Ordered readings for the cubic of discriminant −23

Nick proposed keeping a family of imaginary structures and moving a third factor with the ordered pair. Carl (OpenAI Codex) developed and checked the following specialization with Nick. The arithmetic test uses Lean 4.37.0 and the repository's pinned Mathlib. It has no dependency on OpenAI's ERH proof.

See the [orientation and price map](HiddenMap.md) for the exact single-output gain, successive readings, the binary limitation and a sufficient mirror comparison. The new supplement has 11 additional local Lean files including its audit driver. The independent arithmetic scope now includes 14 modules.

## What the test measures

For the roots of $X^3-X-1$, the ordered quaternion products on the two cyclic shifts have real parts $-9$ and $9$. The frame, the normal and both readings appear in [OrderedRead](OrderedRead.lean). [Family](Family.lean) checks that simultaneous movement preserves multiplication. Squaring removes the orientation. The integer coordinate $B_n$ starts at $(0,0,1)$, while the Perrin trace $P_n$ starts at $(3,0,2)$. Both satisfy $s_{n+3}=s_{n+1}+s_n$. Use

$$x=-23B_p^2-9,\qquad y=P_p,\qquad D(x,y)=x^2-xy+y^2.$$

The determinant is that of the [relative plane](CyclicPlane.lean). Take its four values at $(x,y),(x+m,y),(x,y+m),(x+m,y+m)$. Their mixed difference is $m^2$. At $m=p$ their **positive gcd** is $p^2$ when the cubic has no root modulo $p$, and 1 otherwise. [TurnCriterion.classified](TurnCriterion.lean) states equality of all integer divisors for every prime except 23. It checks characteristic 3 separately. The fixed-point conversion follows [Cycle](Cycle.lean), the earlier [cubic root trace](../../../../validation/dottie-score/dedekind-mixed-theta/Discriminant23CubicRootTrace.lean) and Mathlib's cubic discriminant identities.

At any shift $m$, [TurnDepth.depth](TurnDepth.lean) gives the same common divisors as

$$D(x,y),\quad m^2,\quad m(2x-y),\quad m(2y-x).$$

Thus deeper shifts test the residual powers without a factorization. At 13 the original determinant has valuation three. The gcd has valuation two at shift 13 and three at shift 169. This is a **local** result. The four shifts change the object, so their gcd cannot simply be credited to a reduced product of ratios.

## Preserving residual powers through a whole product

For each prime $p$ of a finite set $S$ assume $p\ne23$, no cubic root modulo $p$, and $2|S|<p$. Write $x_p=p u_p,\ y_p=p v_p$. The divisibility follows from [detect and per_zero](TurnCriterion.lean). The residual integer is $R_p=D(u_p,v_p)$. Choose one positive integer $t_p\le2|S|+1$ per row and form

$$Q=\prod_{p\in S}\frac{D(x_p,y_p)}{D(x_p-pt_p,y_p)}.$$

[protect_all](TurnBasket.lean) proves that the choices can be made so that for every $\ell\in S$ the reduced denominator is prime to $\ell$, and for **every** $e\ge0$

$$\ell^e\mid\mathop{\mathrm{num}}\nolimits(Q)\quad\Longleftrightarrow\quad
\ell^e\mid\prod_{p\in S}R_p.$$

The code uses $t_p=k(p)+1$. Each denominator after removing $p^2$ is a monic quadratic in the shift. Each selected prime forbids at most two indices in the candidate list, since the list has distinct residues at that prime. [avoid](TurnAvoid.lean) counts their union. [reduced](TurnAvoid.lean) uses cross multiplication and coprimality to check cancellation after multiplication. This extends the earlier linear shift and reduction arguments in the local research files Pair23.avoid, Pair23.many, Pair23.cross and Residual23.unit_den. The proofs here include every arithmetic dependency.

[collision](TurnBasket.lean) gives a kernel-checked warning at $S=\{13,29\}$. With $t_{13}=1$, changing $t_{29}$ from 1 to 2 changes the exponent of 13 in the reduced numerator from 1 to 0. The theorem gives a choice, not a guarantee for arbitrary shifts. [increasing](TurnBasket.lean) makes each shifted denominator strictly larger than its positive numerator. This construction guarantees preservation only. A lower bound for residual mass and a price comparison remain separate tasks.

The [local specialization](levels/README.md) covers the original tent levels at every center and threshold for $h\le 1/10$, with a separate proof for 2.

The [comparison supplement](comparison/README.md) documents the local Lean results on admissibility and normalized gain. Its upstream dependencies are outside the arithmetic CI scope.

## Replay and tests

The [ordered23 scope](../../../lean437/scopes/ordered23.json) is selected by [Lean 4.37 migration](../../../../.github/workflows/lean-437.yml) on changes to its listed arithmetic files. From the repository root follow the [shared toolchain instructions](../../../lean437/README.md) and run

```sh
python3 verification/lean437/check.py ordered23 --plan
python3 verification/lean437/check.py ordered23 --package-root "$ERH_LEAN437_ROOT" --out .lake/ordered23-fresh
```

[TurnCases](TurnCases.lean) includes the kernel proof at 13 and a separate executable regression. The latter scans 1,228 unramified primes through 10,000. It compares the two recurrences with a direct root search, then checks five shift depths per prime. It finds 408 no-root primes and one extra valuation at 13. The numerical checks contribute no axioms to the proofs. [TurnSweep](TurnSweep.lean) tests every nonempty subset of $\{13,29,31,41,47,71,73,127\}$ meeting the size condition. It tries positive shifts in order, multiplies the raw fractions and checks the actual reduced numerator and denominator against the residual product. The expected counts are 247 products and 967 row choices. Of those choices, 114 pass over the first candidate. There are 178 pairs of a product and a selected prime dividing its reduced numerator. These are repeated subsets of eight primes and carry no statistical inference. See [the replay code](../../ReplayLiu.lean). A distribution estimate, product-formula price and ERH remain outside this scope.
