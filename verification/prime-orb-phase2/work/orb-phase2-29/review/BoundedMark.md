# Bounded marks and arbitrary integer heights

The prior DualLong conversion already contains the coprime prime-power idea and this asymptotic rate. The following version keeps inclusive endpoints, uses centered residues, and truncates the list without a prime-counting or upper lcm estimate.

**A shorter modulus range.** Write \(h=(C+4)w+2(u+v)+4s\) for a term with \(|t_j|\le2^s\). The raw integer pairing with a mark of height at most \(2^{Cw}\) has absolute value at most \(2^h\) by the \(2^{4w}\) rows and \(2^{2(u+v)}\) internal terms. One can use the common \(h=(C+6)w+4s\) under capacity. No assumption \(s\le2^w\) is needed below.

Set \(a=\lceil\log_2(h+2)\rceil,\ K=2^a\). The following elementary choice avoids prime-counting estimates. For \(h=0\) use a single modulus 2. Otherwise take the largest power \(b_p\le K\) of each prime \(p\le K\). These are pairwise coprime and satisfy \(\sqrt K<b_p\le K\), since either \(p>\sqrt K\) or \(b_p>K/p\). Their product is \(\mathop{\mathrm{lcm}}\nolimits(1,\ldots,K)>2^h\). Indeed, put \(m=K/2-1\). The positive integral \(\int_0^1 x^m(1-x)^m\,dx<4^{-m}\) has denominator dividing that lcm, by expanding the integer polynomial of degree \(2m\). Thus the lcm exceeds \(4^m=2^{K-2}\ge2^h\). Alternatively the integer \((2m+1)\binom{2m}m\) divides the lcm by the factorial valuation formula. For every prime power the corresponding floor difference is zero or one, and the central coefficient exceeds the average of its row.

Stop once the product exceeds \(2^h\). At most \(\lceil 2h/a\rceil\) moduli suffice because of the strict lower bound on each. Reduce all four faces separately to centered residues of magnitude at most \(2^{a-1}\), preserving the edge widths. For each residue term apply [Toom.near](../PrimeOrbNear29.lean) with \(g=\lceil\log_2(a-1)\rceil\). All binary terms are chosen before the single bounded integer mark. Exact annihilation on these leaves gives exact annihilation of each residue term, hence divisibility of the original raw pairing by each modulus. Coprimality and the strict height bound force zero. Testing the disjoint union of every term's leaves in one call preserves the mark bound and the nonzero target. This argument uses the mark bound only at the last step. It does not supply a Plan quantified over unbounded marks.

The per-term count is at most
\[
 \left\lceil\frac{2h}{a}\right\rceil\,
 2^{g+2\lceil\log_2 g\rceil+32}
 = O\!\left(h(1+\log\log(h+2))^2\right)
\]
with the project's convention \(\mathrm{clog}_2(0)=0\). For \(s\ge w\ge1\) this is \(O_C(s(1+\log\log(s+2))^2)\). For \(s\le 2^w\) this recovers the proposed \(O_C(s(1+\log w)^2)\) in that range. For polynomial heights in \(w\) the overhead improves to \(O((1+\log\log w)^2)\). At tiny heights use the minimum with the ordinary [polynomial plan](PolyDigit.md).

The original proposal using distinct primes above \(2^w\) works when enough primes are available. It requires a separate supply proof or a small-width fallback, and \(C\) must be fixed if one asserts eventual sufficiency of the stated interval. The prime-power construction handles all finite heights with the stated exception at \(h=0\). Both methods keep even saturated widths unchanged.

## Two consequences for saturated widths

**Real tests on complex offers.** In the prior extension to complex faces, the target, integer wraps and mark are real. Absorb the scalar's phase into one complex face before truncating. Only the real part needs annihilation. For Gaussian integer entries one has
\[
 \Re\prod_{j=1}^4(x_j+i y_j)=2\prod_j x_j+2\prod_j y_j
 -\tfrac12\prod_j(x_j+y_j)-\tfrac12\prod_j(x_j-y_j).
\]
Thus four real integer terms suffice in place of sixteen, including for arbitrary real \(Q\)-multiples with integral wrap entries. The \(\pm\) tables cost at most one extra bit if the integer parts each have magnitude at most \(2^s\). Five integer evaluations of \(\prod(x_j+z y_j)\) recover both real and imaginary parts if the full complex pairing is required.

For a list of \(r\ge1\) nonzero complex terms with coefficients \(a_j\), normalize each of the four faces by its supremum norm. Put
\[
 M_j=|a_j|\,2^{2(u_j+v_j)}\prod_{\nu=1}^4\|T_{j\nu}\|_\infty,
 \qquad t_j=\max\{0,\lceil\log_2(16r M_j/\delta)\rceil\}.
\]
Truncate the normalized real and imaginary parts toward zero at \(t_j\) fractional bits. Norms remain at most one, so the total pointwise error is at most \(4\sqrt2\sum_j M_j2^{-t_j}\le\delta/2\). Apply the above four real plans to the cleared integer tables with heights at most \(t_j+1\). This charges the sum of the individual costs, which can be far smaller than the list length times the cost at its largest coefficient. With \(\delta=2^{-(C+4)w}\) and \(Q\ge2^{(C+2)w}+2,\ w>0\), the same exact mark rules out error at most \(\delta/2\) by the prior real reverse estimate. If all \(t_j=O(2^w)\) and \(r\le2^w\), a necessary condition for successful approximation under Tests is therefore
\[
 \sum_j ((C+7)w+\log_2(1+M_j))
 \ \gg\ \frac{2^{\lfloor w/D\rfloor}}{(1+\log(w+1))^2}.
\]
Here the constants may depend on fixed height cutoffs and \(C\). In particular, the bound controls the aggregate normalized bit budget even if only a few terms are expensive.

**One real test per split prime for the full complex value.** If the four faces already lie in \(\mathbb Z[i]\) with modulus of every entry at most \(2^s\), the raw Gaussian integer pairing \(Z\) has \(|Z|\le2^h\). For any odd prime \(p\) with a chosen square root \(j_p^2=-1\) modulo \(p\), substitute \(i\mapsto j_p\) in all four tables modulo \(p\). One resulting integer term is enough. Its annihilation implies \(p\mid |Z|^2\), since evaluation is a ring homomorphism. Distinct such primes whose product exceeds \(2^{2h}\) force \(Z=0\). No test using the other root is needed.

Here is an elementary supply argument keeping residue bit lengths logarithmic. For an integer \(m\) large, take
\[
 U=\prod_{j=1}^m ((m j)^2+1),\qquad \log U\ge 2m\log m +2\log(m!) .
\]
No prime dividing \(m\) occurs. For other odd primes, at most two residue classes of \(j\) modulo \(p^k\) solve \((m j)^2+1\equiv0\), since each simple root modulo \(p\) lifts uniquely at each step. At \(p=2\) there are no solutions modulo four and at most one class modulo two. Therefore the log contribution at all \(p\le m/100\) is at most
\[
 2\log(m!)+2(m/100)\log(m^4+1),
\]
using the bound \(2\lfloor m/p^k\rfloor+2\) on the root count. At \(p>m/100\), the valuation of \(U\) is at most \(202\cdot5\) for sufficiently large \(m\). Consequently the product of the distinct primes above \(m/100\) dividing \(U\) has log at least \(c\,m\log m\) for some absolute \(c>0\). Each is at most \(m^4+1\) and a root is supplied by a factor. Taking \(m\) a sufficiently large constant times \(h/\log h\), then stopping as soon as the desired product is reached, costs \(O(h/\log h)\) primes of \(O(\log h)\) bits. This preserves the asymptotic saturated-width bound for both complex coordinates with one real projection per modulus. No comparison of small numerical constants with the four-term formula is asserted.

## Which improvements would need a different step?

The [canonical full-cap recurrence](PolyDigit.md#a-limitation-of-this-recursion) cannot give a linear cost by varying the separate coprime moduli. Indeed those below \(\sqrt h\) contribute only \(O(\sqrt h\log h)\) bits in total by distinctness. The remaining ones carry \(\Omega(h)\) bits and each full signed-residue cap has height at least \((\log_2 h)/2-O(1)\). Charging the canonical full-cap recursion independently to each such modulus therefore costs \(\Omega(h(\log\log h)^2)\). This lower bound is specific to the recursion and the independence of the expansions. It leaves room for joint encoding of several residues or a direct construction over a finite ring.

If \(w-u-v\ge\epsilon\log_2\log_2(h+4)\), the [unused-width packing](PolyDigit.md#linear-lists-when-unused-width-is-available) instead applies to each \(O(\log h)\)-bit residue table and gives \(O_\epsilon(h)\) binary columns in total. This reduces the slack needed by that construction. It still does not grant unused width to a saturated split.
