# A limitation of testing many cuts

**Written proof.** This is a comparison for the [Flow](../../PrimeOrbFlow29.lean) and [Flat](../../PrimeOrbFlat29.lean) specifications. It concerns ranks, with no claim of equality or approximation of the entries.

Fix \(N,J>0\). For all sufficiently large widths \(w\), let \(k=\lfloor w/J\rfloor\) and start from any \(N\)-site polygon satisfying \(\mathrm{Small}(C)\) with \(s\) terminals. Work first with \(s\le N\). Identify each two-part terminal with \(2w\) bits. There exists **one sum of at most**
\[
  (2w+1)^N 2^t,\qquad t=1+\lfloor16N\lfloor N^2/4\rfloor J/2\rfloor ,
\]
integer polygons of height bounded independently of \(w\), with exponents zero. Every summand has a reachable width functional under \(\mathrm{Flow}_k\) and a noncrossing heavy graph. For **every** division of the physical bits into rows and columns, the rank of this sum over the reals is at least the corresponding rank of the input. Hence comparing individual flattening rank upper bounds, even simultaneously, cannot by itself give the exponential list lower bound.

## 1. Physical capacities

Assign \(r_i\) terminal bits at site \(i\) to rows and \(c_i\) to columns, so \(r_i+c_i=2w\) on occupied sites and both vanish elsewhere. Join a source to \(i\) with capacity \(r_i\) and \(i\) to a sink with capacity \(c_i\). The undirected edges have their integral web widths as capacities. Let \(m\) be the maximum integral flow. Viewing edges as pairs of directed arcs and canceling opposite flows gives this integral value by the ordinary augmenting path argument. At termination the vertices reachable in the residual graph give a cut of the same capacity.

The input flattening has rank at most \(2^m\). Indeed [tag factorization](SquareReview.md) works for any fixed number of sites. Separate the network along a minimum cut. Fix all crossing indices, including physical bits placed across that cut. Each resulting contribution factors into a row function and a column function. Loops are local.

## 2. An uncrossing costs at most one unit

At a spot remove \(k\) unit strands from each crossed diagonal. Start with an integral maximum flow and cancel opposite directions on each edge. Suppose \(p\ge q\) of the selected units are active on the two diagonals respectively, exchanging their names if needed. Reconnect \(q\) active pairs. Exactly one smoothing connects the two incoming ends to outgoing ends. It uses \(q\) units on each of its opposite sides.

There remain \(r=p-q\) active units on just one diagonal. Route \(r/2\) of these via each of the two intermediate vertices. The resulting fractional flow preserves all vertex divergences. The smoothing used above requires \(q+r/2\) per edge and the other requires \(r/2\). Round one width down and the other up. The two integer widths sum to \(p\le k\), a valid Flow step. Increasing the two rounded-down edges by at most \(1/2\) each allows the original value to flow. Thus every cut of the rounded network has capacity at least the old value minus one. Its new integral maximum flow loses at most one unit.

Loads never increase. By `Energy.bound` and `PatchGap.drop_two`, at most \(t\) steps are possible at sufficiently late widths. Finish at a noncrossing heavy graph. The new maximum flow has value \(m'\ge m-t\). Keep \(\min(m,m')\) units.

## 3. Restoring all rank bits

For a fixed allocation vector \((r_i)_i\) only one final graph is needed. Give every vertex an independent integer table in its physical and incident edge labels. This is realized by a genuine polygon using independent hidden endpoint tags at their own sites and the product of the tables. The web checks equality of the two tags per edge. Hidden cardinality is at most \(2^{32Nw}\) by the load bound. Its cost functional is exactly the one obtained above, even if some labels are unused.

For one specific choice of row bits with this allocation, route a bit along each retained source-to-sink path. At each site set the table to check equality along paired path segments and pin unused edge labels to zero. A path staying at a single site just checks two physical bits there. There are enough unused row and column bits to choose \(m-\min(m,m')\) more pairs. Enumerate these missing values as common fixed bits at both ends in separate copies. Pin all other physical bits to zero. The resulting sum has an identity submatrix, up to order, of size \(2^m\). This needs at most \(2^t\) copies of the same final graph.

## 4. All cuts at once

Allow independent table entries for every copy and every allocation. For each actual bit split choose the corresponding \(2^m\)-minor of the total sum. It is a nonzero polynomial of degree at most \(N2^m\) because the previous construction specializes its own group and the others can be set to zero. Their product over all bit cuts is nonzero and has degree at most \(N2^{3Nw}\) since \(m\le Nw\). Successive univariate interpolation gives simultaneous integer values from zero up to this degree where the product is nonzero. The local tables therefore have \(O_N(w)\) bits per entry and the product weights also have \(O_N(w)\) bits. The number of copies is polynomial in \(w\), hence at most \(2^{\lfloor w/D\rfloor}\) eventually for every fixed positive \(D\).

The same reasoning handles any prescribed family of at most \(2^{O(w)}\) local invertible real basis changes. Specialize the tables over the reals using the inverse local transforms before the final integer interpolation. A test chosen adaptively from an unrestricted family is a different question. For \(s>N\), the spectator terminals beyond the first \(N\) meet no web edges. Tag factorization splits off their local integer factors with product of sup norms at most \(2^{2Cw}\). For a nonzero factored array retain these very factors in every comparing term. Their bit flattenings enter by Kronecker product on both sides and their ranks multiply. The height thus gains at most \(2C\) and neither count nor degree changes. The remaining core need only have the original network representation for its rank upper bound. The zero array requires only zero terms.

These comparison sums need not have any of the desired target values, and their summands need only obey Flow, not a prescribed table-by-table replacement. A successful test may use the actual values, the geometry shared across terms, cancellations, or additional structure not measured by lower bounds on the separate flattening ranks.
