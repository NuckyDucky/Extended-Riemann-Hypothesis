# A smaller energy and a further threshold reduction

**Written refinement.** The [checked price](FixedLeg.md) uses the original fan and \(10K^3w\). The following construction uses more hidden coordinates. The changes to the price proof are described at the end. They have not been added to the checked files.

## Keeping the original fan

The same choice of the best terminal at each nonempty vertex works with a load of \(4w\) in the cut calculation. Place the \(n_0\) vertices without terminals in slots after \(s-1\), possible because \(s+4n_0\le4K\). Every occupied terminal center has one self-loop, which never crosses a cut. Its nonloop incidence is at most three, compared with one at every remaining terminal and four at a vertex with no terminal. A legal uncrossing never changes a loop. Equivalently apply interval monotonicity to the singleton cut to propagate the bound. Charging only nonloop incidences in the split-charge calculation gives denominators \(974,986\) in place of \(968,983\), keeping the same energy and height. At \(K=1003\) this already gives \(J=12383\).

## Chains at the designated legs

Use \(N=4K\), \(f(x)=x(4K-x)=4K^2-(x-2K)^2\), with the same designated positions \(0,\dots,s-1\). Write \(d_v\le4\) for the number of terminals of vertex \(v\). Remove all within-vertex flip constraints and enforce them locally. Other pairs connect distinct vertices. There are at most \(4-d_v\) such incidences at \(v\).

For \(d=d_v\ge2\) duplicate the state at its \(d\) terminals and join the copies by equality along their cyclic chain. Omit a gap of largest fee. For \(d=2\) this is the single chord. For \(d\) cyclic gaps \(g_i\) summing to \(4K\),
\[
 \sum f(g_i)=16K^2-\sum g_i^2\le16K^2(1-1/d).
\]
The chain therefore costs at most \(16K^2(1-1/d)^2\) per bit. The bounds for \(d=2,3,4\) are respectively \(4K^2,64K^2/9,9K^2\). Use the two chain endpoints for at most one additional incidence each.

Charge a provisional \(2K^2\) per endpoint of every remaining intervertex edge. The only vertices of degree \(d\ge2\) that could exceed \(9K^2\) after this charge have \(d=3\) and chain fee above \(7K^2\). Call these expensive. Both retained fees exceed \(3K^2\), and hence the omitted fee does too. Both arcs between the two chain endpoints have length below \(3K\). Given any other site, we can therefore choose one of these two endpoints at distance at most \(3K/2\) from it. Its fee is at most \(15K^2/4\). For an edge touching an expensive vertex, fix the other endpoint first. This saves \(K^2/4\), sufficient to reduce each expensive endpoint's allocation by \(K^2/9\) even if both are expensive. The choices are consistent since any \(d=3\) vertex has at most one remaining incidence.

### Simple completion with load at most \(3w\)

A vertex with \(d=1\) uses its own terminal and pays at most \(6K^2\). A vertex with \(d=0\) uses two consecutive free sites in the tail after the terminals, distributes its incidences at most two per site and joins them by state equality. These sites fit because \(s+2\#\{v:d_v=0\}\le4K\). Its charge is at most \(8K^2+4K-1\le9K^2\) for \(K\ge4\). Every site has at most three width-\(w\) wires, and the total energy is at most \(9K^3w\).

For each intervertex check, the destination site can guess the source state, compare its encoded label across the wire, and test the original pair of messages locally. Copies and guesses are uniquely determined by any valid global assignment. Check the terminal outputs and multiply each original signed weight once. This is an actual separable product kernel over independent site coordinates.

### Sharpness in the independent copy model

For four equally spaced terminals, every full-state equality tree connecting them has per-bit cost at least \(9K^2\), even with additional sites. Indeed, at a free site and with the remaining sites held fixed, the incident cost is concave between consecutive occupied positions, so the free site can be moved onto an occupied position without increasing cost. Collapse coincident sites and iterate. The resulting graph on the four terminals needs at least three nonzero edges of cost at least \(3K^2\) each. The chain attains this cost. Use the disjoint sets \(j,j+K,j+2K,j+3K\) for \(0\le j<K\). This comparison applies to independent connected copy networks. It does not prove optimality among arbitrary encodings.

## A completion with load at most \(2w+2\)

This second construction applies for \(K\ge1003\), the only range left by [Broadcast.small](broadcast/PrimeOrbBroadcastExpansion29.lean). Keep the chains at vertices with \(d\ge2\). Call the other vertices low. The argument uses the first \(L\) free sites after the terminals, with \(L\) specified below.

Encode each low state by an injective \(w\)-bit string and split the string into two packets of lengths \(\lfloor w/2\rfloor,\lceil w/2\rceil\), randomly exchanging which packet has the extra bit. Each packet has a separate center. At \(d=1\) the first center is its terminal, where the full state is kept and the second packet is checked by one wire from its center. At \(d=0\) both centers are in the tail. An edge with two low ends gets one check site in the tail. An edge with one low end gets checked at the other vertex's selected chain endpoint. Send each participating low state's two packets to the check and require the guessed full state to have exactly those packets. Test the original message equality there.

At \(d=0\), put the weight and all local tests at one of its check sites. A vertex with no such checks carries an independent full state at its first center instead. Every internally valid original assignment still induces exactly one valid extended assignment. Every satisfying extended assignment recovers an original assignment, because the packets at a check must come from a real state. The weights are counted once. There are at most \(4K\) center or chain coordinates and at most \(4K\) guesses, each with at most \(2^w\) choices, so the enlarged polygon satisfies the cardinal and weight conditions at height \(8K\).

Each packet center meets at most four wires of width at most \(\lceil w/2\rceil\). Each low-low check has total width \(2w\), and the chain sites have total width at most \(2w\). At a high-low check touching an expensive chain, choose a chain endpoint near the center of the larger packet. This saves at least \(K^2/8\) per bit averaged over both packets, sufficient for the one expensive endpoint. Charge at most \(2K^2\) to the low end. All the high vertices still meet their \(9K^2\) budget.

## Placing the tail sites

The low sites need \(L=\sum_{v\ \mathrm{low}}(2-d_v)+e\) free slots, where \(e\) is the number of low-low checks. Since \(2e\le\sum_{v\ \mathrm{low}}(4-d_v)\), one has \(L+s\le4K\). No tail argument is needed when there are no low vertices.

Assign each low-low check independently to a uniformly chosen one of its endpoints. Give each low vertex a block of its tail centers followed by its assigned checks. Each block has size from 1 to 6. Uniformly permute the blocks around a cycle of length \(L\), then choose a uniform starting offset. This is a random placement on the actual consecutive free sites, so an adjacent pair in the cycle may wrap within the tail.

Three estimates for a single wire suffice. The cost is always measured on the entire polygon of size \(N=4K\).

1. From a fixed terminal to any tail slot the expected fee is at most \(F=4K^2-(L^2-1)/12\) by uniformity and the variance of \(L\) consecutive integers.
2. For two slots in one block the expected fee is at most \(48K\). Indeed a circular separation \(z\) in the tail gives mean fee \((2N/L-1)z(L-z)\) over the starting offset. Here \(\min(z,L-z)\le6\).
3. For two slots in distinct blocks the expected fee is at most \(L(8K-L)/6+104K\). Condition on all block sizes and assignments. Among \(n\ge2\) blocks the forward block separation \(r\) is uniform on \(1,\dots,n-1\). Its conditional mean slot separation differs from \(rL/n\) by at most 12. For \(n>2\) the mean is affine in \(r\), as the intermediate \(r-1\) blocks are a uniform sample. At the two ends the relevant distance or its complement is at most 12 and \(L/n\le6\). The case \(n=2\) follows directly. Concavity and the \(L\)-Lipschitz bound for \(z(L-z)\) give mean at most \(L^2(n+1)/(6n)+12L\le L^2/6+13L\) before multiplying by \(2N/L-1\).

Thus from a tail center to an incident low-low check, the expected fee is bounded by
\[
 G=L(8K-L)/12+76K,
\]
using the fair endpoint choice. At \(d=0\), each of the two packets has this bound and \(G\le2K^2\). All edges together charge that vertex at most \(8K^2\) in expectation.

At \(d=1\) let \(p\le3\) count its low-low checks. By the fair choice of packet lengths, the expected normalized charge including the incoming packet at the terminal is bounded by
\[
 \frac{p+1}2 F+\frac p2G+2(3-p)K^2
 =8K^2+\frac p3 KL-\frac{2p+1}{24}L^2+38pK+\frac{p+1}{24}.
\]
The quadratic gain is at most \(2p^2 K^2/(3(2p+1))\le6K^2/7\). Since \(114K+1/6\le K^2/7\) for \(K\ge1003\), this is at most \(9K^2\). Averaging the total energy gives a placement with \(E\le9K^3w\), including odd widths.

## Effect on the existing price calculation

Write \(q(n)=\lfloor n^2/4\rfloor\). With the second completion one may use
\[
 J=1+\max\left(\left\lfloor\frac{3q(4K-2)}{986}\right\rfloor,
               \left\lfloor\frac{3q(4K-1)}{992}\right\rfloor\right),
 \qquad h=\lfloor9K^3J/2\rfloor+1,\qquad D=\lfloor h/(2J)\rfloor+1.
\]
Indeed the two charged endpoints cost at most \(4w+4\), and one costs at most \(2w+2\). The ceiling \(998w/3\) leaves the two denominators \(998-12\) and \(998-6\). The additive charge of four is absorbed by reserving \(\lfloor k/6\rfloor\) in place of \(\lfloor k/3\rfloor\) in the thinness proof for \(k=\lfloor w/J\rfloor\ge24\). For the simpler \(3w\) completion the corresponding denominators are 980 and 989, with the old reserve. The initial height increases to \(8K\). In [Depth.clip_list](../PrimeOrbDepth29.lean) replace the initial smallness input by that larger height while leaving the original \(K\) in the patch budgets. Its only use for the input evaluation is covered by \(16Kw\le12000Kw\).

For \(K=1003\), the verified fan gives \(J=12459,D=2522567568\). The written chain and packet refinement gives \(J=12232,D=2270310811\). These refinements are not in the checked Lean endpoints.

I also tested the gap inequalities on all 1,130,575 positive integer triples summing to \(4K\) for \(1\le K\le75\), and the exact mean over offsets on all 1,153,300 tail-length and separation pairs for those \(K\). The direct formulas agreed. As an additional arithmetic check, all \(1\le L\le4K\), \(0\le p\le3\) at \(K\in\{1003,1004,1200,5000,10000\}\) gave a normalized upper bound below \(8.971K^2\). These finite checks supplement the written argument.
