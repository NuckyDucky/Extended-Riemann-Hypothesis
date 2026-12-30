# A sharp parity cost for integral uncrossing

Use the setup of [GraphRank](../../GraphRank.md) for an integral capacity web on \(N\) vertices in cyclic order, with the width moves of [Flow](../../PrimeOrbFlow29.lean). A leaf has no crossing between edges of width at least \(k\). We allow all legal moves, including steps with \(u+v<k\). Assume \(k\ge1\).

Fix an integral charge vector \(l\) from the physical width ranges. For an orientation of some of the bit strands write \(z\) for its divergence. Then
\[
 d_G(l)=\min_z\sum_i(l_i-z_i)_+ .
\]
Indeed every divergence has \(z(B)\le c_G(B)\), and a maximizing transshipment in [GraphRank](../../GraphRank.md) attains equality in the minimization. Fix one such optimum \(z\). With \(\deg_G(i)\) the total incident width set
\[
 M=\{i:z_i=l_i,\ \deg_G(i)\not\equiv l_i\bmod 2\}.
\]
The graph can be uncrossed to a leaf \(H\) with
\[
 d_H(l)-d_G(l)\le\lfloor |M|/2\rfloor .
 \tag{1}
\]
When \(N\ge2\), the worst-case bound improves to \(\lfloor N/2\rfloor-1\). For every \(N\ge4\) that bound is attained, even with common even physical widths and odd \(k\) arbitrarily large. For odd \(N\) the upper bound below uses at most one step with \(u+v=k-1\). For even \(N\) it holds with all steps saturated.

## The rounding and the saved unit

Leave the optimal partial orientation in place. For all remaining strands in each connected component, pair its odd-degree vertices by temporary edges and orient an Euler tour. Removing the temporary edges leaves divergence changes \(\delta_i\) equal to zero at even residual degrees and to \(+1\) or \(-1\) at odd residual degrees. Reversing all the newly oriented strands gives the opposite changes. This includes parallel strands, with loops harmless. A site has odd residual degree exactly when \(\deg_G(i)\not\equiv z_i\bmod2\).

Average the two costs \(\sum_i(l_i-z_i\mp\delta_i)_+\). At integral points other than \(l_i=z_i\) the positive part is affine over both perturbations. The average increase is therefore precisely \(|M|/2\). Choose the better orientation.

At a crossing \(A,B,C,D\), remove \(k\) oriented bits from each of \(AC,BD\). Their signed currents \(p,q\) from \(A\) to \(C\) and \(B\) to \(D\) have the same parity as \(k\). The new clockwise currents on \(AB,BC,CD,DA\) are
\[
 x,\ y,\ -x,\ -y,\qquad x=(p-q)/2,\quad y=(p+q)/2.
\]
Their divergence is unchanged. Moreover \(|x|+|y|=\max(|p|,|q|)\), leaving even slack. Add the slack to the first pair of widths, orienting half of the additional bits each way on each edge. This gives \(u+v=k\) and all bits oriented. Continue while heavy crossings remain. The standard strictly decreasing chord energy terminates the process. Thus a single initial rounding suffices and (1) follows. In particular matching the physical width parity to each site's incident load gives zero loss, uniformly in \(l\).

If \(N\) is even and \(|M|<N\), (1) gives \(N/2-1\) or better. Otherwise \(z=l\) everywhere, all changes are \(\pm1\), and their two classes have equal size. By reversing the new orientation if needed, choose its \(+1\) class \(P\) with \(l(P)\ge0\), since \(l(V)=0\). Use the saturated smoothing above. In the oriented leaf the net outflow across \(P\) is \(l(P)+|P|>0\). Remove one outward directed bit from this **comparison flow**, leaving the graph unchanged. This repairs the two involved rounding discrepancies, one in each class, and saves one unit in the cost. The argument also works without any choices of intermediate order.

## Saving one unit for odd orders

First, the rounding estimate holds for **any** starting partial orientation with divergence \(z\), replacing \(d_G(l)\) by the cost \(\sum_i(l_i-z_i)_+\) of that orientation, and using the corresponding set \(M\). This follows by the same averaging argument. Keep this observation for use after one exceptional move.

Let \(N=2m+1\), with \(N\ge5\). The odd residual degrees have even cardinality, so \(|M|\le 2m\). If \(|M|<2m\), (1) already gives \(m-1\). Assume equality and carry the optimal **partial** orientation along the moves. At a crossing take any \(k\) strands on each diagonal, counting unoriented strands as zero. Write their currents as \(p,q\) as before. Try to keep the same divergence with \(u+v=k\).

* With \(p,q\) of the same parity the formulas above work, leaving any slack as unused strands.
* With differing parities and \(\max(|p|,|q|)<k\), take \(x\) a nearest integer to \((p-q)/2\). The currents
\[
 x,\quad x+q,\quad x+q-p,\quad x-p
\]
have the desired divergence. The widths needed for the first and third edges are at most \((|p-q|+1)/2\), and those for the second and fourth at most \((|p+q|+1)/2\). Their sum is \(\max(|p|,|q|)+1\le k\), so again use \(u+v=k\).

In either case the total incident widths and \(z\) stay fixed. If these moves reach a leaf there is no loss. At the first remaining case exactly one of the two currents has magnitude \(k\), and the other has different parity. Reduce the magnitude of the saturated current by one to obtain two currents of the same parity with maximum magnitude \(k-1\). Use the half-sum and half-difference formulas on these adjusted currents with \(u+v=k-1\). This is a legal move. Only the two endpoints of the adjusted diagonal change divergence, one by \(+1\), the other by \(-1\). Hence the cost increases by at most one.

Every site in the crossing loses one unit of incident width. At the endpoints of the adjusted diagonal, any previous member of \(M\) ceases to have zero discrepancy. At the two other endpoints, any previous member of \(M\) now has matching parity. Thus all four cease to qualify if they qualified before. At most one vertex of the whole graph was outside \(M\). If that vertex was in the crossing it may now enter \(M\), so this last observation alone would give only a decrease by two.

There is a further constraint on this possible entrant. In the case \(|M|=2m\) the unique excluded site has **even residual degree**, since the other \(2m\) all have odd residual degree. If this site is on the adjusted diagonal its residual parity is unchanged, so it cannot enter. If it is on the unadjusted diagonal its divergence has not changed. It can then enter only when it originally had zero discrepancy, that is, when \(z=l\) on the entire graph.

When no entrant is possible the new set has size at most \(2m-3\). Complete the remaining moves by full rounding, at additional cost at most \(\lfloor(2m-3)/2\rfloor=m-2\). Including the exceptional move this gives \(m-1\).

In the entrant case the adjusted diagonal endpoints were both in \(M\). They still have odd residual degrees, since their incident widths and their divergences have each changed by one. They now have discrepancies \(+1,-1\) respectively. Every other discrepancy is zero. There are exactly \(2m\) odd residual degrees, since the two unadjusted endpoints exchanged their parities. Orient the residual graph with the two specified endpoints receiving divergence increments \(+1,-1\) respectively. This is always possible. Decompose the residual strands into closed trails and open trails pairing the odd-degree sites, by removing temporary pairing edges from Euler tours. Orient the open trails independently. If the two specified endpoints are paired, their requested signs are opposite, and if they lie on separate trails choose each direction separately. The two discrepancies are thereby repaired. The other \(2m-2\) odd residual sites receive equal numbers of each sign, so the final cost is \(m-1\). Continue by the saturated smoothing rule to the leaf.

## A family reaching the even bound

Take \(N=2m+2\), \(m\ge1\). Choose an even \(L\ge m\), any odd \(k>100(m+1)\), and an even \(q\) with \(k/6<q<k/4\). In cyclic order place
\[
 A,\ B_1,\ldots,B_m,\ C,\ D_m,\ldots,D_1 .
\]
The hubs \(A,C\) have edge \(AC\) of width \(Lk\). Each \(B_iD_i\) has width \(k\). There are no other edges. The \(B_iD_i\) are mutually noncrossing and each crosses \(AC\). Take
\[
 l_A=Lk,\quad l_C=-Lk,\quad l_{B_i}=q,\quad l_{D_i}=-q.
\]
All charges are even, so one common even physical width at least \(Lk\) suffices. These charges are feasible directly, hence \(d_G(l)=0\). We prove **every** leaf has deficit at least \(m\). Widths, and only widths, enter the proof.

Suppose to the contrary that some leaf has deficit below \(m\), and choose an integral comparison flow in that leaf of divergence \(z\) at that cost. The total sum of the charges is zero, so
\[
 \sum_i |l_i-z_i|<2m .
 \tag{2}
\]
In particular the outflow at \(A\) and inflow at \(C\) must each be within \(2m\) of their original load \(Lk\). At both hubs the total incident width never increases. The **combined** shortfall
\((Lk-z_A)+(Lk+z_C)\) is below \(2m\). It pays for every loss of incident capacity along the way and every final edge deviation from full outward flow at \(A\) or full inward flow at \(C\).

Call the other vertices ordinary vertices. Each starts with load \(k\), so can occur in a crossing only when all its incident width is on one edge of width exactly \(k\). This remains true after every move. At a step with \(u,v<k\), every ordinary vertex in the crossing becomes permanently fixed. Its incident widths are \(u,v\) toward two distinct other endpoints and neither is heavy. A future change would itself require an incident heavy edge. At the remaining steps, called full smoothings below, one of \(u,v\) equals \(k\), the other is zero, and all ordinary endpoints keep a single width-\(k\) edge.

The following restrictions hold on any path to the putative good leaf.

1. A step with \(u,v<k\) cannot have exactly one hub. The net flow from that hub into the three fixed vertices, or from them into the hub, must have magnitude at least \(k-2m\). Indeed the lost \(k-u-v\) and any flow shortfall on the new fixed incident edges are charged to the hub budget. But the sum of the three ordinary charges has magnitude at most \(3q\), and (2) allows a discrepancy below \(2m\), contradicting \(k-3q>4m\).
2. A step with \(u,v<k\) cannot involve the two hubs on **separate** crossing edges. The two other endpoints must then lie on the same side, both \(B\)'s or both \(D\)'s, by cyclic order. In the fixed configuration the total width from them to \(A\) equals that to \(C\), since one smoothing connects the hubs to each other and the other pairs them to the two ordinary endpoints. Thus the sum of the two ordinary divergences has magnitude below \(2m\) by the hub budget. The two ordinary charges sum to \(2q\) or \(-2q\), contradicting (2).
3. A full width-\(k\) edge between two \(B\)'s can never arise. If it remains at the leaf, its endpoints have no other edges and have divergence sum zero, contradicting (2). If crossed, the crossing edge has an endpoint strictly between these two \(B\)'s, hence also a \(B\). A full smoothing leaves another width-\(k\) edge between \(B\)'s. A step with \(u,v<k\) would either have a single hub, already excluded, or permanently fix four ordinary endpoints, at least three of them \(B\)'s. Their total divergence would be zero and their charges would sum to at least \(2q\), again impossible. Following the edge until termination proves the assertion. The argument on the \(D\) side is identical.
4. A width-\(k\) edge joining one hub to an ordinary endpoint cannot remain at the leaf, by the hub shortfall and \(k-q>4m\). Once any such edge appears, their total number cannot decrease. A full smoothing with one hub replaces one by one. A full smoothing crossing two such edges either keeps two or creates \(AC\) together with a same-side ordinary edge prohibited in item 3. A step with both widths below \(k\) cannot involve such edges by items 1 and 2. Thus no such edge can appear anywhere.

Initially only \(AC\) can cross the mutually nested ordinary chords. A full smoothing of this pair would violate item 4. Each remaining possible step removes exactly one chord \(B_iD_i\) and \(k\) units of \(AC\), fixes its ordinary endpoints permanently and creates no other heavy edges. As \(L\ge m\), all \(m\) steps are required to reach a leaf.

In the resulting leaf, assign the remaining \((L-m)k\) units of \(AC\) their nominal charges \((L-m)k,-(L-m)k\) at the hubs, and assign each fixed four-site group its nominal charges \(k,q,-k,-q\) at \(A,B_i,C,D_i\). These nominal charges sum to \(l\). In each group the discrepancy at \(A\) is nonnegative and that at \(C\) nonpositive, since the group uses at most \(k\) units at each hub. The remaining \(AC\) edge has the same signs. Thus the positive discrepancy cost is additive over groups and the remaining edge. Each group costs at least one. If it had cost zero, all its charges would be attained because they sum to zero. This forces \(u+v=k\) and full use of both hub loads. Then the divergence at \(B_i\) must be \(\pm(u-v)\), odd, whereas \(q\) is even. This contradiction proves the lower bound \(m\).

The cost can also be attained directly. Take \(u=(k-1-q)/2,\ v=(k-1+q)/2\) in each step in the convention \(u\) on \(AB_i,CD_i\). Send all these new edges from \(A\) toward the ordinary vertices and from the ordinary vertices toward \(C\). This attains the ordinary charges, losing one hub unit per step. All new widths are below \(k\).

The proof uses the fact that a leaf has no crossing of two heavy edges. If a different collection of alternatives contains nonterminal webs with heavy crossings, the lower bound for that collection need not hold. The upper bound only needs the constructed reachable leaves.
