# Orient once, preserve the current at every uncrossing

Take a graph \(G\) on \(N\) cyclically ordered sites with nonnegative integer edge widths in bits. A move at a crossing \(a<b<c<d\) removes \(k\) bits each from \(ac,bd\), adding \(u\) bits each to \(ab,cd\) and \(v\) bits each to \(bc,ad\), where \(u+v\le k\). Fix \(k\ge1\). Let \(\mathcal H\) contain all heavy-noncrossing outcomes reached by any number of moves. In fact the following argument can always take \(u+v=k\). All the degree loads are preserved. Loops may be retained unchanged and contribute twice to the vertex degree \(g_i\).

Use the notation of [GraphRank](GraphRank.md), with physical widths \(b_i\). Put \(P=\{i:b_i+g_i\text{ is odd}\}\).
The comparison exponent satisfies
\[
 \boxed{\qquad 0\le\Delta\le \lfloor |P|/2\rfloor.\qquad}
\]
In particular for each physical bit split, a **single** reachable network can attain at least \(2^{-\lfloor|P|/2\rfloor}\) of the input's best rank. When the parities agree, the full rank can always be matched. The result is independent of the number of moves and even of the size of the chunk. The outcome graph can depend on the split. For more general linear matrix tests a polynomial in the physical widths suffices by (1) of GraphRank.

## Conservation at a crossing

Orient every individual bit of every edge, including bits carrying no intended signal. Given any crossing to resolve, choose \(k\) bits of each diagonal. Write \(p\) for net oriented flow from \(a\) to \(c\) on the first set, \(q\) from \(b\) to \(d\) on the second. Both lie between \(-k\) and \(k\) and have the parity of \(k\).

On the cyclically oriented four sides \(ab,bc,cd,da\) use signed flows
\[
 (A,B,-A,-B),\qquad A=(p-q)/2,\quad B=(p+q)/2.
\]
The net outflows remain \((p,q,-p,-q)\). The integers satisfy
\(|A|+|B|=\max(|p|,|q|)\le k\). The slack is even, so set \(v=|B|\), \(u=k-v\), adding canceling pairs of bits to each horizontal edge as needed. Every bit in the child graph again has an orientation. Every vertex retains its divergence.

Repeat until there is no heavy crossing. Termination uses the [energy drop](PrimeOrbFlow29.lean), at least \(2k\) for each move. In particular, **any** rule for selecting which eligible crossing to resolve next works. Neither the table values nor the choice of a maximum cut need to be updated.

## A single parity correction

Fix the physical split \(l\). An integral maximum flow between the positive and negative parts of \(l\) gives a partial orientation of the bits, with net outflow vector \(z\) and
\[
  \sum_i(l_i-z_i)_+=d_G(l).
\]
Orient the unused edges so that their divergence is \(0\) at vertices of even residual degree and \(\pm1\) at the others. For example join the odd vertices in pairs, follow closed trails in the resulting even graph, orient them along those trails, and erase the extra edges. Both this orientation and its complete reversal work.

Write \(e_i\) for the added divergence. For an integer \(t\),
\[
 \tfrac12((t-e_i)_++(t+e_i)_+)=t_+
                  +\tfrac12[|e_i|=1,\ t=0].
\]
With \(t=l_i-z_i\), the bracket requires \(i\in P\), since \(l_i\) has parity \(b_i\) and the completed divergence has parity \(g_i\). Choose the better of the two orientations.

For its completed divergence \(z'\), choose an outcome \(H\) preserving \(z'\) throughout as above. Since \(z'(S)\le c_H(S)\) on every cut,
\[
 d_H(l)\le\sum_i(l_i-z'_i)_+\le d_G(l)+\lfloor|P|/2\rfloor.
\]
This proves the stated bound. The orienting step replaces the loss of at most one bit **per move** in the [earlier argument](depth/fixedleg/Ranks.md).

The parity loss is sometimes necessary. Let \(G\) have just the two diagonals of a square, each of odd width \(k\), and take physical widths \((k,0,k,0)\). Use \(l=(k,0,-k,0)\), so \(d_G(l)=0\) and \(|P|=2\). Every heavy-noncrossing outcome must perform the move. It can route at most \(2\min(u,v)\le k-1\) bits between the two occupied sites. Equality is attained. Thus \(\Delta=1\). Several disjoint consecutive four-site blocks attain equality additively.

## Exact cost of orienting all bits

There is also a formula for the least loss **within the orientation method**. Put \(f(S)=l(S)-c_G(S)\) and
\[
 d_G^\circ(l)=\min_{\text{full orientations }z}\sum_i(l_i-z_i)_+ .
\]
Then
\[
 \boxed{d_G^\circ(l)=
  \max_{A\subseteq B\subseteq V}\frac{f(A)+f(B)+|P\cap(B\setminus A)|}{2}.}
 \tag{1}
\]
This is the best charge estimate carried by one full orientation. Some reachable graphs may do better by allowing unused bits to stay unoriented.

For the lower bound fix an orientation and put \(t_i=l_i-z_i\). On \(A\) use \(t_+\ge t\), outside \(B\) use \(t_+\ge0\), and on \(B\setminus A\) use
\(t_+\ge(t+[t\text{ odd}])/2\). Sum and use \(z(A)\le c_G(A)\), \(z(B)\le c_G(B)\).

For equality take a minimizing orientation. No directed path can go from \(t\le-1\) to \(t\ge2\), nor from \(t\le-2\) to \(t\ge1\). Reversing the arrows on a simple such path adds two to the initial \(t\), subtracts two from the final one and leaves all the others alone, strictly lowering the cost.

Take \(A\) to be all vertices with a directed path to a vertex with \(t\ge2\), and \(B\) similarly for \(t\ge1\), including paths of length zero. There is no entering edge at either set, so the two cut inequalities are equalities. On \(A\) we have \(t\ge0\), outside \(B\) we have \(t\le0\), and on \(B\setminus A\) only \(-1,0,1\) can occur. Thus every pointwise inequality used above is also an equality. This proves (1). It gives an algorithm by path reversals from any orientation, since the cost strictly decreases until the certificate applies.

In particular, the full orientation has **zero** extra cost at this split if and only if
\[
 |P\cap(B\setminus A)|\le
  (d_G(l)-f(A))+(d_G(l)-f(B))\qquad(A\subseteq B).
\]
Only the nested cuts with small slack matter.
