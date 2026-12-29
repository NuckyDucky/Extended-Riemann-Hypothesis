# Four-site flow to a width-w contraction

This is a proof plan. The flow API is in ../orb-phase2-29/PrimeOrbFlowSquare29.lean
(lines 47–105, log PrimeOrbFlowSquare29-2.log). The local face API is in
../orb-librarian-faces29/OrbFaces29.lean (lines 14–15 and 66–69).

## Fix the leaf and keep the width

Given Q : Polygon 4 w 4 with Q.Small H, Noncrossing (Q.web.Fat k), and
Flow k (Flow.start w) Q.web.cost, apply Flow.residue. For a Flat leaf,
first rewrite the initial quote using the actual start equality. Loose
alone retains incidence bounds and forgets the flow. Keep the outer
Almost approximation and exponent separate from the exact leaf expansion.

Flow.residue gives u,v with u+v+r ≤ w and Q.web.cost = Flow.profile u v r
for r = w%k. Flow.values supplies the following widths.

| Quad fields | Web29 edges | width |
| --- | --- | --- |
| e12, e34 | e01, e23 | u |
| e23, e14 | e12, e03 | v |
| e13, e24 | e02, e13 | r |

All loops have width zero. The edges agree definitionally after expanding
Flow.square and Quad projections. Use change on the six equalities to
display Web29 names. Take the entire existential from Faces29.faces Q enc hQ,
unfold Faces29.Tables in it and rewrite the six widths before destructuring.
This avoids casting an already chosen dependent table and its slice identity.
The resulting type is Six29.Faces w u v u v r r with bound 2^(2*H*w).
The slice sums are ordered 02,13,01,23,12,03. Apply the parity expansion
and compose the two equalities at the original four labels. Each integer
contract has exponent zero. At the Flat level retain the original exponent
on every term originating at that leaf.

This width-w statement concerns each fixed enc : Fin 4 → Label w → Msg w.
For all messages without an encoding restriction, Broad29.broad uses width
32*w. Do not identify a pair of w-bit coordinates with one w-bit label.

## Threshold and count

Flow.normal gives d+n*k=w. Noncrossing implies d<k by the two actual
diagonals, even at width zero. Thus k=0 has no such leaf. The natural
convention w%0=w cannot justify a strict bound. At J>0 and J*J≤w,
J≤w/J=k, and Flow.fixed_scale directly supplies r=w%J=w%k<J.
At J=1 this gives r=0, hence one term.

For this routing, isolate the full 13 label and h bits of 02. The 02
packing is ((Label p × Label q) × Label h) ≃ Label r. The common padded
widths are u+max p q and v+max p q. With h=r%2 and p=q=r/2 these fit
and give exactly 2^(r+r%2) indices. If odd with spare capacity, take
h=0, p=r-r/2 and q=r/2. The two widths then sum to u+v+r+1≤w.
The least residual h for this routing is one exactly for tight odd r.
Otherwise it is zero. Rotation exchanges u and v and preserves both the
tightness and parity test. No second family or rotation factor is needed.
This is no lower bound on arbitrary tensor decompositions.

For a uniform family across Flat leaves use h=r%2 even when some have
spare width. Thus the total count is ≤2^(D+r+r%2) for ≤2^D leaves.
The residual exponent r+r%2≤J, and ≤J-1 when J is odd. If every leaf
has spare width or r is even, use h=0 uniformly. For mixed leaves one may
use a dependent sum of indices or keep the uniform parity choice.
