# Six slots give cubics, tagged slots give quintics

This is the corrected version of [the original calculation](../../hex-final31/Fibers.md). The [independent review, §6](second-read/Review.md) gives the failure at \((aoz)^2,(bkk)^2\) and the check through degree 12. The split now depends on the sign of \(h\).

Use the chart in [the common reference calculation](../../phase-common29/README.md), including **DB** at slot \(z\). The columns in order \(a,b,c,o,z,k\) are
\[
P=((0,1,-1),(-1,0,1),(1,-1,0),(0,1,1),(1,0,1),(1,1,0)).
\]
Write \(R\) for the sum of the columns in a word and \(R'\) for the sum after interchanging \(a,b,c\) with \(o,z,k\) respectively. The [rotor](../../orb-three29/JointRotor.lean) gives tags \(1,4,7,-1,-4,-7\) in \(G=(\mathbb Z/9)^\times\). Multiply them to obtain \(T\). In particular, the group law on tags is multiplication, even when the paper writes its group additively.

The slots all occur. In order, witnesses \((p,h,d)\) are
\[
(127,4,5),(31,4,-1),(151,4,-7),(41,2,3),(29,2,-3),(233,2,-9).
\]
Each prime equals \(2h^2+hd+3d^2\), with \(d\equiv rh\bmod9\) at precisely the corresponding [probe slope](../../phase-probe-orb29/ProbeSix18.lean) \(r=8,2,14,6,12,0\). We sample slot letters with replacement. These are integer unit counts. The joint statistic \((R,T)\) is a choice to retain both data, with no assertion that one physical measurement returns both. No assumption of independent prime occurrences in an arithmetic window is needed for the fiber calculation.

## Complete list of generator degrees

Fix word length in every row. By Theorem 1.1 of [Entropy curvature and the degrees of additive relations](../../hex-final31/papers/2612.13351v1.txt), the number of connected components of a feasible letter graph minus one counts the minimal generators at that total. For any full-support iid law the nonzero common information degrees are exactly the listed degrees.

| Reading | Ambient group | Minimal generators |
|---|---|---|
| \(T\) | \(G\) | 15 quadrics |
| \(R\) | \(\mathbb Z^3\) | Three cubics |
| \((R,T)\) | \(\mathbb Z^3\times G\) | Three quintics |
| \((R,R')\) | \(\mathbb Z^6\) | None |

For tags alone every product is a slot. Replace any two letters by their product and the identity to reduce to a canonical word. The 21 unordered pairs give six totals, with disjoint pairs inside each, hence \(21-6=15\). For paired readings the six stacked columns have Gram matrix \(4I\), so there is only one multiset at each attainable total.

The full disconnected fibers for \(R\) are
\[
aoz=bkk,\qquad azz=cok,\qquad bzk=coo.
\]
For instance \(aoz\) and \(bkk\) both give \((1,2,1)\), but their tags are 4 and 7. Keeping the tag changes the complete list to
\[
aazzz=bckkk,\qquad abzzz=ccooo,\qquad acooo=bbkkk .
\]
The first has total \(((3,2,1),8)\). Under uniform sampling its two components have conditional probabilities \(1/3,2/3\) from the 10 and 20 word orderings. Thus \(C_5=90H(1/3,2/3)/6^5\) for this joint reading, using the same split on all three fibers. Forgetting the tag makes this very quintic reducible via \(aazzz\to acokz\to bckkk\).

## Why no higher degree is needed

Subtract two count vectors of the same length and same \(R\). Dotting with \((1,1,1)\) gives equal inner counts \(o+z+k\), hence equal outer counts \(a+b+c\). Solving the three coordinates now gives the difference
\[
(x,y,h,\ h-y,x-h,y-x),\qquad x+y+h=0.
\]
The tag ratio is \(4^{y+2h+(x-h)+2(y-x)}=4^{h-x}\) in \(G\), since inner signs cancel and \(4^3=1\). Keeping \(T\) therefore requires exactly \(x\equiv y\equiv h\pmod3\).

For a nonzero difference reverse the comparison if necessary and cyclically permute both triples so \(x>0,\ y,h\le0\). These operations preserve the displayed conditions. Measure distance by the sum of the positive outer differences, currently \(x\).

* Without tags, first take \(h<0\). Then \(x\ge1\) and \(x-h\ge2\), so the first word contains \(azz\). Replace it by \(cok\). The new outer difference \((x-1,y,h+1)\) has positive mass \(x-1\). If \(h=0\), then \(y=-x\). The differences in slots \(o,z\) are both \(x\), so use \(aoz\to bkk\). This gives \((x-1,y+1,0)\), also of positive mass \(x-1\). The second case includes \(x>1\).
* With tags, the congruences imply \(x\ge2\) and \(x-h\ge3\). Replace \(aazzz\) by \(bckkk\). The new outer difference is \((x-2,y+1,h+1)\). At most one of \(y,h\) is zero, so distance strictly decreases.

At distance zero the two words agree as multisets. This proves generation by the listed moves and their cyclic copies. In any higher degree each move retains a letter, hence connects its two words in the feasible letter graph. At the indicated degree the three moves have distinct totals and each has disjoint sides, so each such fiber consists precisely of its two multisets. This establishes minimality in the entire six-letter alphabet.

[Fibers.py](../../hex-final31/Fibers.py) verifies the witnesses and enumerates every multiset fiber for all four readings through length 12. Run `python -B work/hex-final31/Fibers.py` from the workspace root. The unbounded argument above is a written proof.
