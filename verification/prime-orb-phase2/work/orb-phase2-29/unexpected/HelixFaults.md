# Twelve faulty visits to the ellipse cylinder

**Written result with finite integer checks.** At height \(A+2B=12\), take one unknown fixed ellipse and \(d\) [independent prime axes](../../../../liu-cylinder/research/hankel/EllipseTower.lean#L11). A visit gives its integer count at a chosen vector of nonnegative exponents. Require recovery of the entire [scalar trace](../../../../liu-cylinder/research/hankel/HelixAllTraces.lean#L13). The following capacities and smallest maximum exponent at capacity are exact for twelve fixed visits. Repetitions are allowed.

| Required distance \(q\) | Maximum axes | Smallest maximum exponent | Example guarantee |
|---:|---:|---:|---|
| 1 | 924 | 1 | All answers reliable |
| 2 | 132 | 1 | One erasure |
| 3 | 22 | 1 | One incorrect count |
| 4 | 4 | 3 | One incorrect and one erased |
| 5 | 2 | 3 | Two incorrect |
| 6 | 2 | 3 | Two incorrect and one erased |
| 7 | 1 | 4 | Three incorrect |
| 8 | 1 | 5 | Three incorrect and one erased |
| 9 through 12 | No positive dimension | — | Eight or more erasures |

The distance between two traces counts visits with different answers. Correcting \(e\) incorrect counts and \(s\) known erasures requires and suffices to have distance \(q=2e+s+1\) between every distinct pair. Indeed, delete the erased positions and use the triangle inequality. Conversely one can erase at most \(s\) differences and divide up to \(2e\) remaining differences between two candidate explanations. The [forward adaptive theorem](HelixForward.md) gives \(2e+s+2\) visits for every \(d\ge2\).

## Why the existing interface allows a distance argument

Write \(x_i=1+v_{p_i}(n)\), \(P=\prod_i x_i\mid6\). A phase row \(j\bmod3\) sees this pattern if every \(x_i+j_i\) is nonzero modulo three. In the [exact model](HelixForward.md#the-actual-scalar-model), the second coefficient is visible exactly on these rows. Every affordable pattern must be seen at least \(q\) times. Otherwise the [hidden pair of traces](../../../../liu-cylinder/research/hankel/HelixCover.lean#L22) agrees outside fewer than \(q\) visits.

Conversely, one can simultaneously lift any such repeated cover by whole turns. For **each row once** use [select_phase](../../../../liu-cylinder/research/hankel/HelixSelectPhase.lean) so agreement there implies agreement on its whole phase. For distinct traces choose the profile of the first. Every row seeing it must give distinct answers by the same phase argument as [realize_cover](../../../../liu-cylinder/research/hankel/HelixCover.lean#L49). This supplies one common schedule for every deletion pattern. Independently choosing a schedule after deleting rows would change the quantifiers.

The feasible digit patterns have at most one zero and one two, all other coordinates one. This also follows directly by assigning a factor three and a factor two, as in [HelixThinPatterns](../../../../liu-cylinder/research/hankel/HelixThinPatterns.lean). A binary phase row has entries 0 or 1. Let \(S_i\) be the subset of visits using 1 on axis \(i\). For \(d\ge2\) the repeated cover criterion for binary phases is precisely
\[
 |S_i\setminus S_j|\ge q\qquad(i\ne j). \tag{1}
\]
This is forced by a zero at \(i\) and a two at \(j\). Single exceptional digits and the all-ones pattern are covered as well. If each row selects at least four axes, [binary_exact](../../../../liu-cylinder/research/hankel/HelixBinaryExact.lean#L14) gives distance \(q\) with literal binary exponents. Indeed after deleting any \(q-1\) visits the remaining subsets still witness each ordered pair and every remaining row retains its original number of selected axes.

For arbitrary phases, call a row exceptional if it uses a 2, which misses digit 1. As in [markOne](../../../../liu-cylinder/research/hankel/HelixVisitSets.lean#L17), mark one such coordinate per exceptional row. If there are \(b\) exceptional rows, at least \(d-b\) unmarked axes satisfy (1) on the \(m-b\) other visits, since a pattern with both exceptional digits on unmarked axes fails every marked row. Here \(m\) denotes the total number of visits. This argument applies even with arbitrarily large actual offsets.

## One erased count and the five-subset design

For \(q=2\) on \(n\) binary rows, the sets obtained by deleting one element of one \(S_i\) form an antichain without repetitions. A containment across two axes would leave at most one element of the first outside the second. Counting intersections with a uniformly random full chain of subsets gives
\[
 \sum_i \frac{|S_i|}{\binom n{|S_i|-1}}
 =\sum_i \frac{n-|S_i|+1}{\binom n{|S_i|}}\le1 .
\]
Apply the same bound to the complements and average. Thus the number of axes is at most \(2\binom n{\lfloor n/2\rfloor}/(n+2)\) whenever there are at least two. With twelve visits and \(b>0\) exceptional rows this gives at most
\[
 b+\max\left(1,2\binom{12-b}{\lfloor(12-b)/2\rfloor}/(14-b)\right)<132
\]
for \(1\le b\le12\). With no exceptional rows the bound is exactly 132. Equality forces every axis label to have six elements. Their five-subsets must partition all \(\binom{12}5\) five-subsets of the visits. In other words the labels form a Steiner system \(S(5,6,12)\).

A construction needing only 729 short words is in [the checker](HelixFaults.py). Take a \(6\times6\) matrix \(Q\) indexed by \(\infty,\mathbb Z/5\), zero diagonal, ones between \(\infty\) and the finite indices, and quadratic character of \(i-j\) elsewhere. Take all ternary words \((v,vQ)\) modulo three and keep the distinct supports of size six. The integer enumeration verifies 132 blocks, every five-subset exactly once, 66 selected axes per row, and directed distance two. Thus binary exponents suffice. At \(q=1\) the corresponding six-subset family has 924 axes, with optimality given by [capacity_twelve](../../../../liu-cylinder/research/hankel/HelixVisitCapacity.lean#L27).

## A general Hadamard characterization

**For \(m=4q\ge8\), the maximum at distance \(q\) is at most \(2m-2\), with equality if and only if a Hadamard matrix of order \(m\) exists.** Here a Hadamard matrix has entries \(\pm1\) and orthogonal rows. Moreover equality forces the phases to be binary, with axis vectors given by all positive and negative copies of the nonconstant rows of such a matrix after normalization.

If \(b>0\) rows are exceptional, the \(D\) unmarked columns have pairwise Hamming distance at least \(2q=m/2\) on \(m-b\) positions. Summing over unordered pairs yields \(\binom D2 m/2\le(m-b)D^2/4\), so \(D\le m/b\). Therefore \(d\le b+m/b\le m+1<2m-2\).

For binary phases represent \(S_i\) by \(v_i=2\mathbf1_{S_i}-\mathbf1\), let \(s_i\) be its coordinate sum and project to \(u_i=v_i-(s_i/m)\mathbf1\). For \(d\ge2\) these are nonzero. Condition (1) in both directions gives
\[
 v_i\cdot v_j\le-|s_i-s_j|,\qquad
 u_i\cdot u_j\le-|s_i-s_j|-s_i s_j/m\le0.
\]
The last bound is strict when at least one sum is nonzero, using \(|s_i|<m\). Normalize the \(u_i\) to length one and let \(G\) be their Gram matrix. Since every off-diagonal entry is in \([-1,0]\), its square is at most its negative. Hence
\[
 \frac{d^2}{m-1}\le\mathop{\mathrm{tr}}\nolimits(G^2)
 \le 2d-\mathbf1^\mathsf{T}G\mathbf1\le2d .
\]
The first inequality is Cauchy on the nonzero eigenvalues. Equality forces zero vector sum and every off-diagonal inner product to be zero or minus one. Every vector has exactly one opposite and is orthogonal to all others. All \(s_i\) vanish by strictness above. Pick one from each opposite pair and add the all-ones row. The resulting \(m\) sign rows are orthogonal.

Conversely normalize one row of a Hadamard matrix to all ones by column sign changes and use both signs of each remaining row. Every vector is balanced. Distinct nonopposite vectors differ in \(m/4\) positions in each direction and opposite pairs in \(m/2\). Every visit selects \(m-1\) axes, so literal binary exponents suffice by the puncturing argument. For \(m=12\) the checker uses the first row and column all ones, remaining diagonal entries minus one, and quadratic character of \(i-j\) modulo eleven elsewhere. It verifies orthogonality and all directed distances. This gives 22 axes at distance three.

## Higher distances and the exponent minima

For \(d\ge3\), each binary phase row sees at most \(\lfloor d^2/4\rfloor\) ordered zero-two pairs. A row with one exceptional entry sees at most \(d-1\), one with two sees at most two, and further exceptional entries see none. Counting all ordered pairs gives \(qd(d-1)\le12\lfloor d^2/4\rfloor\). Thus \(q=4\) allows at most four axes, while \(q\ge5\) excludes three or more. At four axes and distance four every row must attain equality, so it has two ones and two zeros modulo three. If all exponents are at most two, the two genuine traces
\[
 (x,u)=((1,1,1,1),-12),\qquad ((1,1,1,2),12)
\]
both return 12 on every such row. Replacing both zero exponents by three and using every two-subset twice gives distance four by the finite test.

At two axes, each row sees at most two of the four single exceptional patterns (one zero or one two). Hence \(4q\le24\). The four offsets \((0,1),(1,0),(3,1),(1,3)\) each used three times give distance six. At one axis every row reaches exactly two of three possible digits, so \(3q\le24\). Use offsets 0 through 4 with multiplicities \(2,2,3,3,2\) for distance seven. Use \(3,4,5\) four times each for distance eight.

For the remaining small bounds [HelixFaults.py](HelixFaults.py) checks all 60, 24 and 12 trace models for four, two and one axes respectively. For the lower bounds on exponent caps, enumerate every multiset of twelve allowed locations and reject it if some pair of traces agrees more than \(12-q\) times. Only inclusion-maximal agreement sets are needed. The 125,970 multisets for two axes and cap two all fail distance five. The 455 multisets for one axis and cap three all fail distance seven, and the 1,820 for cap four all fail distance eight. These are finite integer proofs by exhaustion with reproducible output. Exponent zero alone cannot even separate all labels in the larger dimensions.

## Verification scope

All generalizations here are written proofs. The exact finite tables use the accompanying integer script. The existing joint replay pin is Lean 4.37.0 at d5ae7949103f0147ef65308906aa8228525d6e9a524d36320c08011b0071d2fb. The joint library and cylinder check entries were verified by hardlink identity and SHA256.

| Module | SHA256 |
|---|---|
| HelixBinaryExact | 34d80e7a614738717aadbc376578f054d96a62fbcba154a04b66f24e53a5bc18 |
| HelixCover | d05cd379e27bbf6a3b2cfc555ec1026c6d34c1c5b805349de96bf1bbd1086d25 |
| HelixVisitCapacity | 7251cdd4da457e233b52268c6641f5b4bd85811cb7138f8654847d49f06c0958 |

MCP erh437 occurrence 2567822 identifies binary_exact. The bounded full audit truncated at 4,999 nodes, so no independent dependency claim is inferred. No additional build was run.
