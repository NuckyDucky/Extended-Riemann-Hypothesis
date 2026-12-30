# Polynomial digit lifting

Written review of [Toom](../../../drafts/orb-phase2-29/PrimeOrbToom29.lean.txt) in progress, [the earlier finite-family lift](../simultaneous/digit/PrimeOrbDigitBudget29.lean) and [the actual consumer](../../../../liu-cylinder/research/prime-orb/comparison/CylinderRelation.lean#L27). No new Lean check.

## One mark for all terms

Use \(d\ge2\) **digits**, so the degree parameter in Toom.compose is \(d-1\). Let
\[
 L=\lfloor s/d\rfloor+1,\quad B=2^L,\quad M=4(d-1).
\]
Then \(2^s<B^d\), including the endpoints. Standard digits of the absolute value times the original sign give \(P_x(B)=x\), degree below \(d\), with coefficients in \([1-B,B-1]\). Evaluate all four faces at the same integer \(j\in[0,M]\) in every summand. The raw pairing with any common integer \(f\) is a polynomial \(F\) of degree at most \(M\), including when \(F=0\). Consecutive values determine \(F(B)\). A safe child height is
\[
 t=L+1+\lceil(d-1)\log_2 M\rceil
\]
by \(\sum_{i<d}M^i\le2M^{d-1}\). The centered grid \([-M/2,M/2]\) works too, with \(M\) replaced by \(M/2\) in this bound.

All descendants preserve \(u,v\), the capacity inequality and cyclic order. Each leaf is a signed ternary table in the project's Binary convention, with exponent zero. CylinderTest.read ignores the original exponent. This argument alone never changes a scaled or rounded evaluation into a raw one. For finite \(I\), plan the lists before \(f\) and enumerate the disjoint union of leaves. If its cardinality \(\sum_i m_i\le2^{\lfloor w/D\rfloor}\), invoke Tests once. The same \(f\), its bound \(2^{Cw}\) and its target nonvanishing all survive. Empty lists and \(s=0\) are allowed. For a common \(s=B_0 w\) supplied by Small, replace the earlier \((B_0w+1)^4\) per-term count by the chosen plan cost.

## Growth

For fixed \(d\) the recursion
\(N(s)\le(4d-3)N(s/d+O_d(1))\)
with bounded terminal heights costs \(O_d((s+1)^{\log_d(4d-3)})\), hence \(O_\epsilon((s+1)^{1+\epsilon})\) for suitable fixed \(d\). Use the earlier four-digit-index lift at the bounded terminal heights.

For \(d=\lfloor\sqrt s/(\log s)^2\rfloor\) above a sufficiently large constant, the child satisfies
\[
 t=\Theta(\sqrt s(\log s)^2),\qquad
 (4d-3)t\le4s(1+O((\log s)^{-3})).
\]
Write \(x=\log s\). The next log height \(x'\) is at most \(x/2+2\log x+O(1)\le3x/4\) for large \(x\). Moreover \(x'-6\log x'\le(x-6\log x)/2\) there. The number of levels is at most \(\log_2\log s+O(1)\), and the sum of \(x^{-3}\) over those levels is bounded by a geometric series going backwards. Multiplying the normalized costs therefore gives
\[
 N(s)=O((s+1)\log^2(s+2)).
\]

## Exact modular and tolerance controls

If the first node is \(a\le B\), integer finite differences give
\[
 F(B)=\sum_{j=0}^M\binom{B-a}j\Delta^jF(a),\qquad
 \Delta^jF(a)=\sum_{i=0}^j(-1)^{j-i}\binom ji F(a+i).
\]
For example expand the positive integer power of the shift \(1+\Delta\), since \(\Delta^{M+1}F=0\). This proves recovery modulo **every** positive modulus without any division in that ring. Distinct residues of the nodes are unnecessary. If \(|F(a+i)|\le E\) then
\[
 |F(B)|\le E\sum_{j=0}^M2^j\binom{B-a}j .
\]
For the grid starting at zero one can instead use \(E(2B)^M/M!\) when \(B>M\), by the integer-valued Lagrange coefficients whose absolute values are at most \(B^M/(i!(M-i)!)\). If \(B\le M\) the desired value is already a node. At any level this gives a safe error amplification with binary logarithm at most \(M(L+1)\). The sum over a branch is at most \(4s+O(\sqrt{s}/\log s)\) in the variable schedule, since
\[
 M(L+1)+4t\le4s+O(d\log d)
\]
and the later \(d\log d\) shrink geometrically past a fixed threshold. Fixed \(d\) instead gives \(4s+O_d(\log(s+2))\). The base-case tolerances cost a fixed constant for bounded terminal heights. In particular exact tests incur no tolerance loss. A single congruence becomes exact for a zero residue if the modulus exceeds \(2^{Cw+4w+2(u+v)+4s}\), by direct counting of outer and edge labels. No modulus or tolerance assumption is required for the original Tests.

## A limitation of this recursion

For the canonical signed-magnitude digits above, an \(O(s)\) bound cannot come just from picking a clever sequence of arities while passing full child height caps. In fact the variable schedule has the right order within that specific model. Even allow a different cap and new split at each sample. Assume the rule charges one recursive call for each distinct integer node, each child must handle the full interval of its passed height, and the only direct terminal rule is the prior \((s+1)^4\) expansion or a fixed bounded-height table of positive costs. This is a statement about the counting recurrence only.

Set \(k=\lfloor s/L\rfloor,\ D'=k+1\). For sufficiently large \(s\), \(2\le D'\le d\). At least \(4D'-3\) integer samples are used. When \(L\ge2\), every child cap is at least \(L\) by the single digit \(2^L-1>2^{L-1}\). For \(|j|\ge2\), the allowed parent input \((2^L-1)2^{L(k-1)}\) requires cap at least \(L+k-2\), and at least \(L+k-1\) when \(L\ge2\). Use the potential \(\Phi(s)=s(\log s)^2\) for \(s\ge2\), zero otherwise.

- If \(D'\le s^{1/3}\), then \(L>s/D'\) and \(L\ge2\). The children's total potential divided by that of the parent is at least \((4-3/D')(2/3)^2>1\).
- If \(D'>s^{1/3}\), discard at most three nodes of magnitude below two. Even for \(L=1\), each remaining cap is at least \(L+D'-3>s/D'+D'-3\ge 2\sqrt s-3\), and also at least \(s/D'\). The ratio of summed potentials is at least
\[
 (4-6/D')\left(\frac{\log(2\sqrt s-3)}{\log s}\right)^2>1
\]
for all sufficiently large \(s\), since \(1/\log s\) dominates \(s^{-1/3}\).

Thus every such finite tree costs \(\Omega(s\log^2 s)\) by summing down to a fixed threshold. This proof leaves open constructions using restricted child alphabets, cancellation or reuse across samples, or a different factorization of the marked tests.

## A universal lower bound for Plan

Every width-preserving Plan of cost \(m\) satisfies
\[
 m\ \ge\ 4\Big\lceil\log_3(2^{s+1}+1)\Big\rceil-3.
\]
Use \(u=v=0\) and sufficiently many external labels to realize the vector \(x\) listing every integer from \(-2^s\) through \(2^s\) on each face, with repetitions if needed. The raw column is \(x^{\otimes4}\). Since the implication for the mark holds for **all** integer marks, rational linear duality after clearing denominators places this column in the rational span of the leaf columns. Every leaf is a product of four ternary vectors because the two widths are unchanged. Choose an independent minimal sublist of \(m'\le m\) leaf columns. Adjoining the target gives a circuit, meaning a minimally dependent set.

In each mode let \(r_i\) be the span dimension of the factors in this circuit. Contracting the other modes shows that \(x\) belongs to the span of just the ternary factors, for example by fixing their target entries to 1 in the other modes. A basis of \(r_i\) ternary vectors allows at most \(3^{r_i}\) distinct coordinate values. Thus \(3^{r_i}\ge2^{s+1}+1\).

Here is the elementary dimension inequality used to combine those bounds. A connected list of nonzero tensors \(a_j\otimes b_j\), meaning that no nontrivial partition gives complementary spans in the total span, has dimension at least \(\mathop{\mathrm{rank}}\nolimits(a)+\mathop{\mathrm{rank}}\nolimits(b)-1\). Choose a basis of product tensors from the list. Begin with one basis member and add basis members using supports of the nonbasis expansions that meet both the old and unused sets. Such a support exists until all are used by connectedness. If \(t\) basis members are added, the nonbasis member minus its \(t\) new summands is a nonzero matrix \(M\) in the old span. Write \(M=AB^\top\) using those \(t+1\) columns, absorbing coefficients. Projecting columns of \(A\) modulo the old first factors gives \(\bar A B^\top=0\), hence \(\mathop{\mathrm{rank}}\nolimits\bar A+\mathop{\mathrm{rank}}\nolimits B\le t+1\). Projecting columns of \(B\) modulo the old second factors loses at least one dimension, since the nonzero row space of \(M\) is both in their span and in the span of \(B\). Consequently the two factor ranks grow by at most \(t\) in total. Nonbasis product factors lie in the corresponding basis factor spans, as follows by contraction. This proves the inequality.

For a circuit of products every list of grouped factors is connected. A direct-sum partition there would lift to one for the full products, contradicting minimal dependence. Iterating the two-factor inequality therefore gives \(m'\ge\sum_i r_i-3\), as claimed. This lower bound uses the stronger quantifier in Plan. A separator for one bounded box of integer marks need not enjoy the same rational-span implication.

## Linear lists when unused width is available

There is an actual linear bound for the Tests consumer if extra internal bits can fit within its existing capacity. It changes the edge dimensions, so it is a distinct conclusion from Plan.

The finite-difference rule followed by the terminal digit expansion gives a pointwise identity
\[
 \mathop{\mathrm{read}}\nolimits(t)=\sum_{\ell=1}^{M_s} c_\ell\mathop{\mathrm{read}}\nolimits(t_\ell),\quad
 M_s=O((s+1)\log^2(s+2)),\quad \sum_\ell |c_\ell|\le 2^{4s+o(s)}.
\]
All coefficients are integers. Split each \(c_\ell\) into signed binary digits. At one bit position take the signed sum of all its contributing leaves. That entire sum is one binary term of widths \(u+k,v+k\), where \(k=\lceil\log_2 M_s\rceil\). Attach a \(k\)-bit tag to each of the four edge labels. Each face checks equality of the two incoming tags, checks the tag encodes a contributing leaf and otherwise outputs zero. On a valid tag it uses that leaf's table, with the coefficient sign inserted on just one face. Connectivity forces all four tags equal and the internal summation counts each valid leaf once. Therefore \(4s+o(s)\) binary columns suffice whenever \(u+v+2k\le w\).

Even \(w-u-v\ge\epsilon\log_2(s+2)\) suffices for an \(O_\epsilon(s+1)\) list for any fixed \(\epsilon>0\). Run a fixed number \(j\) of the variable splits first, with \(2^{1-j}<\epsilon\), and apply the preceding binary packing separately in each subtree. After \(j\) levels the common height \(t\) satisfies \(\log_2 t=(2^{-j}+o(1))\log_2 s\). Packing needs \(2\log_2 M_t=(2^{1-j}+o(1))\log_2 s\) spare bits. The number of subtrees times their height is \(O_j(s)\) by the normalized cost inequality. Bounded exceptional heights use the old expansion. In all cases the disjoint union of final lists is tested with one common mark as before. No claim of unused capacity for saturated terms is implicit.
