# Which ellipse mixtures can be told apart?

**Written results and direct integer counts.** Let \(A(n)\) count all integer solutions to \(x^2+xy+6y^2=n\), and \(B(n)\) those to \(2x^2+xy+3y^2=n\). The following examples concern actual starts, including the height-12 census examined in [the fixed-visit theorem](HelixFaults.md). All axes below are independent balanced primes as in [the grid formula](../../../../liu-cylinder/research/hankel/HelixCorners.lean#L54).

## Four axes give an exact two-start collision

For every divisor \(m\mid2262=2\cdot3\cdot13\cdot29\),
\[
 A(12m)+A(4901m)=A(116m)+A(507m).
\]
All four starting pairs \((A,B)\) are \((4,4)\). Taking \(m=116=2^2\cdot29\) gives **30 on the left and 34 on the right**. Thus even knowing the chosen ellipse and that there are exactly two starts does not make all binary visits sufficient on these four axes. For five or more axes [the aggregate theorem](HelixSums.md) makes all binary readings sufficient to recover the complete sum at this height.

The [integer verification](HelixAggregate.py) directly counts points using
\[
 4an=(2ax+y)^2+23y^2,\qquad a=1,2,
\]
including the congruence on the square root and both signs. It also checks the example without any assumption on the grid law. For the general interpretation see [axes_2_3_29](../../../../liu-cylinder/research/hankel/HelixTracePopulation.lean#L42) and [turn13](../../../../liu-cylinder/research/hankel/HelixPalette.lean#L10).

Here is why the collision occurs. Write \(F_{ij}(m)=A(p_i p_j^2m)\), \(i\ne j\). On a binary multiplier with exponent vector \(v\), put \(g_i=1+v_i\), \(a_i=1/g_i=1-v_i/2\). The mass of the \(ij\) reading is
\[
 2\prod_h g_h\, (1+a_i)(1+2a_j).
\]
Its contribution from twice the difference is \(4(-1)^{|v|}(1-v_i)v_j\), since the two exceptional local characters read \(\chi(2+v_i)\) and \(\chi(3+v_j)\). Three times the count is the sum of these two expressions. Take the rectangular difference \(F_{ij}+F_{kl}-F_{il}-F_{kj}\) on four distinct indices. Three times this difference equals
\[
 \big(2^{|v|}-4(-1)^{|v|}\big)(v_i-v_k)(v_j-v_l).
\]
On exactly four axes a nonzero product of differences requires \(|v|=2\), where the prefactor vanishes. Taking \((p_i,p_k,p_j,p_l)=(3,29,2,13)\) gives the displayed starts. An additional independent axis switched on breaks this cancellation.

## A stronger ambiguity survives every positive multiplier

For the same family \(F_{ij}(m)\), and for **either** ellipse throughout, reverse the directions of a cycle of edges. The sum over these starts remains unchanged for every positive \(m\), including multipliers outside the selected prime list. For instance for \(F=A\) or \(B\),
\[
 \boxed{F(18m)+F(507m)+F(52m)=F(12m)+F(117m)+F(338m).}
\]
This uses the triangle of primes \(2,3,13\). Indeed [the four-term shift relation](ShiftRing.md) gives
\[
 F(p_i p_j^2 m)-F(p_j p_i^2m)=F(p_jm)-F(p_im).
\]
The oriented differences telescope. More generally for any three distinct selected primes and any three fixed nonnegative exponents, the sum over the three even permutations of those exponents equals the sum over the three odd permutations. By [strip](../../../../liu-cylinder/research/hankel/HelixCorners.lean#L69) split the multiplier into selected exponents \(b_i\) and a common residual. The alternating sum factors on the mass side as a determinant of \(1+b_i+a_j\), of rank at most two. On the difference side its determinant is that of \(\chi(1+b_i+a_j)\), whose rows are combinations of at most two independent translates since the three translates sum to zero. Both determinants vanish.

## Complete classification for the directed starts

In the family of starts \(p_i p_j^2\), two real weighted sums of the same ellipse agree at all multipliers exactly when their directed edge weights \(w_{ij}\) give the same

* unoriented totals \(w_{ij}+w_{ji}\) on each pair,
* outgoing totals \(\sum_{j\ne i}w_{ij}\) at every vertex.

For sufficiency, subtract both weight arrays. The difference is antisymmetric with zero outgoing totals, so the telescoping identity already proves vanishing. For necessity restrict to products of the selected primes and compare the mass polynomials separately. A sum of mass and periodic terms can vanish identically only if each vanishes, by [the direct sum argument](HelixSums.md#two-spaces-of-functions). In arbitrary exponent variables \(g_i=1+v_i\) the mass expression is still \(2\prod g_h(1+1/g_i)(1+2/g_j)\). Its monomial omitting \(i,j\) has summed coefficient \(4(w_{ij}+w_{ji})\). The monomial omitting \(i\) has coefficient twice the outgoing total plus four times the incoming total. With unoriented totals already determined, this gives the outgoing totals.

The rank of this dictionary for \(d\ge2\) is \(\binom d2+d-1\). Indeed the unoriented totals can be prescribed arbitrarily, then adding antisymmetric weights on the edges of a star varies the outgoing totals by every vector of sum zero. The kernel is the cycle space, generated integrally by triangles through one fixed vertex. To see this, subtract triangle circulations to eliminate each edge away from the fixed vertex. A circulation supported on the remaining star is zero. For nonnegative integer mixtures a nontrivial collision requires at least three summands per side, since after canceling common edges a nonzero directed circulation with no opposing pair must contain a cycle of length at least three. The triangle attains equality.

The check log includes direct lattice tests of the triangle for both ellipses through 40 multipliers. Its validity for all multipliers follows from the written identities.
