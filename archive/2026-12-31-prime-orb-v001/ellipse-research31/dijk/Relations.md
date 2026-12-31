# Equal-sum relations on the signed winding shells

Written proof and exact finite tests. The new statements here have no Lean receipt. Existing loaded shell and source evidence is listed below.

## The result

Let
\[
 H(u,v)=u^2+\tfrac32uv+2v^2,\qquad
 W_n=\{(u,v)\in\mathbb Z^2:H(u,v)=n\}.
\]
For every odd positive integer \(n\), the signed vector alphabet is precisely the disjoint union of the two **full ordered, signed** representation sets transported by
\[
\begin{array}{rcll}
Q_0(x,y)=n &\longmapsto& (x-y,2y), & (x,y)=(u+v/2,v/2),\\
Q_1(x,y)=n &\longmapsto& (-2y,x+y), & (x,y)=(v+u/2,-u/2).
\end{array}
\]
Direct expansion gives \(H=Q_i\) under each map. Integrality of \(H\) forces at least one even coordinate, and odd energy excludes two even coordinates. Thus the inverse formulas recover the first set when \(v\) is even and the second when \(u\) is even. In particular \(\sum_{w\in W_n}\chi(w)=A(n)-B(n)=2a(n)\). The optional sign label below is this exact row sign. In a Dijk experiment it is an added integer coordinate, never a negative sampling probability.

Take distinct primes \(p,q>23\) each represented by \(2a^2+ab+3b^2\) and \(n=pq\). These are the two turn inputs in the form convention. No equidistribution or general multiplicativity result is required.

There are exactly three antipodal pairs in \(W_n\), say \(\pm x_1,\pm x_2,\pm x_3\), the first two with even second coordinate and the last with odd. Change orientations to obtain a primitive relation
\[
 l_1 x_1+l_2 x_2+l_3 x_3=0,\qquad l_i>0,\quad \gcd(l_1,l_2,l_3)=1.
\]
Compute \(l\) from absolute pairwise determinants divided by their gcd. After switching the first two directions if necessary, \(p\mid l_1,\ q\mid l_2\), \(l_1,l_2\) are odd, \(4\mid l_3\), and
\[
 D=\frac{l_1+l_2+l_3}{2}>\max(p,q)>\sqrt n.
\]
For words in this **actual signed vector alphabet**, compare equal lengths and equal vector sums. Allow one of three additive records. For odd \(n\) the sign \(\chi(u,v)=[u\text{ odd}]-[v\text{ odd}]\) is \(+1\) on the first two directions and \(-1\) on the third. Each direction label ignores orientation.

| Additional equality required | Independent quadratic generators | Higher degree | Number of indispensable higher binomials |
|---|---:|---:|---:|
| None | 2 | \(D\) | \(D^2+D+1-\tfrac12\sum_i l_i^2\) |
| Equal sum of \(\chi\) | 1 | \(D\) | \(1+\min(l_1,l_2)\) |
| Equal counts of each direction | 0 | \(2D\) | 1 |

These lists generate all relations. In each higher multidegree the full fiber has exactly two disjoint words up to order. Thus every listed higher binomial is indispensable up to scalar. The first count is at least \(3D-2\) since \(l_i\le D-1\) and the maximum sum of squares with sum \(2D\) and these bounds is attained at \(D-1,D-1,2\).

This concerns sums of vectors, with optional additional integer coordinates. The projective quotient \(W_n/\{\pm1\}\) alone has no canonical vector addition. Keeping just a single chosen representative of each of the three directions instead gives three affinely independent points on a strictly convex ellipse and no equal-length additive binomials. The distinction matters for the unsigned paired columns in [KaleidoscopeSmall](../../orb-three29/KaleidoscopeSmall.md).

## Check of the external criterion

The [original preprint, p. 2, Theorem 1.1](https://hexagonmath.org/pdf/2612.13351v1#page=2) is *Entropy curvature and the degrees of additive relations*, Hexagon 2612.13351v1. Its disclosure credits GPT-6.3 Astra prompted by Roelof van Dijk. [Local PDF](Dijk.pdf) SHA-256 bdea22f7f25c0bb01569be2fe7e5378f98ada3508fba894a939dc56a8d44ff67.

Use a finite alphabet of distinct letters in an abelian group, a strictly positive probability on every letter, independent samples from this common law, natural logarithms, and attained totals only. Here the groups are \(\mathbb Z^2,\mathbb Z^3,\mathbb Z^5\) for the three records. The homogeneous grading always includes length. At length \(k\ge2\), fix the sum \(t\). Join multisets of letters with that sum when they share a letter. The number of connected components minus one counts minimal new generators of that multidegree over the reals.

Here is a direct verification. The relation space in a fiber consists of coefficient vectors of sum zero, since all monomials map to the same basis element of the semigroup algebra. Multiples of lower-degree relations are precisely the span of differences between multisets sharing a letter, by factoring a common variable and expanding in differences. A graph edge span has codimension one per component, so inside the relation space the quotient has dimension components minus one. The graph on feasible letters joins those co-occurring at distinct positions of some word. Its components correspond to the components on multisets, since each word contributes a clique, possibly a single vertex, and two cliques meet precisely when their words share a letter. Every word has positive mass. Hence the paper's conditional component entropy \(C_k=H(K_k\mid S_k)\) is positive exactly at degrees with at least one disconnected fiber.

For completeness the entropy identity follows from \(H(X_1,S_k)=h_1+h_{k-1}\) and \(H(X_1,X_2,S_k)=2h_1+h_{k-2}\), with \(h_j=H(S_j)\). Subtraction recovers the independent remaining sum. The component is readable from either letter given the total. The chain rule gives \(2h_{k-1}-h_{k-2}-h_k=C_k+I(X_1;X_2\mid S_k,K_k)\). Increments of \(h_k\) are nonnegative by conditioning, decreasing by this identity, and tend to zero since \(h_k\le |W_n|\log(k+1)\). This also verifies the telescoping identity of that theorem. Our algebraic count needs no assumption about a random law on primes.

## Why these six vectors and this large degree occur

Put \(\omega^2=\omega-6,\ \bar\omega=1-\omega\). In the rank-two ring \(R=\mathbb Z[\omega]\), \(N(A+B\omega)=A^2+AB+6B^2\). The linear embedding
\[
 F(u,v)=2u+v+v\omega
\]
has norm \(4H(u,v)\). Its image consists of coefficient pairs of equal parity. For each prime \(\ell=p,q\) choose the stated representation and put \(\alpha_\ell=2a+b\omega\). This has norm \(2\ell\) and \(b\) is odd.

The products \(\alpha_p\bar\alpha_q\) and its conjugate have both coefficients even, while \(\overline{\alpha_p\alpha_q}\) has both coefficients odd. These parity facts follow by multiplication modulo 2, where \(\omega^2=\omega\). All three have norm \(4pq\), giving two positive and one negative directions. Indeed \(H(u,v)\) integral odd forces exactly one of \(u,v\) odd.

For \(\ell=p,q\), the reductions of \(\alpha_\ell,\bar\alpha_\ell\) have zero product and neither vanishes, by their norms. Thus \(R/\ell R\) splits as two copies of the residue field, since the quadratic has discriminant \(-23\ne0\bmod\ell\). Conjugation interchanges the two coordinates. Every shell vector maps to a nonzero element on one of the two axes at each prime, because \(\ell^2\nmid4pq\). The two positive products choose opposite axes at both primes.

A pair of distinct projective windings cannot agree on both axis choices. Otherwise their determinant is divisible by \(pq\), since the determinant of \(F\) is two. For any two shell vectors the Gram determinant bound gives
\[
 |\det(x,y)|\le \frac{4pq}{\sqrt{23}}<pq .
\]
So their determinant would be zero, forcing equality up to sign at equal energy. This leaves room for at most one more projective direction. Such a fourth direction would be opposite the negative one at both primes, as the four possible pairs of choices come in complementary pairs. The product of their images would then be divisible in \(R\) by \(pq\). After division its norm would be 16. The only elements of norm 16 are \(\pm4\), since \((2A+B)^2+23B^2=64\) forces \(B=0\). Consequently the fourth image would have to be the conjugate of the odd-odd image up to sign. That conjugate has first coefficient even and second odd, impossible for \(F\).

The third direction shares an axis with one of the first two at \(p\), and with the other at \(q\). Neither prime divides \(\det(x_1,x_2)\), so dividing the cross-determinants by their common gcd preserves these divisibilities. The first two cross-determinants are odd by the parities. The remaining one is divisible by four. Indeed if \(x_1=(u,v)\) one can take \(x_2=(u+3v/2,-v)\) by conjugation, giving determinant \(-2uv-3v^2/2\). Here \(4\mid v\), because \(u\) odd, \(v\) even and \(H(u,v)\) odd force \(3u(v/2)\) even. Finally \(l_i<\sum_{j\ne i}l_j\) follows from the strict triangle inequality in the \(H\)-norm, since different directions are not collinear. Hence \(D>\max_i l_i\).

## Complete generation and minimality

A word has signed multiplicities \(h_i\), the number of \(x_i\) letters minus the number of \(-x_i\) letters. Fix a partition of the directions into groups and require a fixed number \(k_G\) of letters in each group. Use a single group for ordinary sums, the two sign groups for the second record, and three singleton groups for the third. A vector \(h\) occurs precisely when
\[
  \sum_{i\in G}|h_i|\le k_G,\qquad \sum_{i\in G}h_i\equiv k_G\bmod2
\]
for all groups. The leftover slots come in antipodal pairs. Swapping such a pair between directions of the same group connects every word at the same \(h\), using a tree of \(|G|-1\) quadratic generators per group. These numbers are minimal in the zero-vector fibers at length two.

For equal vector sums, two multiplicity vectors differ by a multiple of the primitive relation \(l\), since the \(2\times3\) matrix has rank two. The allowed step is \(L=l\) if every group sum of \(l_i\) is even, and \(L=2l\) otherwise. These are precisely the three cases in the table. The intermediate steps between two admissible endpoints remain admissible by convexity and parity.

Write \(R_G=\frac12\sum_{i\in G}L_i\) and \(R_*=\sum_G R_G\). Use all replacements
\[
 \prod_i z_{x_i}^{\alpha_i}\quad\longleftrightarrow\quad
 \prod_i z_{-x_i}^{L_i-\alpha_i},
 \qquad 0\le\alpha_i\le L_i,\quad\sum_{i\in G}\alpha_i=R_G .
\]
To implement a step \(h\to h-L\), put \(p_i=\min(\max(h_i,0),L_i)\). If \(P_G=\sum_{i\in G}p_i\ge R_G\) choose \(\alpha_i\le p_i\) summing to \(R_G\). Otherwise retain the \(p_i\) and supplement them from antipodal pairs distributed by quadrics. There are enough pairs because
\[
 \sum_{i\in G}|h_i-L_i|-\sum_{i\in G}|h_i|=2R_G-2P_G
\]
and the endpoint satisfies the same capacity bound. Since \(\sum L_i=2R_G\) in this group there is enough room to choose \(\alpha_i\le L_i\). Thus the displayed moves and the quadrics connect every fiber.

At degree \(R_*\), each displayed pair exhausts its fiber. Possible multiplicities lie on \(\alpha+\mathbb Z L\). At the two consecutive feasible points \(\alpha,\alpha-L\) the entire length is used up by absolute counts, so both words are unique. Further points have absolute counts exceeding the length. These two words share no letter. Distinct choices of \(\alpha\) give distinct totals, as two such choices have equal coordinate sum and could differ only by a multiple of \(L\). This proves indispensability by the component formula.

The number of choices in a group is the middle coefficient of \(\prod_{i\in G}(1+t+\cdots+t^{L_i})\). In the ordinary case use inclusion-exclusion. Two upper-bound violations cannot coexist, since any two \(l_i\) sum to more than \(D\). Thus the count is \(\binom{D+2}2-\sum_i\binom{D-l_i+1}2\), as claimed. The two sign groups give \(1+\min(l_1,l_2)\) choices and the full counts give just one.


## Entropy can be very small despite the many generators

At the higher degree \(R_*\), all disconnected fibers use the same cut into the three \(x_i\) and the three \(-x_i\). For any strictly positive law on these letters, if \(\theta\) is the probability of the positive orientation, then
\[
 0<C_{R_*}\le 2\log 2\,[\theta(1-\theta)]^{R_*/2}
 \le 2^{1-R_*}\log 2 .
\]
Indeed in each disconnected fiber let \(A,B\) be the unconditional masses of its two multisets, including all orderings. Its entropy contribution is \((A+B)h(A/(A+B))\le2\log 2\sqrt{AB}\), where \(h\) is binary entropy. Cauchy now uses \(\sum A\le\theta^{R_*},\ \sum B\le(1-\theta)^{R_*}\). The binary bound follows by symmetry on setting \(t=\sqrt{A/B}\le1\). The difference
\[
 g(t)=2t\log2-(1+t^2)\log(1+t^2)+2t^2\log t
\]
vanishes at both endpoints. On \((0,1)\), \(g'''=4(1-t^2)/(t(1+t^2)^2)>0\), \(g''(0+)=-\infty,\ g''(1)>0\), \(g'(0+)>0,\ g'(1)=0\). Hence \(g'\) first decreases then increases to zero and has one internal zero, giving \(g\ge0\).

This cut is the orientation chosen to make the relation positive. It differs from \(\chi\), which assigns the same label to opposite letters. In fact with no extra record the quadratic equality \(x_1+(-x_1)=x_3+(-x_3)\) already changes the sum of \(\chi\) by four. The theorem identifies genuine restrictions on low-degree additive replacements in a fixed arithmetic shell. It supplies no estimate on how often the two primes occur or on the weighted long-factor sum.

## Reproducibility and prior evidence

At energy \(29\cdot31=899\) one can orient the vectors as \((-33,20),(3,20),(18,-25)\), with \(l=(29,31,48)\). The ordinary fiber count is **918** at degree 54, the sign-labelled count is **30** at 54, and the fully labelled count is **1** at 108. Under the uniform law the ordinary \(C_{54}\) is about \(1.25\cdot10^{-17}\) nats. This entropy value is numerical. At energy 27 one finds \(l=(21,9,16)\), degree 23, count 164. That example uses the three-vector algebra directly.

[Verify.py](Verify.py) checks every pair of distinct represented primes between 24 and 1,000, 1,326 pairs, using direct enumeration and the ring constructions independently. It also enumerates all 215,929 reduced signed multiplicity vectors through degree 54 at 899, checks exactly which vector totals repeat and the sign-labelled restrictions, and searches disjoint opposite words through degree 108. The analogous check at 27 uses 17,343 reduced vectors. See [Result.json](Result.json). Run with Python 3.11 or later and no external modules.

[WindingPlanes](../../orb-three29/WindingPlanes.lean) defines \(Q=2H\), \(A,B\) and the lines. [WindingMin](../../orb-three29/WindingMin.lean) supplies the prime-shell comparison in the \(B\)-represented case. [WindingCross](../../orb-three29/WindingCross.lean) defines the sign used above. [ShellAudit](ShellAudit.json) checks the loaded \(\texttt{OrbWinding.shells}\) paths to split and coordinates, 123,240 names, zero missing, at the recorded pin. [Discovery](Discover.json) first crossed to a quaternion frame. The assumption \(\texttt{Turns d}\) supplies coprimality with 3 for the frame lemma, requiring the other exact, odd and isotropy inputs as well. [Its audit](BridgeAudit.json) confirms both paths, 19,001 names and zero missing. These checks establish historical applicability for the definitions and local background only. The composite relation argument above is elementary and separate. The prior scan covered winding names and the selected declaration history and equivalents. It did not establish historical novelty.

