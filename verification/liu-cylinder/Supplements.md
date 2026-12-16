# Liu v2, Part VIII and the supplements

I read the rendered pages 221–261 of Baiying Liu, Hexagon 2612.02665v2. Page numbers and bracketed references below are those of this version. The first section is a deduction for our matrices. The remaining sections follow the paper in order. I checked the local definitions in [RecoveryPrice](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryPrice.lean), [RecoveryERH](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryERH.lean), [CylinderShop](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/rooted/CylinderShop.lean) and the [argument guide](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/ARGUMENTS.md). This reading does not independently verify the imported papers or give a Lean proof.

## A deduction for the joint matrix

**Any sufficiently precise fit needs expensive terms in both directions.** This follows directly from Liu's Lemma D.1 and the two ways to expand our trace. The hypothesis concerns a whole list on all inputs.

Take $w\ge1$, $D>0$ and a witness to `RecoveryPrice.Fit 40 D w`. Write $(u_i,v_i)$ for the two widths of term $i$, so $u_i+v_i\le w$. For every injective choice of Taylor and turn labels, the inverse Vandermonde pairing and the class dual give the exact same target $\mathbf1_{a=c}\mathbf1_{b=d}$. Both arrangements $(a,b)\mid(c,d)$ and $(a,d)\mid(c,b)$ give $I_N$, $N=2^{2w}$. For either arrangement write $C$ for the whole weighted sum. Our definition gives

$$
I_N=C+G+L,\qquad 2^{49w} C\text{ integral},\qquad
G\in 2^{40w}M_N(\mathbb Z),\qquad \max|L_{ij}|\le2^{-40w}.
$$

Here the integer in each entry may be different. The entries of $L$ are rational because the target is binary and the competitor sum is dyadic. Lemma D.1 applies over $\mathbb Q$ with $E=2w$, $B=49w$ since $40w\ge18E$. It gives $40w(N-r)\le49wr$ for $r=\operatorname{rank}C$. Expanding `trace_split` yields at most $2^{2v_i}$ outer products in the first arrangement. Reflecting by `flip_eq` gives $2^{2u_i}$ in the second. Subadditivity gives both bounds

$$
\sum_i 2^{2v_i}\ge\frac{40}{89}2^{2w},
\qquad
\sum_i 2^{2u_i}\ge\frac{40}{89}2^{2w}.
$$

Consequently **each** of $\max_i v_i$ and $\max_i u_i$ is at least

$$
w-\tfrac12\lfloor w/D\rfloor-\tfrac12\log_2(89/40).
$$

For $D\ge2$ and sufficiently large $w$ these maxima must occur on distinct terms. This excludes every list with a common cut below that threshold. There is a precise obstacle to finishing by this count. The two extreme budgets $(w,0)$ and $(0,w)$ already satisfy both numerical inequalities together. Indeed one can take the four tables to be coordinate indicators on the long edge. The resulting two uncrossed pairings each have full rank in one arrangement and rank one in the other. This illustrates the limitation of the inequalities. It supplies no fit to the target. Choosing a different cheap cut on each term and adding the ranks would add ranks of different matrices.

### What this would replace

* `Recovery.matrix_obstruction` proves existence of $A,D$ with $D>0$ and arbitrarily large widths admitting **no** such list for **any** injective code. Its proof uses OpenAI's crossing to patch construction, compression, two phases on one scale and host, then a diagonal input. The two errors of at most $1/4$ modulo even integers contradict a difference of one. `RecoveryPrice.equivalence` shows that changing to joint labels preserves the full problem.
* `Recovery.control_of_matrix` takes the obstruction as a hypothesis and transfers it through `AxisCollision.wins`, the mirror and cofinal fibres to `AxisSparse.Control`. This fixes the digit prime for a given field before the later choices of parameters. A lower bound for a matrix rank alone gives no such prime or dilation.
* Liu assumes neither statement. Appendix D proves a conditional geometric step over $\mathbb Q$ using [49]. D.1 works over more fields and for arbitrary matrices satisfying its numerical hypotheses, but its conclusion alone covers only a restricted part of our list problem. The line-to-plane implication and the arithmetic control statement have different premises and outputs. There is no direct ranking of them as stronger and weaker. To replace our host proof by Liu's argument one would need to convert an eventual fit at every precision and rate into his common exterior matrix, with controlled histories, denominators, rank saving and identity recovery, or prove another bound for mixed lists. One would still need the arithmetic transfer to recover control.
* In the [Dottie return calculation](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/dottie-returns/DEPTH.md), the sign in $(K,z)\mapsto(-K,Ke^z)$ distinguishes visits. The paired update also exchanges paths. A certified cap or disk return establishes facts about these orbits. A proposed geometric construction needs to give each visit an address, define the four boundary readings and exhibit independent information across cuts with errors uniform in width. Coincident coordinates and the derivative bound on a return do not give those properties. A spectral realization would additionally need restriction monotonicity, addition on disjoint direct sums and multiplicativity on products for its spectral point, plus the modular comparisons in C.1. A picture of a plane alone gives none of these evaluations.
* The painted cylinder determinant has $\log\det T=\sum_p e_p\log p$ with exact copy counts. The sextic strict pass is $\log\det T<N_s(\log q/24+b/m)$ at a permitted dilation. D.1 takes a norm of $\det(I-L)$ to force rank via powers of **two**. To identify the two arguments one needs a map from the same dilated prime data to the matrix, with both the dyadic congruence and small error at every embedding. The deduction above uses the dyadic data already present in the fit and leaves the prime comparison separate.

## §40. Translation matrices and auxiliary tensors, pp. 221–228

Page 221 finishes §39. In the ordinary test the three line hypotheses on twists and the weighted cell estimate give a separated assertion. A sub-$H\log H$ bound along a sequence for simultaneous multiplicities at least two on $N$ and three on $T$ under a common twist would suffice for matching. That bound and the initial two binary matches over $M$ remain inputs.

**Corollary 40.1.** Aramata–Brauer [12] passes a strip zero to the Galois closure. Corollaries 4.1 and 5.2 put it on the line, giving the real nonvanishing used in Theorems 17.1, 20.1, 21.1 and 37.1. For solvable $K/k$ Galois with group $G$, at $0<\Re s_0<1$ all irreducible Artin functions are holomorphic there if
$\operatorname{ord}_{s_0}(\zeta_K/\zeta_{K^{G''}})\le6+\mathbf1_{2744\nmid |G|}$.
The quotient by $G''$ is abelian by abelian. The exceptional obstruction at order seven would require $7\cdot49\cdot8\mid |G|$. This is an order restriction on top of the zero location.

**Size of the input, p. 222.** For $K/\mathbb Q$ Galois of degree $d$, take $F_C=\mathbf1_C/|C|$, $d_p=(p-1)/p^2$, $0<\delta<10^{-3}$, $m\asymp X^{1/2-\delta}$, $\xi=\delta/1000$. With fixed $b>0$ use a uniformly Lipschitz nonnegative partition weight supported in $[-\xi\log m/2,\xi\log m/2]$ whose $b$-periodization is one. For every $m^{-\xi}\le s\le m^\xi$, the weighted unramified sum of $d_p\log p\,F_C(\mathrm{Frob}_p)W_0(\log(sp/X))$ differs from $b/d$ by $O_K(X^{-1/2}m^{3\xi/4}\log^2X)=o(X^{-1/2+7\delta})$. Under the line hypothesis effective Chebotarev [32] and partial summation start at $Y=Xm^{-3\xi/2}$. Periodization gives the main term. A pole and zero on the line give the same absolute exponential decay. Substituting a negative order for an off-line zero cannot provide the required excess of [52, Lemma 3.5]. Theorem 30.2 tracks additional information.

**Proposition 40.2, pp. 222–223.** Test (92) asks for nonnegative pairings of every external power with linear characters on arbitrary subgroups of $G^n$. These powers are formal. On $A_5$, $V+U'-U$ passes at one copy and fails on the graph of the outer automorphism at two with mean $-1$. Adding the trivial character raises this mean to zero. The new $Y$ still has a negative coefficient, passes field quotient tests by equality of the two fixed dimensions, and passes all powers. Surjective coordinates split into diagonal simple blocks, other projections are solvable, and their common quotient is trivial. On each length-$k$ diagonal the mean times 60 is $5^k+15+20\cdot2^k$ plus zero for odd $k$ or $\pm24\cdot5^{k/2}$ for even $k$. The minimum at two is zero.

**Theorem 40.3, pp. 223–225.** For $P=A_5\times C_2^2$ and its four second-factor characters $\eta_i$, set $M=128$, $B=U'+V+W$, $Y_x=\sum_i(x_i U+MB)\boxtimes\eta_i$. Compare
$x^-=(-7,-3,55,91)$ and $x^+=(105,13,7,11)$.
Both have sum 136, square sum 11364 and the same residues termwise modulo 16. Both characters lack a trivial constituent, have degree $408+48M$ and pass (92). Proper restrictions are genuine. The diagonal means are controlled separately at lengths one and two and by $(11M)^k-59(2M)^k>0$ at larger lengths. Only $Y_+$ is genuine.

For $K_Y=[Y(g^{-1}h)]$, independent changes of basis on the two legs preserve the geometric value, and locally integral equivalences preserve the admissible functionals and finite maximum norms. Above two use the projectors $K_{U\boxtimes\eta_i}/80$ and the congruences. At odd primes separate the four blocks, match valuations and use $K_U/20$, with the special pairs $(-7,13),(-3,7),(55,105),(91,11)$ at five. Orthogonality gives equal Frobenius norms at both embeddings. These equalities persist under powers for all common placements. The fixed-pairing measurement $(\|K_Y\|_{\rm tr}-\operatorname{tr}K_Y)/|P|$ is 60 versus zero. This limits the data of bare translation matrices. Auxiliary prime congruence tensors in [52] have extra structure.

**Propositions 40.4–40.5, pp. 225–228.** For a nontrivial irreducible $\chi$, assume the line hypothesis for $\zeta_K$. Put $b=\log q$ for a prime $q$, $X_j=q^j$, $u=\log(p/X_j)$, and take a nonnegative smooth compactly supported weight $w$ with periodization one. The unramified sum $D_j(\gamma)$ uses $d_p\log p\,e^{u/2}w(u)\Re(\chi(\mathrm{Frob}_p)p^{-i\gamma})$. A nonnegative implementation must subtract the same baseline accurately. Write $\nu_\chi=|G|^{-1}\sum_g\chi(g^2)$ and $n_\gamma$ for the order at $1/2+i\gamma$. For $1/2<\theta<1$, $R=\lceil\theta\log_q J\rceil$, $m_j=q^{\lceil j/2\rceil-R}$, $c_j=q^{j/2-\lceil j/2\rceil}$ over $J\le j<2J$,
$$
\sum m_j^2/X_j\le qJq^{-2R}=o(1),\qquad
\sum c_jm_jD_j+\frac{bJ}{2q^R}\mathbf1_{\gamma=0}\nu_\chi
=\frac{bJ}{q^R}(-n_\gamma+o(1)).
$$
The explicit formula of §29 first counts all powers. Averaging kills frequencies outside the period lattice, and the partition weight kills every nonzero lattice alias. Squares give the correction at zero. Higher powers and ramified tails vanish. A pole gives positive growth of order $J^{1-\theta}$. An upper bound $o(J^{1-\theta})$ along a subsequence for each fixed $\gamma$ would suffice. Each individual contribution can tend to zero. Any fixed power loss in the multiplicity kills the sum. The angular cost $m_j^{2+50\xi}/X_j$ already diverges for fixed $\xi>0$, and propagation in [52] involves $nm_j^{2+60\xi}/X_j$.

For $a_j=\sqrt{X_j}D_j+(b/2)\mathbf1_{\gamma=0}\nu_\chi$ and nondecreasing $P_j\ge1$, a pole permits $\sum z_ja_j\to+\infty$ with $\sum P_jz_j^2\to0$ on escaping finite intervals exactly when $\sum 1/P_j$ diverges. Boundedness and Cauchy–Schwarz give necessity. On dyadic blocks use $W_k=P_{2^{k+1}}$, omit $W_k>2^{2k}$ and accumulate $S=\sum2^k/W_k$ to a growing threshold. Weights $S^{-3/4}/W_k$ cost at most $S^{-1/2}$ and have mass $S^{1/4}$. Rounding $z_j\sqrt{X_j}$ up to a power of $q$ costs at most $q^2$ in the quadratic form. At a regular point the normalized limit is nonpositive. For logarithmic penalties the threshold exponent is one, inclusive. Below one a single dyadic interval works. A common carry allowance of size $\lfloor J^{(1-\kappa)/8}\rfloor$ fits the sizes. Common outputs, multiplicity certificates and an accurate comparison for the signed sum remain missing.

**Keeping the diagonal, p. 228.** At unit separation $H$ is log rank. For $h=\Theta(1)>0$, $d=|G|$, the integer eigenvalues $dn_\chi/\chi(1)$ have absolute value at most $dh$ by cyclic restriction. Thus local holomorphy is equivalent to full rank of $jI+K_\Theta$ for every integer $1\le j\le dh$. At $h=0$ the character vanishes. Adding the identity retains a specified pairing. Obtaining these ranks directly from prime congruences would still require a proof.

## Appendix A. Extensions of the scalar comparison, pp. 228–235

Section 4 uses [47, Theorem 8.4] directly. The four extensions here clarify its scope.

**A.1, Propositions A.1–A.2, pp. 228–231.** In the ordered limit of finite abelian group tests of [53], length increments measure information conditional on a base evaluation $T_a$. Join and meet define the two-sided defect metric after identifying distance zero. On a cone $\xi=rn'$ with $n'=n/(n\cdot e)$ on a closed positive arc and $t=1/r$, assume a measure equivalent to area away from zero, finite on $r\ge\epsilon$ for each $\epsilon>0$. The basic tests have increments $\int(n'\cdot B-st-a)_+\,d\nu$, compatible restrictions, translations, truncation and interpolation. The commuting actions have additive nonnegative costs $k(c)$, some positive, and pullback increases $s$ by $k(c)$. Finite identities must hold simultaneously on an ultrafilter set.

A.1 extends to bounded measurable $f\ge a$ equal to $a$ near the tip. $W_a[f]$ preserves maxima, minima, restrictions and vertical translation. Increment is $\int(f-a)d\nu$, defect of $g$ given $f$ is $\int(g-f)_+d\nu$, and pullback followed by truncation at $h\ge a$ gives $W_h[\max(h,f-k(c)t)]$. The proof bounds lengths of lattice expressions by slicing in height, gets equality by valuation, uses steps and completeness for decreasing radial data, then subtracts a large slope to treat Lipschitz data by the interval isomorphism of [53]. The resulting $L^1$ metric allows angular and measurable approximation.

A.2 permits different input and output groups on cones sharing the vertical. A multi-additive map must respect lower evaluations and the basic tests at common $B$ with summed parameters. Actions of costs $j k_0$ must commute through the map with summed indices. If $E_f(\xi)=rf(\xi)$ with value zero at the tip and $E_g(\sum_i\xi_i)\le\sum_i E_{f_i}(\xi_i)$ pointwise for chosen representatives, the determined input tests determine the output test. Strict inequalities first give a finite cell cover for lower semicontinuous inputs. A common lower level and shifted tests let [53, Lemma 9.7] decompose each input. Sum the costs on the pieces, take countable joins, then approximate measurable inputs by upper majorants with arbitrarily small defect. A spire construction would have to specify these actions and their costs.

**A.2, pp. 231–232.** Averaging $f(\prod_i s_i^{j_i})$ over $0\le j_i<n$ changes by at most $2\|f\|_\infty/n$ under a listed dilation. Direct finite sets by inclusion and take a cluster point after the positive-scale mean. In the totally imaginary Galois setting of [47, Theorem 5.1], take $d$ integral variables, common sector mass $\omega$, same list $J$ of reciprocal intervals with positive gaps at each automorphism, $R(J)=\sum_i(p_i-q_i)$, and mean second moment at most $Y^2$. The archimedean upper bound is
$\omega d(A(J)+R(J)\log Y+O_J(Y^{-2}))$.
Pair conjugate embeddings and reflect partner intervals. The pair estimate in [47] subtracts half the width, and the averaged variance term cancels this subtraction. Uniformity on compact separated families uses the Gram trace bound. The estimate is independent of the number of variables, upper heights, sector mass and frequency scale after normalization.

**A.3, Proposition A.3, pp. 232–234.** In [47]'s rescaled system without extra generators take $m>N\ge1$, Witt length $N$, weights $p^{i-m}$, relative frequency $u$, $dB=du/u$, $dR=du/u^2$. For bounded nonnegative heights on compact measurable bands satisfying $uh\le p^{m-N}\log p$, the test extends uniquely by $L^1(dB)$ continuity. Distance per unit mass on one copy is $N\int|h-k|dB$. Simplicity means at most one hit per multiplicative orbit almost everywhere. On a simple band for $q=p^f$ restriction to $W_N(\mathbb F_q)$ preserves normalized increment. Full simplicity and constant height $t$ give $T_{a+t}$.

For the column correction of $d$ copies at height $x/u$, $0<x\le p^{m-N}\log p$, a finitely generated submodule $U$ of the coefficient module $D^d$ gives increment $\lambda(D^d/U)\int_I dR$, with $\lambda$ the sum of layer lengths. Sums, intersections and matrix pullbacks persist. For jets of orders $1\le j_i\le J$, $N\ge J+n-1$, common band simple for residue cardinality $Q_v$, $uh_i\le\min(n,p^{m-N})\log p$, the joined increment is
$\sum_{l=1}^J\int\max(\{h_i:j_i\ge l\}\cup\{0\})dB$.
The same holds per unit mass on lifts of uniform residues at $w=g^{-1}v$ with $\max j_i\le b\le e_v N$. Independent residues add even when lifts depend on all variables. A further independent uniform group variable read at $t_Y\ge a$ adds $(t_Y-a)\log|Y|$. Approximate the orbit selector by the most frequent shift on each small interval, average energies respecting the ceiling, and use contraction together with [50, Lemma 8.20] and [47, Lemma 6.4 and Theorem 6.8(vi)]. A list of discrete prime counts by itself does not supply this joint rule.

**A.4, pp. 234–235.** For scalar blocks of [47, §8.3] with zero finite weights, independent positive-order forms and spanning packet data, include places supporting volumes, contacts and determinant valuations. With $\Delta_h=R(Q_h)/[E:\mathbb Q]$, choose depths separated down to zero by more than $2+2\max_h\Delta_h$ and sufficiently large for the finite places. The three tests use the packet matrix at original and decreased depths and the mixed matrix at original depth. Among $G^2$ candidates average the deficits over $G^{40}$ levels first. The uniform lower bound $-o(1)$ and interior average upper bound from [47] extend to boundary points $d$ by $D_c(d)\le2D_c((a+d)/2)-D_c(a)$ for interior $a$. Minimizing the sum gives one candidate with all three deficits $o(1)$, also for any fixed finite list.

For $0<\eta<1/3$ take $\rho=e^\delta<2$ with $(1-\rho^{-1})\max\Delta_h\le\eta$. At high $s=\rho^m$ the scalar from [47] has log maximum at most $s(-\Delta_h+\eta)$ and may depend on the pair and band. For a large completely split prime $P$, $m_0=\lceil\log P/\delta\rceil$ and $m_0\le m<2m_0$ cover a common period in log frequency. Half-open restrictions project once around the circle while the full bands remain available. This takes $O_\delta(\log P)$ bands per pair.

## Appendix B. Fixed modulus, pp. 235–237

Lemma B.1 fixes an odd prime $\ell$ before the truncation in [47, Lemma 9.6]. For the primitive character inducing each character modulo $\ell$, complete its function with parity and conductor $Q\in\{1,\ell\}$, multiplying by $s(s-1)$ for $Q=1$. Every completed zero with $T\le1+|\gamma|<2T$, $T\ge1$, satisfies
$\min(\beta,1-\beta)\ge c_\ell/(1+\log T)$.
Hadamard factorization and Stirling give the logarithmic derivative bound. Restoring the missing principal Euler factor costs at most $\log\ell/(\ell-1)$. Positivity of $3+4\cos x+\cos2x$ gives the $3,4,1$ inequality at heights $0,t,2t$. For $|t|\ge1$ a small $\sigma-1=a/\log(3+|t|)$ gives $1-\beta\ge(\sigma-1)/7$. At zero height handle nonreal characters by positivity, real nonprincipal characters by Landau applied to the product with zeta whose coefficients dominate the squares, and the principal character by the simple pole. Reflect and shrink the constant for the finitely many low zeros. This allows an exceptional real zero as $\ell$ varies. It would not justify making the auxiliary prime grow with the truncation.

## Appendix C. Additional tensor comparisons, pp. 237–251

### C.1. Trace criterion, pp. 237–243

On at least two boundary sites over totally imaginary $K$, ordinary restriction uses one linear map per site. An ordinary spectral point respects restriction, products and direct sums. The blocked order on integral representatives requires, for every $c,b\ge1$, $\epsilon>0$, all sufficiently large powers and **every** prescribed partition into blocks of size at most $b$,
$$
X^n=P+G+E,\qquad G\in2^{cn}\mathcal O_K,\qquad |\iota E|\le2^{-cn}
$$
entrywise at all embeddings. $P$ uses at most $e^{\epsilon n}$ terms, each assembled on bounded unions of whole input blocks from a finite list of integral maps on powers of $Y$, with scalars in $2^{-An}\mathcal O_K$ of size at most $e^{An}$. A modular point is monotone for this order. Liu uses comparison by all such points and rational descent from [48]. To extend a rational point, compactness reduces failure to finitely many coordinates. A rational squared-distance polynomial separates the target from the compact image. Clearing denominators and splitting signs realizes this as a difference of spectral values of direct sums of products, contradicting descent.

**Lemma C.1.** For a finite list of positive-length tensors with rational weights, suppose every nonempty nonnegative-total-weight product of length $L$ is strictly below $Y^{JL}$ at every ordinary spectral point, $Y\ne0$. For any $\epsilon>0$ obtain at most $C_\epsilon e^{\epsilon L}$ terms from bounded blocks, integral maps from a finite list and scalar denominators dividing $N^L$ with at most exponential archimedean size. Clear weights to integers of magnitude at most $B\ge1$, add dummy weight $-1$ symbols of zero length, and alternate signs of partial sums. Minimal zero sums have at most $2B+1$ symbols, giving a first bound $(2B+1)\max l_i$. Batch each resulting type by [49, Proposition 3.1], then clear the finite list of map denominators.

**Lemma C.2.** For infinite-place log targets $x_v$ with normalized weighted mean $\mu$, there is a nonzero algebraic integer with $\log|u|_v\le x_v-\mu+O_K(1)$. For a finite set containing infinity a sufficiently large weighted sum gives the actual targets and integrality elsewhere. Impose the finite targets by fractional ideal valuations and compare the covolume to a product of complex discs. Subtract two congruent points. This supplies common rescaling and the sizes needed for lifting.

**Lemma C.3.** Fix nonzero integral $D,Y$ and a finite set $\Sigma$ containing all infinite and dyadic places. For arbitrarily large $J$ require three facts.

1. $D^J\preceq R_J$ in blocked order, allowing extra sites, with $R_J$ integral outside $\Sigma$.
2. At each listed place, length $l$ has at most $(l+1)^a$ rationally weighted partial sums. For every partition of $n$ positions the recovered sum of products with nonnegative total weight is the same $C_v$. Its remainder in $R^n$ has norm at most $e^{-10J^2 n}$, maximum at finite places and Frobenius at infinity.
3. At a fixed place, after arbitrary boundary restrictions of individual partial sums, every positive-length nonnegative-weight product lies strictly below $Y^{Jn}$ at every ordinary boundary spectral point.

Then $D\preceq Y$. Set $\tau=\epsilon/100$, $h=(c+4)J$, $\max(h,J\log N_D)\le J^2/100$ with $N_D$ the entry count. Use the first condition at precision $2h$, merge whole blocks to lengths $d$ to $3d$, and telescope the site maps. In a sufficiently large finite extension lift entries independently by randomized rounding in a scaled integral basis. The distinguished embedding targets the entry with tolerance $e^{-Bl}$, every other extension targets zero with tolerance $e^{\delta l}$. The positive mean margin $((r-1)\delta-B)/r$ permits Lemma C.2. Keep differences on parts of total length at most $\theta n$. Small $\theta,\delta$ and large $B$ make the discarded terms small at distinguished embeddings. Centering cancels cross terms in the second moment elsewhere. A union bound over entries and embeddings gives a successful choice for the partition.

The unnormalized trace returns to $K$. Expand basis coordinates and apply C.1 to the surviving weighted products. Combine finite approximants by Chinese remaindering with common denominator $N^n$, imposing extra congruences at other primes of $N$. The trace difference is globally integral and divisible by $2^{2hn}$. At infinity round the residual scalars on a sufficiently fine dyadic lattice. Finally group equal-size starting blocks in batches of $J$. At most $(J-1)b(b+1)/2$ positions remain, handled by a fixed nonzero entry of $Y$. This keeps the original blocks intact. A determinant estimate on one matrix would leave all three hypotheses to be supplied.

### C.2. Couplings and planar width, pp. 243–249

**Spectral spaces and interpolation.** A logarithmic evaluation $H_I=w_I\log\varphi_I$ on nonzero tensors agrees under adding trivial legs. The shared diagonal has value $w_I\log q$. Binary diagonals define distances and zero-distance sites can merge. Moving legs costs at most $\sum_i d(x_i,y_i)\log q_i$. A spanning tree bounds $H$ by log rank times total tree length. These bounds give simultaneous cluster points, including zero scale. Joint convexity from [49] gives uniqueness and contraction of interpolants. Use geodesic extension from [49] or the modular finite-list version of [48], add all midpoints by compactness, and complete dyadic segments.

**Lemmas C.4–C.5.** On a segment of length $L=O(1)$, upper bounds $tL+o(1)$ and $(1-t)L+o(1)$ on the two subdistances force $o(1)$ distance to the interpolant by compactness and uniqueness. For unbounded $L$ an initial step $s$ accurate to $o(s)$ with remaining distance at most $L-s+o(s)$ gives $o(s)$ error by rescaling and comparing to fixed-length subsegments. In a common extension any probability laws on a finite set have means such that the evaluation at their means is bounded by the expected evaluation for **every coupling**. Iterating leave-one-out means contracts diameters by $1/(n-1)$ for $n>2$. Symmetry and factorial multiplicities realize rational joint laws. The distance bound by diameter times total variation extends to real laws.

For maps from the unit square with additive distance error tending uniformly to zero, a balanced tree on $2^h$ independent samples has error controlled by $h$ times midpoint error plus distance error and a mean fluctuation $O(2^{-h/2})$. Let $h$ grow slowly. The mean of the image is then uniformly close to the image of the mean. Smooth a finite step approximation with vanishing integral distance using a fixed smooth radially decreasing probability density supported in a small disc. Common displacements give the tensor inequality and reflection coupling gives Lipschitz constant $1+o(1)$ on the interior. With convergence on fixed configurations to a translation invariant positively homogeneous planar functional, distances for rational shifts $w_i/J$ scaled by $J$ converge in mean and the positive part of excess evaluation tends to zero in mean. Difference quotients against a fixed distant point cancel on overlapping boxes. C.4 replaces short steps by interpolants and joint convexity controls the evaluation. No convergence rate relative to $J$ is required.

**Polygon width.** In a Euclidean spectral plane translation invariance follows from convexity and a uniform tree bound. Copying a readable index inside its convex hull is free by [49]. The resulting submodularity for intersecting sets implies $\delta(P+[0,v])\ge\delta(P)+|v|$ by iterating translations. For a convex $k$-gon put independent indices on edges. A large set of steps of size $N^{1-o(1)}$ with only constant solutions of $\sum_{i<k}b_i=(k-1)b_k$ comes from carry-free digits on one sphere. Local projections force an arithmetic progression recoverable at every vertex. Its diagonal size at least $\lfloor N/2\rfloor |B|$ yields $\delta(P)\le\frac12\sum_i|u_i|$. For the reverse bound use $P-P=\sum_i[0,u_i]$ from the support functions and interpolate between $P$ and $-P$ at the midpoint. Thus
$\delta(S)=\sqrt{2\pi}\,\mathbb E\max_{x\in S}g\cdot x$
for standard planar Gaussian $g$. This proof of the planar identity needs no prior homogeneity assumption. Applying it to a spiral would require the Euclidean spectral evaluations on those sites.

### C.3. Finite places, pp. 249–251

For totally imaginary $E$, let $F_v$ be the coefficient maximum at finite places and Frobenius norm at infinity. Put $h_\infty=\sum_{v\mid\infty}n_v\log F_v$. The finite envelope $p_v$ in [48] takes a regularized infimum over finite decompositions of powers, with log-sum-exp of $H(B_i)+\log F_v(B_i)$ at scale $1+W(S)$. For nonzero integral $T$ and finite set $V$ of finite places the comparison (95) gives
$\sum_{v\in V} n_v(H(T)-p_v(T))\le h_\infty(T)$.
**Proposition C.6** subtracts $k\log2/2$ on the right when $T$ contains $k$ binary diagonal factors.

Use $M=R^r$ lattice translates for $r$ distinct locations and impose parity for each diagonal separately. Generic Gaussian projection selects one outgoing bit per equation, leaving $d_j=(|S_j|-1)(N-M)=o(M)$ input bits for $N$ equations of that type. Their positions sum to $b_j+Mx_g$. Copying toward a large polygon and decoding at its vertices gives equality $H(U)=MH(T)$ while integral maps give $p_v(U)\le Mp_v(T)$. Exactly $2^{d_j}$ assignments survive for each diagonal, so $h_\infty(U)/M=h_\infty(T)-k\log2/2+(\log2)\sum_j d_j/(2M)$. Apply (95) and take the limit. This controls the whole tensor at infinity. It gives no summand-by-summand estimate on an archimedean decomposition.

## Appendix D. The line obstruction, pp. 251–257

**Lemma D.1, pp. 251–252.** Over any number field take integers $E\ge1,B\ge0$, $N=2^E$ and
$$
I_N=C+G+L,\quad 2^BC\text{ integral},\quad G\in2^{20E}M_N(\mathcal O_F),\quad
\max_\iota\|\iota L\|_{\max}\le2^{-18E}.
$$
At every embedding the operator norm of the error is at most $N2^{-18E}$, so $0<|\det(I-L)|\le\exp(2^{-16E})<2$. If $r_0=\operatorname{rank}C$, multilinearity kills terms using more than $r_0$ columns of $C$. Hence $\det(C+G)$ lies in $2^{20E(N-r_0)-Br_0}\mathcal O_F$. A positive exponent forces an absolute field norm at least $2^{[F:\mathbb Q]}$, impossible. Thus $20E(N-r_0)\le Br_0$.

**The program and the two cuts, pp. 252–253.** Assume a modular spectral line and no modular spectral plane as in [49]. Use its dimension-one construction, binary logs, large powers of two $h$, fixed $A$, $V=2^h$, $T=2^{(\log h)^4}$, $P=V/h^A$, $e=TP$, $E=e/128=2^{h+o(h)}$. The $T$ copies each have $P/128$ paired rails. With other indices fixed [49, §§13–14] gives
$X-\widehat X=C+G+L$
with $2^{B_0}C$ integral, $B_0\le eh^{O(1)}$, $G$ divisible by $2^{1000E}$ and error at most $2^{-1000E}$. The problem is to save a fixed fraction of $E$ in log rank for all discarded terms together.

A description has $r$ cells, $m$ calls per cell, $n=2^g$, $(\log h)^2\le g\le h$, $R=n\lceil g^{1+\kappa}\rceil$, $E\le U=rmR\le V^2$, $N_c\le C_3R$. Record the bits crossing each of the two gaps between layers $-1,0,1$. A two-gap path counts twice. Histories cost $o(mR)$ bits per cell. Fixing the $b$ crossing bits gives at most $2^b$ outer products. The discard test bounds total crossings by $2rmN_c-U/M$ with length cost $M\ge1$ per bit per gap.

Group $q=2^{\lceil\log_2(1+C_3U/E)\rceil}$ cells so $(q-1)E/r\ge mN_c$. Other rails in a group carry the catalyst pairs in series. **All $2q$ choices induce the same exterior partition.** Each cuts $E-(r/q)mN_c$ exterior connecting bits. Averaging internal crossings and adding the history cost gives
$\log_2\operatorname{rank}\le E-U/(2Mq)+o(U/q)$.
The saving before error is at least $E/(4M(1+C_3))$. Description lengths and extra counts cost $o(E)$, so summing gives $\operatorname{rank}C\le2^{(1-\eta)E}$ for fixed $\eta>0$. This is where Liu obtains a common matrix for a sum even though internal cuts can vary.

**Identity recovery, p. 254.** The universal signed machine of [49, §15] takes selectors of length $s=o(E)$, words of length $\lambda<\min(E/100,\eta E/4)$ and multipliers $2^j$ with $|j|\le100E$. Fewer than $2^{s+1+\lambda}$ terms leave rank at most $2^{(1-\eta/2)E}$ with $B=B_0+100E$, divisibility $2^{900E}$ and error $2^{-900E+s+1+\lambda}$. The compression and program choice from [49] give $Z(u)=I+F(u)$ with $F(u)-\widehat Z(u)$ within $2^{-19E}$ of multiples of $2^{20E}$. Subtract to apply D.1 over $\mathbb Q$. It forces $\eta E/2\le\log_2(1+B/(20E))=O(\log h)$, impossible. This uses the imported architecture to pass from a modular line to a plane. The determinant lemma is valid separately over any number field.

### D.1. Three auxiliary calculations, pp. 254–257

1. **One energy.** In [51]'s shifted identity take nonempty finite subsets $I$ of nonnegative integers of common size $m$ and energy $h=\sum_{i\in I}(i+1/2)$. The sign is constant. Since $\binom{i+j}{i}=\int_0^\infty(x^i/i!)(x^j/j!)e^{-x}dx$, its minors form a signed Gram matrix of independent exterior monomials. Rational inversion gives the crossing while preserving both flattening rank bounds $2hD(E+h\pm s)$, where $D$ counts states up to energy. With $A=\int_0^\infty\log(1+e^{-x})dx$, $H=n^2t^2/(4A)$, $E=n^2u^2/(4A)$, $s=\lfloor n^2\delta/(4A)\rfloor$, $|\delta|<t^2+u^2$, the largest class through $H$ and the other state set have log sizes $nt+o(n)$ and $nu+o(n)$. The rank bounds grow at most as $\exp(n\sqrt{t^2+u^2\pm\delta}+o(n))$. Full-range integral inversion belongs to [51]. Rational inversion alone gives no uniform dyadic denominator bound.
2. **Derivative detector.** In a complete geodesic modular spectral space a nontripod triangle has an interior differentiability point where distance $f$ to the opposite vertex has $|f'|<1$. Otherwise convexity forces a V shape and uniqueness makes a tripod. Rescale at that point. The sector argument of [51] gives rays whose angle satisfies $\cos\theta=-f'(0)$ by comparing distances to a far point on the second ray. This is a positive opening less than $\pi$. Translate finite planar configurations inside and use compactness. If the plane is absent every finite configuration therefore lies in a metric tree. The derivative here concerns the distance to a third point in the spectral metric. A return-map derivative in the Dottie test measures something different.
3. **Tree inequality.** For all sufficiently large $D$, 32 random permutations yield a loopless connected 64-regular multigraph with boundary at least $4|S|$ for $|S|\le D/2$. A union bound controls small boundaries and the probability of no fixed points tends to $e^{-32}$. Integrate the boundary estimate on squared level sets, split at the median and sum coordinates to get Euclidean variance at most eight times the edge energy. At a tree median each branch holds at most half the sample. Map radial lengths on separate branches to orthogonal axes, a nonexpanding map whose centered energy retains at least half the uncentered energy. Counting both arcs of each edge gives
$$
D^{-2}\sum_{u,v} d(x_u,x_v)^2
\le\frac{2048}{64D}\sum_{(u,v)\ {\rm arc}} d(x_u,x_v)^2.
$$
These are explicit constants for [49, §10.3]. They require tree distances.

## References checked, pp. 257–261

The bibliography has 70 entries. The page breaks give [1–12], [13–28], [29–43], [44–58], [59–70]. The listed versions matter for matching the supplements to their inputs.

| v2 entry | Use here |
|---|---|
| [47] Absolute spectral height inequalities on the projective line, 14 Dec edition | §4 volume inequality, A's scalar blocks and B's truncation |
| [48] Adelic comparison for tensors and Hodge filtrations, 11 Dec edition | Modular extension, trace method, geometric functional and local envelopes |
| [49] Arithmetic tensor geometry, 11 Dec edition | Spectral comparison, interpolation, modular flats, programs, discarded histories, rails and universal simulation |
| [50] The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions, 14 Dec edition | Weighted Witt tests and restriction |
| [51] Euclidean geometry in the asymptotic spectrum of tensors, OpenAI with community contributions, revision 10 Dec | Triangle construction, shifted crossing and sector calculation |
| [52] The extended Riemann hypothesis for Dedekind zeta functions, 11 Dec edition | §40 compares its line theorem, surplus and auxiliary tensor inequality with the scalar approach |
| [53] Simultaneous adelic comparison and arithmetic tensor geometry, 14 Dec edition | Ordered tests, frequency restrictions and diagonal rule |

Other direct inputs in these pages include Brauer [12], Lagarias–Odlyzko [32], Askey–Roy [6], Montgomery–Vaughan [42], Neukirch [44], Stein–Shakarchi [63] and Thorner–Zaman [65]. Liu lists his earlier alternative proof [36] and the Frobenius correlations paper [37] separately. The bibliography also records the automorphic, character-theoretic and contemporary preprint sources used in earlier sections. Citation here records dependencies within Liu's text. It gives no independent certification of any cited result.
