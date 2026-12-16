# Which signs survive the comparison?

## Reading Liu §§31–39 from the cylinder

Page numbers refer to *Two alternative proofs of Artin holomorphy and the extended Riemann hypothesis, with applications*, 2612.02665v2, pp. 99–221. This survey uses the earlier long edition as a text aid, offset by one page, with selected displays checked against the supplied v2 render. Results and computational bounds below are Liu's claims. I separately recomputed the nine-position integer test on pp. 131–132 from its printed inputs. I have not reproduced the large sieves, zero enclosures, later searches or imported automorphy theorems. Read each hypothesis at the point of use. Corollary 40.1 on p. 221 invokes Part I to discharge real nonvanishing later.

### A first calculation for the twelve-class reader

Take two slots with readings $u,v$. If the available row is $(1,1)$, the inputs $(0,0)$ and $(-1,1)$ agree. Appending $(1,-1)$ gives a matrix $B$ with $BB^T=2I$. This little example has three distinct uses here.

1. **Decode.** For Nick's class rows $v_a$, put $d_a=m_av_a/24$ with $m_a=1,3,2$ for identity, swap and turn. The squared row lengths $24,8,12$ give $d_a^Tv_b=\delta_{ab}$. The Dottie square and paired squares enter the corrected Super Zeta samples. Field-specific ideal counts supply the other input. Two such field sequences can occupy two different slots. An inverse Vandermonde row selects a Taylor order while the class reader selects a slot. At fixed order $k$ the errors after scaling are controlled by constants times $n^k2^{-n}+1/n$. This is the order of limits used in [joint recovery](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/recovery/README.md).
2. **Test two equalities.** Take products of those dual pairs over words. For joint columns $C_a$ and readers $D_b$ form $E_{ab}=C_aD_b^T$. Multiplication contracts one index and trace closes the other, giving
   $$\operatorname{tr}(E_{ab}E_{dc})=\delta_{bd}\delta_{ac}.$$
   Put the four labels in cyclic order. This is the crossing target. Its values are now derived. The lower bound on the cost of competing local products requires the separate [compression, plane price and digit arguments](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/axis/collision/radix/phase/ARGUMENTS.md). In particular the allowed approximation must work on every input at once.
3. **Choose what the final number keeps.** In Nick's [signed determinant calculation](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/ARGUMENT-REVIEW.md) the two axes retain the orientation modulo each prime. Their product gives
   $$\frac{\log\det T}{n}=\sum_{p\in S}I_p\frac{p-1}{2p^2}\log p.$$
   Reversing a painted turn leaves this scalar unchanged. A strict bound for some dilation on every sufficiently late scale addresses prime excess. A zero-free finite grid needs a coverage argument over all required disks. A question about the missing difference $u-v$ needs a measurement that changes when the two inputs are exchanged.

Liu provides a particularly useful instance of the third point. The rational rows can lose an entire direction even when every available field quotient is retained. The two $A_5$ classes below have their own group law. In particular taking the square exchanges them and taking the inverse preserves them. They cannot be identified with Nick's inverse turns.

## §31 · Field quotients and the first zero tests, pp. 99–126

**Pages 99–102, Proposition 31.1 and Corollaries 31.2–3.** After closing the preceding pole-isolation argument, Liu contrasts the induced standard representation for the cubic of discriminant $-23$ with the two conjugate threes of $A_5$. At one strip point write $(a,x,y,z,t)$ for the orders attached to $1,U,U',V,W$ of degrees $1,3,3,4,5$. Positive order means a zero. The regular order is
$$h=a+3(x+y)+4z+5t.$$
Restriction to $A_4,D_{10},S_3$ gives the linear induction inequalities by reciprocity and induction in stages. The key inequalities include $x+y\ge0$, $x+z+t,y+z+t\ge0$, $a+z\ge0$ and $x+y+z\ge0$. A pole of order $r$ in a three costs $h\ge4r$, one in the four costs $h\ge\lceil5r/2\rceil$. The extremal vectors are formal. For example $(0,-1,1,1,0)$ has the same fixed-space readings as $(0,0,0,1,0)$ for every subgroup, since the conjugate threes have equal invariant dimensions. It even passes both families of quotient inequalities. This exhibits a lost coordinate without exhibiting any actual pole.

Multiplicity at most two everywhere suffices for entireness of the nontrivial factors. Three suffices if the quintic quotient for $V$ is entire. Linear recovery needs index 12, while the vanishing criterion with the full inequalities needs index 6. The distinction is visible at $x+y=z=t=0$, where inequalities already force $x=y=0$.

**Pages 101–102, Proposition 31.4.** Write
$$M=U+V+W,\quad M'=U'+V+W,\quad N=U+U',\quad T=N+V.$$
Here $M,M'$ come from $C_5$, $N$ from $D_{10}$, $T$ from $S_3$ and $W$ from $A_4$. The first quotient presentation for $U$ costs denominator degree ten. The relation $2U=M+N-M'$ gives six after division by two. Dual functionals on the monomial cone certify the optimal degrees $(6,6,1,0)$ for $(U,U',V,W)$. A pole in $U$ would require at least twice its order in $M'$. Simplicity there would suffice. On the line, the signed prime-power test for $U-U'$ reads $|x-y|$ in the limit. With $m=x+y$ the strict inequality $|x-y|<m+2$ forces nonnegative integer orders. Liu also flags direct control of the earlier single-factor prime-sum bound as a separate question.

**Pages 102–104, the field and the exploratory trace norms.** For $f=X^5-19X^3-X^2+25X-9$, let $F$ be the quintic and $K$ its splitting field. Real root brackets, square discriminant $69457^2$ and factorizations at 2 and 3 identify the totally real $A_5$ case. At $P=69457$ tame inertia and decomposition both have order three. Invariant dimensions are $(1,1,2,1)$ and conductor exponents $(2,2,2,4)$. Elsewhere Frobenius substitution determines order and the ordered-root Vandermonde distinguishes the five-cycles. A lift modulo four fixes the plus choice at two. The exploratory sieve through $2^{38}$, grouped exponential sums and floating trace norms have finite cross-checks. A value below the limiting threshold at a finite width leaves the limiting question open.

**Pages 104–108, Theorem 31.5 and Proposition 31.6.** Formula (39) balances conductor, archimedean and pole terms against the prime powers and a sum over zeros. A normalized tent autocorrelation divided by $\cosh(t/2)$ gives nonnegative real transform on both edges and hence throughout the strip. A cutoff at $e^{14}$, partial summation, rational lower sums and orbit sizes under reflection and conjugation control $|\gamma|\le0.11$. The four has zero order there. The threes have zero order off both axes in centered coordinates. Any pole away from the center is simple, excluded on the real axis at distance at least $0.42$ from the center, and requires a compensating $W$ zero. A central pole would have order two by the root number and size bounds. Under the line hypothesis for $\zeta_K$, a triangular test gives holomorphy through $0.25$ and nonvanishing through $0.20$. Separately, the signs $+,-$ of the normalized $W$ completion at ordinates $0.239,0.240$ together with orbit counts would isolate one simple pair through $0.240$, leaving only that pair as a possible pole location.

**Pages 109–114, Lemmas 31.7–8.** The first quadrature approximates the axis values for $W$ within $10^{-9}$ under the stated absolute mass bound. Dyadic bins of relative displacement below $1/4096$ store four coefficient moments and absolute mass for $n<2^{36}$. Recurse over small prime powers, then sieve the unique possible large prime. The second quadrature treats $W,N$ uniformly on the centered strip under $\mu<50,\mu_w<5$. The estimates separate the Dirichlet tail, trapezoid error, omitted samples, local Taylor remainder and regrouping. Ball radii are additional. On each contour segment a disk enclosing the true arc and its approximating chord must miss zero. Subdivide until that holds. This is the step that lets a polygonal winding number count the analytic zeros between samples.

**Pages 115–118, Proposition 31.9.** Remove the two poles of completed $\zeta_F$ and use evenness to work in $u=(s-1/2)^2/R^2$. For $R=9/5$ the rounded degree-31 polynomial has uniform error below $10^{-8}$ after scaling. A boundary modulus estimate and reversed-polynomial recursion give four interior roots by Rouché. Four disjoint negative-axis sign brackets exhaust the count and yield eight simple line zeros. Integer discs handle the coefficients and elementary functions. This excludes off-line zeros of $\zeta_F$ through height $1.72$.

**Pages 118–126, Theorem 31.10, Proposition 31.11 and Corollaries 31.12–13.** Under the line hypothesis, differenced linear and cubic splines with four finite coefficient vectors and primes through $e^{17}$ force a common simple $W,M,M'$ pair between $0.210$ and $0.285$, with no $U,U',V$ divisor through $3/8$. The next argument allows off-line zeros. A signed cubic transform can have negative real part only in four reflected rectangles. A cubic-factor pole through $0.240$ requires a zero of $N,\zeta_F$ or $W$ in $(0.535,1)\times(0.180,1.180)$ in $(\sigma,\gamma)$. A mixed linear and cubic test plus a $W$ line zero through $0.240$ gives the analogous implication for any $U,U',V$ divisor through $3/8$, using $(0.520,1)\times(0.180,1.600)$. The estimates combine mesh values, interpolation remainders, tail positivity and the harmonic minimum principle. With the latter exclusion for $W,N$ and the four $W$ signs in (46), one obtains holomorphy through $0.496811$ and two simple $W$ pairs through $0.497$. The signs in (47) isolate an $N$ pair between $0.460$ and $0.462$. At this stage either three could own it.

## §32 · Measuring the missing difference, pp. 127–144

**Pages 127–132, Lemma 32.1 and Theorem 32.2.** For $17\le L\le26$ sort $p^j\le e^L$ by the class of the power and the upper endpoint of its $1/16$ log bin. Keep four moments of the gap with weight $(\log p)/p^{j/2}$. The stated absolute error per moment is at most $2\cdot10^{-13}$ times cell mass. The ramified prime has its own code. The orientation $\epsilon_{p,j}$ is $+1,-1$ on the two five-cycle classes and zero elsewhere, changing sign under exponents $2,3\bmod5$ on a five-cycle. At a zero of the product of the two Hecke completions put
$$e_\rho=\operatorname{ord}_\rho M+\operatorname{ord}_\rho M',\qquad
d_\rho=\operatorname{ord}_\rho M-\operatorname{ord}_\rho M'=x-y.$$
Then $e_\rho=\operatorname{ord}_\rho N+2z+2t$ and $d_\rho$ runs from $-e_\rho$ to $e_\rho$ by twos. The ratio of the two local Euler factors gives this signed trace after taking logarithmic derivatives. Equal degree, conductor and gamma terms cancel. In the setting of (49), where real zeros have been excluded,
$$
\sum_{\Im\rho>0}d_\rho\Re e^{t_0(\rho-1/2)^2}
=-\sqrt{\frac5{4\pi t_0}}\sum_{p,j\ge1}\epsilon_{p,j}\frac{\log p}{p^{j/2}}
   e^{-(j\log p)^2/(4t_0)}.
$$
The product's Hadamard derivative bounds unknown zeros by positive weights using $|d_\rho|\le e_\rho$. Partial summation controls the prime tail. The exponent uses the prime-power address $j\log p$. It would change the identity to substitute the determinant weight.

**Small replay of pp. 131–132.** At $t_0=23/4,53/8$ take the two printed integer columns $q_{i,t_0}$ and the printed centers and allowances $Z,D$. For the nine unknown positions use $e=(1,2,1,2,2,1,1,2,2)$. Append every allowed next $d_i$ and retain a prefix of length $n$ only when both tests satisfy
$$\left|\sum_{i\le n}d_iq_{i,t_0}-Z_{t_0}\right|
\le D_{t_0}+\sum_{i>n}e_iq_{i,t_0}.$$
Recalculation gives $2,4,5,2,4,4,6,11,3$ surviving prefixes and
$$(-1,0,1,0,0,-1,1,b,-b),\qquad b\in\{-2,0,2\}.$$
Thus the first $N$ pair belongs to $U'$ and the next to $U$. The first seven positions agree, sufficient through height $1.00638$ given the input counts and signs. This checks the integer inference only.

**Pages 132–139, Proposition 32.3, Theorems 32.4–5, Proposition 32.6 and Corollary 32.7.** A degree-55 polynomial at radius $13/5$ gives five $\zeta_F$ pairs and Euler summation excludes denominator zeros for $V$ through the needed height $2.55$. Two Gaussian tests on 30 pairs through $5/2$ determine 20 positions through $1.871219$. Cosine modulation translates the prime kernels, and a shifted positive Poisson bound near the cutoff controls the unknown zeros. Five tests determine 25 positions through $2.15393981$. Proposition 32.6 supplies the previously assumed counts and signs by winding and axis brackets. At heights $1.6,2.5$ the reported full $W,N$ counts are $(16,12),(26,24)$. The corollary claims holomorphy and simple line zeros throughout the last allocation range.

**Pages 140–144, Proposition 32.8 and the recentered moments.** Radius $17/4$ and degree 83 give twelve $\zeta_F$ pairs, eleven of them through $4.22$. For $W,N$, recentering lets a quadratic approximate the fourth power with a Chebyshev remainder using the same four moments. The revised winding computation counts 68 and 66 zeros through $5.55$. The next section locates them.

## §33 · Compact support and the cost of truncation, pp. 144–154

**Pages 144–149, Theorem 33.1 and Proposition 33.2.** Convolving the normalized box 24 times and modulating by $2\cos(wx)$ produces two translated powers of sinc. Support $[-24,24]$ makes the prime sum finite. The remote zero sum still needs a bound uniformly across the strip. Four frequencies per cutoff, bin Taylor estimates, a Chebyshev substitution for the fourth power and interval errors give unique prefixes through positions 43 and 50. Assuming the listed divisors to $3.65$ or $4.22$ yields holomorphy through $3.34354338$ or $3.76386708$. A simple isolated $N$ pair allows either assignment safely. A simple $V$ or $W$ pair permits a pole unless the difference is controlled. Proposition 33.2 supplies the $34,33$ positive ordinates for $W,N$ through $5.55$ by opposite signs exhausting the counts. The higher brackets use a tenth-power cosine taper positive on the imaginary axis.

**Pages 149–154, Proposition 33.3, Lemma 33.4 and Theorem 33.5.** At radius $38/5$ a degree-174 polynomial with 22 interior roots gives 44 simple line zeros. The denominator exclusion makes $V$ valid through $7.583$. A shifted Poisson bound compares both translated sinc powers to the positive mass of the product centered near the cutoff, separately bounding the neighborhood of the first sinc zero and the tail. At $T=5.55$ there are 82 disjoint intervals. Seven tests, moments through degree eight up to log 14 and refined derivative bounds resolve 75 positions including 30 signed $N$ pairs. Two further $N$ pairs are safe. The reported height is $5.259297798566$.

## §34 · How far the finite certificate goes, pp. 154–172

**Pages 154–160, Lemma 34.1 and Proposition 34.2.** At cutoff $2^{38}$ Liu stores nine exact moments using signed representatives modulo $2^{256}$ with a size proof, regroups to degree 60 and samples with step $1/128$. Analytic allowances for $W,N$ under the mass hypotheses are $5.2\cdot10^{-26},4\cdot10^{-23}$. Ball computations, integer Horner bounds, segment subdivision and half-open signed ray crossings certify windings. Direct endpoint sums check the separate axis brackets. Through $7.58$ each factor has winding 96 and 48 positive ordinates, all mutually distinct.

**Pages 160–163, Theorem 34.3.** Eight ordinary tests and a ninth with multiplier
$$R(z)=\frac{z^2}{32}\left((z-u)^2+\tfrac14\right)\left((z+u)^2+\tfrac14\right),\qquad u=2.1,$$
applied to translated $\operatorname{sinc}^{26}$ suppress the larger term at both strip corners. Bisection and the Poisson comparison control the remaining error. The 118 positions have one common prefix through 114 and 36 continuations. Pair 115 is a safe $N$ pair, 116 a $V$ pair. The first 46 $N$ signs are resolved and 47 pairs assigned to one factor each through $7.443146584931218083$.

**Pages 164–171, Propositions 34.4, 34.6–7 and Lemma 34.5.** Radius 12 with degree 275 gives 39 pairs for $V$ through $11.989$. A twentieth-power cosine taper has no zero in the strip and is positive on the axis. Chebyshev approximations recover the needed degree-nine and degree-ten terms from the stored moments. With 288-bit balls, integer contour tests and endpoint checks the reported $W,N$ positive counts are $(81,80),(90,88),(96,96)$ at $11.98,13,14$. For radius $14.1$ the degree-320 quintic polynomial uses a semicircle parametrization and Bernstein subdivision to count 47 interior roots by signed crossings. Sign brackets exhaust them. An Euler approximation for $\zeta_{\mathbb Q}$, derivative bound on a boundary mesh and harmonic minimum principle cover the denominator up to $14.1$. The resulting 47 $V$ pairs all lie below 14 and exhaust the strip through $14.09$.

**Page 172, Theorem 34.8.** At $T=14$ the inputs are $96+96+47=239$ disjoint positive-ordinate intervals. Thirteen ordinary tests with the improved moment remainders leave at most 483 prefixes at any step and 171 complete vectors. All agree through position 231. Liu reports holomorphy in the open strip through
$$|\Im s|\le13.629854111166420617525445474642,$$
with the first 92 simple $N$ pairs allocated by sign to the two threes. At position 232, a $W$ pair, all three values $-2,0,2$ survive. Here $\operatorname{ord}N=0$, so $(x,y)=(d/2,-d/2)$. Two candidates contain a pole. This is a limit of the finite tests. It gives no evidence that either pole occurs.

## §§35–37 · Relative orders, pp. 173–180

**Pages 173–175, Propositions 35.1–3.** For the cyclic complements $(n,m)=(9,5),(8,9),(7,8)$ with $n=qm-1$, write $S=\sum_iX_i$ for all extensions of the central block. Conjugation on an orthogonal matrix basis fixes only the identity line at nontrivial complement powers. Parseval forces one deficient eigencharacter. Inducing it gives a single Hecke denominator $M_i=qS-X_i$ of degree $n^2$. With $h=\operatorname{ord}S$, a pole of order $r$ forces $h\ge1$, $\operatorname{ord}M_i=qh+r$, $r\le(n-q)h$ and $\operatorname{ord}\zeta_K\ge nh$. For degree nine the formal vector $(-7,2,2,2,2)$ attains $9/7$ for the last order divided by $r$. Cone projection and a dual functional give optimal denominator degree 63. Under real nonvanishing the subgroup matches in §23 add nonnegative orbit sums $P_i$ of length $\ell=2,3$ for degrees seven and eight. This sharpens $r\le(\ell-1)h$ and gives sharp rational denominator degrees $49/2,128/3$ in the enlarged cone. The coefficient criterion over $\mathbb Q$ uses these degrees.

**Pages 176–177, Proposition 36.1 and Corollary 36.2.** For $D_{10}, C_5\rtimes C_4,D_{14}$ the complement data $(t,l,d)$ are $(4,5,2),(4,5,4),(8,7,2)$. The rotation restrictions are handled by similitude results at five and an invariant isotropic three-space at seven. Inducing the twists gives entire $R_a$, total $T=\sum R_a$, an entire twist sum $S$ and monomial $M_i=X_i+T$. The central contribution forces $\operatorname{ord}\zeta_K\ge tdr$. With Wang's degree-three input, solvability, group order at most 2000 and real nonvanishing, full zeta order at most seven suffices at the point.

**Pages 177–180, Theorem 37.1, Lemma 37.2 and Corollary 37.3.** Set $F=K^U$ for $U\triangleleft G$ and
$$b(K,U)=\operatorname{ord}_{s_0}\zeta_K-\operatorname{ord}_{s_0}\zeta_F.$$
Assume $G$ solvable and $G/U$ has an abelian normal subgroup with supersolvable quotient. In particular $U=G''$ works. A solvable permutation augmentation splits into monomial pieces by reduction to a primitive action. External products of two augmentations give the compositum inequality. Thus the bound on $b$ survives passage to subgroups and quotients.

A minimal counterexample has a faithful primitive character. Its central component $\Theta_\lambda$ restricts genuinely to proper subgroups containing the center. The nontrivial intersection $U\cap Z$ forces $1\le h$ and $th=\Theta_\lambda(1)\le b$. For $h=1$ a noncyclic complement makes every cyclic preimage proper. Matrix coefficient orthogonality then gives squared norm one and the positive degree forces one positive constituent. Cyclic cases through six use the earlier low-degree matches and factorization of the two primary planes at six. For $h\ge2$, $b\le6$ leaves $t\le3$. The residual $\mathrm{SL}_2(\mathbb F_3)$ case uses the central involution and an actual tensor product on a complement to force each virtual multiplicity nonnegative.

With $\mathrm{RZ}(K)$, meaning no real zero on $(1/2,1)$, the theorem gives holomorphy at $b\le6$ independently of group size. At seven only $t=7,D=C_8$ remains, requiring $2744\mid |G|$. At a real strip point without RZ, conjugate central sectors give a doubled bound for $|Z|>2$. Five suffices and through seven only $t=3,D=C_4$ remains.

**Normalization check for the cylinder.** Let $K/\mathbb Q$ be Galois and $t=[K:F]$. In the domain of the [relative residue identity](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/ARGUMENT-REVIEW.md), for the prime-series residues $r_g$ one obtains
$$b(K,U)=[K:\mathbb Q]\sum_{1\ne g\in U}r_g+(t-1)\operatorname{ord}\zeta_F.$$
Indeed the sum is $\operatorname{ord}\zeta_K/[K:\mathbb Q]-\operatorname{ord}\zeta_F/[F:\mathbb Q]$. At a nonzero base value the correction disappears. At a common zero keep it. This identity on the right of the critical line requires a separate boundary argument before using it on the line. In the squared-root coordinate the field argument is $2s$. The degree-three exponent in the degree-24 over degree-eight quotient has a different origin. Moreover the project’s degree-24 layer and Liu’s arbitrary normal subgroup need their own group identifications.

## §38 · Local data and automorphic descent, pp. 180–217

### Signed boundary phase and weak matches

**Pages 180–184, Theorem 38.1.** The comparison with Goel separates the hypotheses on logarithmic coefficients, complement orders and real zeros. Delete finitely many rational Euler factors of $U$ to form $V$, holomorphic at real $s>1/2$. Require the boundary phase $U/\overline U=ce^{i\alpha t}t^{i\beta}+o(1)$ away from the divisor, $|c|=1$, and an absolutely convergent real Euler logarithm on $\Re s>1$ with absolute convergence per prime at the boundary. Form
$$b_j^-=\sum_{j\le\lambda<j+1}\max(-a_\lambda,0)e^{-\lambda/2},\qquad \lambda=k\log p.$$
Square summability of these masses forces every retained coefficient to vanish. With bounded coefficients and total absolute boundary order $O(T\log(2T))$, polynomial growth of $b_j^-$ and a vanishing square sum on some $[J,L]$ with $J,L/J\to\infty$ suffice. A zero liminf after dividing cumulative square mass by $\log R$ supplies such blocks.

Landau's argument for the positive part, Fourier localization and convolution bound both signs on inner blocks. A Gaussian mean-square estimate approximates the argument by finite prime phases. For the sparse blocks one also needs bounded variation after removing a small continuous error, with jump $\pi$ times the local order, then smoothing and frequency spacing. A nonconstant good-prime phase has a strict Fourier coefficient gap. Unique factorization allows at most one resonant tuple in the finite product. Its mean cannot recover the unit phase.

**Pages 184–190, Corollary 38.2 and Theorem 38.3.** Keep the three cyclic actions, the match over $K^H$ and the determinant-normalized descent. For the §23 discrepancy mass $M(j,1)$ the needed sum is $\sum M(j,1)^2/j^2$ with polynomial growth and the same long-block condition. In particular $o(\sqrt j)$ suffices. Under RZ this yields a weak match. Without RZ a failure under the mass hypotheses forces a real zero $\sigma_0\in(1/2,1)$ of the Artin endomorphism function, of multiplicity at least two for odd $\ell$, and $\asymp e^{\sigma_0 x}/x$ good inert places with trace magnitude above one in fixed-width log windows. A sufficiently small count on one widening sequence therefore suffices at this step. Earlier descents for $m=8,9$ still need justification without RZ. The examples comparing cumulative and block conditions are abstract sequences.

For $L=P^{D'}$, $d=[L:\mathbb Q]=\ell t^2[k:\mathbb Q]$, the line hypothesis for $\zeta_L$ permits a fixed ratio $R\ge12d$ and a zero liminf on $[J,RJ]$. Endomorphism traces count affine fixed points, bounding the quotient orders by the $\zeta_L$ multiplicities. Localization, weighted zero equidistribution and a smoothed fourth power of sinc bound average phase error. A divergent coefficient square sum produces a small translation of fixed variance. Its fourth moment forces mean distance from $2\pi\mathbb Z$ at least $15/16$, above the allowed error. For a convergent square sum a nontrivial independent circle tail has full real support, forcing essential phase separation two, also impossible. The interval estimate here is an asymptotic input about actual prime discrepancies.

**Pages 190–195, Theorem 38.4.** For an $A_5$ extension and a cyclic cubic base change, assume both binary matches upstairs and the specified normalized descents. The ordinary five comparison additionally uses $\mathrm{RZ}(KM)$, the binary six comparison proceeds without it. Infinitely many mismatches let a quadratic or trivial twist isolate a nonzero prime coefficient at the least mismatching residue degree. Across the three cubic twists the quotient orders are even and sum to zero. A discrepancy therefore requires repeated Hecke zeros. Branch cuts from off-line divisors cost $e^{X(\sigma-1/2)}$ with $X=c\log H$, $0<c<1/8$. Smoothing and the convergent or divergent square-sum arguments force a weighted lower bound of order $H\log H$ for the sum of half-multiplicities rounded down, uniformly on $[Y,Y+H]$, $0\le Y\le H^A$ for fixed $A>0$. Under the three line hypotheses a cell second moment and parity selection give that many distinct ordinates separated by at least $1/\log H$ with bounded total multiplicity. The sufficient sparse-repetition upper estimate remains open.

### Relative orders and local hypotheses

**Pages 195–197, Corollary 38.5.** Liu specifies where Wang's quartic base change suffices, why total oddness fails for the totally real quintic and why a rank-two or rank-three base change test leaves the rank-eight question distinct. For a projective $A\rtimes C_m$ with perfect scalar pairing the power map and a complement lift recover a section $S(p,m)=H_p\rtimes C_m$, where $H_p$ has order $p^3$ and exponent $p$. Replace RZ in the group setup of §37 by requiring every section onto $S(3,4)$ to have some finite decomposition image containing $H_3$ as in the corollary. This supplies the ternary comparison. At degree six coprime cocycle orders split the lifts. In the quaternion case restricting the two eigenspaces and using a complement forces genuineness. The result covers real $s_0$ with $b\le7$, arbitrary $s_0$ with $b\le4$, also $b\le6$ excluding $S(5,3)$ and $b\le7$ excluding both $S(5,3),S(7,4)$.

**Pages 197–199, Theorem 38.6.** Under §37 including RZ, the only candidates through $b=11$ are as follows. The pole bounds concern the reduced case.

| $t$ | complement | $h$ | minimum $b$ | divisor of original group order | maximum pole order |
|---|---|---|---|---|---|
| 7 | $C_8$ | 1 | 7 | 2744 | 1 |
| 4 | $D_{10}$ | 2 | 8 | 320 | 1 |
| 9 | $C_5$ | 1 | 9 | 1215 | 7 |
| 9 | $C_{10}$ | 1 | 9 | 2430 | 1 |
| 11 | $C_{12}$ | 1 | 11 | 15972 | 1 |

For cyclic actions the Frobenius orbit must include inversion. Isomorphic summands would give an invariant isotropic graph by norm surjectivity. Index-two restrictions pair the twists. Higher multiplicity uses the ternary plane calculation, binary quadratic refinements and the scalar commutator determinant forcing divisibility of every multiplicity in the exceptional ternary factor. Wang's degree-three input is unnecessary here.

**Pages 199–203, Theorem 38.7.** Still assuming §37 and RZ, impose every exclusion whose threshold is at most $b\le39$. Each number in the right column must fail to divide $|G|$.

| Threshold | Excluded divisors | Threshold | Excluded divisors |
|---|---|---|---|
|7|2744|23|97336, 146004|
|8|320|25|40625|
|9|1215|26|26364|
|11|15972|27|15309|
|12|648|29|121945|
|13|15379|31|238328|
|16|1792, 4608, 8704|32|22528|
|17|44217|34|39304|
|19|34295|37|962407|
|22|26620|38|61731|

The reduction forces $t^2\operatorname{rad}(t)|D|$ to divide the original order. The $h=1$ enumeration uses prime tori, decompositions into nonrepeating simple factors and earlier tensor matches. For $h\ge2$ only $t\le19$ remains. The proof bounds multiplicity lifts, uses self-centralization of the Fitting subgroup, excludes invariant isotropic summands and treats a binary six-space by inverse weight pairs, including a three-plane tensor induction. These are sufficient exclusions. A divisor appearing in the group order does not exhibit a pole.

**Pages 203–206, Corollaries 38.8–9.** Under the local condition of 38.5 at real $s_0$ through $b=9$ only a simple pole with $|Z|=2,t=4,D=D_{10},h=2$ remains. Its reduced group has order 320. At $1/2$ the functional equation forces negative global root numbers for the two fours and a negative product for the conjugate eights. Local Gauss sums relate that product to conductor parity at five. For wild inertia the last positive lower ramification index $j$ contributes $6j/e$ with $e=|I|/5$. Odd parity requires the entire order-20 normalizer. Exclude an inertia section $C_5\rtimes C_4$ with the generator acting by inversion at places over five of odd absolute residue degree. Then the required odd sum cannot occur. Tameness above five suffices for that additional condition. Rational character values alone leave the global signs undecided.

### Signed permutations and the exterior square

**Pages 206–209, Theorem 38.10.** Set $H=A\rtimes D$ with $A$ the even binary signs on five coordinates and $D=D_{10}$ or the faithful $F_{20}$. For a finite-image symplectic similitude four with projective field $P$ and multiplier $\mu$, the perfect commutator pairing gives sixteen weight lines in its endomorphism algebra. The normalized exterior square splits into the invariant line and a faithful signed five $W$. Under $\mathrm{RZ}(P)$ the five has a cuspidal weak match. The proof begins over the rotations, then descends in one or two quadratic steps. The partition $1+5$ and good-place exterior transfer identify the descended constituents. The four with normalized spectrum $(x,x^{-1},y,y^{-1})$ produces
$$w=(1,xy,(xy)^{-1},x/y,y/x).$$
Recovering $x^2$ from the two products leaves a common sign. The local table makes the five-dimensional squared-trace discrepancy nonnegative at every power. The endomorphism comparison forces it to vanish. Chebotarev tests and twisting align the multipliers. In degree four a common sign can still change the list at a reflection with both transposition signs negative or a negative four-cycle. The exterior square therefore gives a second explicit example of an observation losing information.

**Pages 209–212, Corollaries 38.11–12, Theorem 38.13 and Corollary 38.14.** Lifting the signed five through the projective symplectic four and using singleton and pair orbits, twists and induction gives matches for all irreducibles of $H$. For an irreducible quintic induction with normal closure group $D$ and conjugate ratios of order dividing two on the normal closure, extending the common square and correcting the determinant reduces to the signed five. At each real $\beta\in(1/2,1)$ write $a=\operatorname{ord}_\beta\zeta_P$, $b=\operatorname{ord}_\beta(\zeta_P/\zeta_{P^A})$. RZ can be replaced by any one of the following at each point.

- $a\le10$ or $b\le9$.
- $\zeta_k(\beta)\ne0$ and $a\le9+|D|/5$.
- $\zeta_T(\beta)\ne0$ and $b\le14$ for the quintic point field $T$.

The exterior and symmetric square discrepancies agree by comparing squared spectra. A failure would force simultaneous zeros of constituents with enough total degree to exceed these budgets. For $D_{10}$ a total $\sum_\beta b<15$ guarantees at least two of the three signed fives and their reflection twists, and a total below 25 at least one and its twist.

**Pages 212–217, Corollary 38.15 and Proposition 38.16.** Over $\mathbb Q$ the root discriminant thresholds for totally imaginary and totally real fields are respectively $52,136$ in degree 160 and $38,96$ in degree 320. A failed comparison forces a large order in a pointwise nonnegative class function with nonnegative irreducible coefficients. A compact cosine autocorrelation, conductor subtraction and inertia projection give the root discriminant lower bound (90). For $D_{10}$ the contributions at 2 and 3 are compulsory. Alternating integral bounds at widths 12, 17, 22, 24 exclude failure.

Here the quintic changes to $X^5-2X^4+7X^3-11X^2+5X+1$. Adjoin the square roots of $1+4x_i^2-8x_i^3+8x_i^4$ over the splitting field. The discriminant, factorizations and stabilizer computation give a dihedral base. A square norm, nonsquare reduction and irreducibility of the quotient of the five binary coordinates by the constant vector give four independent square classes. The unramified Kummer layer yields degree 160 and root discriminant $\sqrt{1367}<37$. The claimed gain is cuspidal matching. Hecke induction already gives entireness here, and the sign issue for the projective four persists.

## §39 · Common zeros in cubic descent, pp. 217–221

**Theorem 39.1.** Assume both binary matches over the cyclic cubic field $M$ above $E$, with $K/E$ of group $A_5$, common scalar normalization and determinant-normalized descents. The symbols change from §31. Here $V_i$ are the two threes, $Q$ the four, $W$ the five, $N=V_1+V_2$, $T=N+Q$, $P_i=V_i+Q+W$. In the binary list $r_i$ are the lifts, $S$ the normalized symmetric cube and $B=r_1\otimes\operatorname{Ad}r_2$.

For one common quadratic or trivial $\chi$ and cubic twists $\theta_j=\chi\epsilon^j$, take the minimum of the individual orders divided by the following thresholds and rounded down, separately in each row.

| List | Simultaneous entries | Thresholds in order |
|---|---|---|
| Ordinary | $N,T,P_1,P_2,1+Q,\mathrm{Reg}$ | $2,3,2,2,1,10$ |
| Binary | $B,S+B,r_1+S+B,r_2+S+B,2r_1+2r_2+4S+6B$ | $2,3,4,4,20$ |

The proof aligns automorphic candidates using base change, cuspidality and central characters. Power traces give a common discrepancy on both threes and the four, and a second common discrepancy on the two binary lifts and their normalized cube, doubled on $B$. The order-two alternative leaves the five unchanged. Under $\mathrm{RZ}(KM)$ that alternative is excluded, $W$ can be appended with threshold two and the $P_i,\mathrm{Reg}$ thresholds become four and twenty. The three twist quotients multiply to one. A pole of one quotient forces the corresponding list of simultaneous vanishings. Inductions from lines make the listed orders nonnegative. Two distinct rational primes with mismatches let weak approximation choose one $\chi$ for both lists.

Infinitely many mismatches force the §38.4 weighted $H\log H$ lower bound for each list's minimum, summed over twists and distinct first-entry zeros in the right half of the strip. Under line hypotheses for the three twists of the first entry, the same order of magnitude holds for separated ordinates carrying a positive minimum for some twist. Within one list the point and twist are shared. Across the two lists even the ordinates can differ. The proposed upper bound $o(H\log H)$ for simultaneous double $N$ and triple $T$ zeros along a sequence for each eligible $\chi$ is open in this argument. The initial binary matches remain hypotheses.

## What to carry back to the tensor calculation

Start by writing the rows available to each observer. Test their common kernel on the difference of the two labels of interest. If a row separates them, derive its normalization and the loss in passing from exact entries to an analytic estimate. In §32 the parity restrictions and tail bounds did this for a finite list. In the cylinder the dual rows produce the exact four-label crossing. To recover a price inequality one must still specify the sites, permitted local maps, competing terms, precision, and costs already paid for shared information. The exact trace identity gives the target of that comparison. It cannot supply its lower bound by itself.

The two most useful checks are now explicit. First exchange the two hidden labels and recalculate the observable. Then leave every computed entry unchanged and vary the uncomputed tail within its proved allowance. Liu's example on p. 172 passes the allocation test through 231 positions and leaves the next one undecided. A proof about all scales must explain why its own possible failures cannot survive arbitrarily far out.
