# Mersenne exponents represented by a discriminant −23 form

31 December 2026. Written proof and independent adversarial checks. The starting idea from the lead is to use a minimal bad product of prime divisors of the exponent. The refinement here replaces the varying prime threshold by a single maximal compulsory divisor with a summable cost. It also determines the best possible order for this particular test.

Let $M_n=2^n-1$ and $\mathcal R$ be the set of positive integers $n$ for which $M_n$ is represented over $\mathbb Z$ by at least one of $x^2+xy+6y^2$ and $2x^2+xy+3y^2$. Write $\chi(t)=(t/23)$.

**Theorem.** As $X\to\infty$,
\[
 \#\{n\le X:n\in\mathcal R\}
 \ll \frac{X(\log\log X)^4}{(\log X)^{9/10}} .
 \tag{1}
\]
This uses only elementary prime estimates, character sums with fixed modulus 11, and quadratic reciprocity. The set satisfying all the compulsory-divisor conditions below has order **exactly** the right side up to constants. This is sharpness of the test, not a matching lower bound for $\mathcal R$.

## 1. Minimal bad products force divisors

Each form can be written as $Q=ax^2+xy+by^2$ with $4ab-1=23$. Then $4aQ=(2ax+y)^2+23y^2$. For an odd prime $p$ with $\chi(p)=-1$, quadratic reciprocity gives $(-23/p)=(p/23)=-1$. If $p\mid Q$, reduction modulo $p$ therefore forces $p\mid x,y$. Iteration shows that $p$ occurs to even valuation in every positive represented integer. This is also the [mass-row obstruction](../mass/README.md). The prime 2 cannot divide $M_n$, and the argument does not treat the ramified 23 as inert.

The order of 2 modulo 23 is 11, since $2^{11}=2048\equiv1$ and 11 is prime. For $d=1,\ldots,10$ the respective residues $M_d\bmod23$ are $1,3,7,15,8,17,12,2,5,11$. Thus $\chi(M_d)=1$ on the good classes
\[
 G=\{1,2,5,7,8\}\pmod{11},
\]
and $-1$ on $\{3,4,6,9,10\}$. This extends to all $d$ prime to 11 by periodicity.

Call $d$ minimal bad if it is a squarefree product of primes $\ell>11$ with $\ell\not\equiv1\bmod11$, its class is bad, and every proper divisor has good class. Define
\[
 C_d=\prod_{e\mid d}M_e^{\mu(d/e)}=\Phi_d(2).
\]
All factors are nonzero modulo 23 and the single bad sign gives $\chi(C_d)=-1$. For completeness the following calculation proves integrality as well as the primitive-divisor alternative, without any primitive-prime theorem.

For an odd prime $p$, write $f=\operatorname{ord}_p(2)$. The prime cannot occur unless $f\mid d$. For $a\ge1$,
\[
 v_p(M_{fa})=v_p(M_f)+v_p(a).
\]
Indeed the geometric quotient is a unit modulo $p$ for a multiplier prime to $p$, and raising an element congruent to 1 to the $p$th power increases its difference valuation by exactly 1 by binomial expansion for odd $p$. Write $r=d/f$, squarefree since $d$ is. Then
\[
 v_p(C_d)=\sum_{a\mid r}\mu(r/a)(v_p(M_f)+v_p(a))
 =\mathbf1_{r=1}\,v_p(M_f)+\mathbf1_{r=p}.
 \tag{2}
\]
The second sum equals 1 when $r=p$, and otherwise vanishes by pairing divisors at a different prime of $r$ or by $p\nmid r$. Also $v_2(C_d)=0$. Thus $C_d$ is a positive integer. The product identity with $\Phi_d(2)$ follows by inversion of the cyclotomic factorization, but the proof needs only the displayed product.

Fix once and for all **one** prime $p=p(d)$ with $v_p(C_d)$ odd and $\chi(p)=-1$, for example the least. Such a choice is possible by multiplicativity. Put $W(d)=\operatorname{lcm}(d,p)$. If $n\in\mathcal R$ and $d\mid n$, then
\[
 W(d)\mid n .
 \tag{3}
\]
There are two disjoint cases.

* If $p\nmid d$, (2) gives $f=d$, so $p\equiv1\bmod d$, hence $p>d$. As $v_p(M_d)$ is odd, $v_p(M_n)=v_p(M_d)+v_p(n/d)$ is even only if $p\mid n/d$. Thus $W=dp>d^2$.
* If $p\mid d$, $f=d$ is impossible since $f\mid p-1$. Thus $d=ep$ with $e=f$, $p\mid2^e-1$ and $p\equiv1\bmod e$. Here $W=d$. No extra factor $p$ is forced by this argument. Although (3) is automatic in this case, such $d$ are sufficiently sparse.

These cases are both real. For $d=17$, $p=131071=M_{17}$ is prime and inert, and $p\nmid d$. For $d=233\cdot1399=325967$ both factors are 2 modulo 11 and their product is 4, a minimal bad class. The inert prime $p=1399$ has order 233 and $v_p(C_d)=1$, although $v_p(M_d)=2$. Insisting on a primitive witness in the second case would require more proof. [Exact checks](Mersenne.json) verify these statements about the indicated witnesses, without a claim that 1399 is the least witness for its $d$.

## 2. The maximal compulsory divisor removes the threshold loss

For each $2/3<s<1$ one has
\[
 \sum_{d\ {\rm minimal\ bad}} W(d)^{-s}<\infty .
 \tag{4}
\]
The first case costs at most $\sum_{d\ge2}d^{-2s}$ by the single fixed choice. In the second case, for each $e\ge2$ there are at most $e$ possible distinct primes $p$ since all divide $2^e-1$. They are of the form $1+ke$ with distinct positive $k$, so their total weight is bounded by
\[
 \sum_{p:\,\operatorname{ord}_p(2)=e}p^{-s}
 \le e^{-s}\sum_{k\le e} k^{-s}\ll_s e^{1-2s}.
\]
Including $e^{-s}$ leaves $\sum_{e\ge2}e^{1-3s}<\infty$. There is no prime of order 1. The multiplicity of different $d$ with the same $W$ causes no problem in (4).

Let $\mathcal E$ be the set satisfying (3) for every minimal bad $d\mid n$. For $n\in\mathcal E$ choose a maximal numerical value $W(d)$ over these $d$, taking the dummy value $W=1$ when none exists. Let $Y=\max(11,W)$. **All** subset products of the distinct primes of $n$ larger than $Y$ and outside class 1 modulo 11 must be good. Otherwise a minimal bad product among them has compulsory divisor larger than $W$. Thus the possible lists of prime residues, in nondecreasing order with repetitions allowed across distinct primes, are as follows.
 
| Length | Lists whose every subset product is good |
|---|---|
| 1 | 2, 5, 7, 8 individually |
| 2 | (2,8), (5,7), (5,8), (7,7), (7,8) |
| 3 | (5,7,8), (7,7,7), (7,7,8) |
| 4 | (7,7,7,8) |
| 5 | none |

Each line is checked by appending a residue no smaller than the last and requiring every one-entry deletion to be on the preceding line and the full product to be good. A longer list would contain a length-five list. Hence at most four distinct primes larger than $Y$ outside class 1 can divide $n/W$.

## 3. Elementary upper count

Write $\ell(t)=\log(2t)$ and $L_2(t)=1+\log\log(3t)$ for $t\ge1$. Let $F_Y(m)$ indicate at most four distinct prime divisors of $m$ larger than $Y$ and outside class 1. We claim
\[
 \sum_{m\le T} F_Y(m)
 \ll T\,\ell(Y)L_2(T)^4/\ell(T)^{9/10}\qquad(T\ge1).
 \tag{5}
\]

Here are the fixed-modulus facts needed. The elementary Chebyshev bound $\sum_{p\le t}\log p\ll t$ follows by bounding the product of primes in $(k,2k]$ by $\binom{2k}k\le4^k$ and summing at powers of two. Thus $\sum_{p^j\le t}j\log p\ll t$, since $j\ge2$ costs $O(\sqrt t\,\ell(t)^2)$ by summing over $j\le\log_2 t$. Also $\sum_{p\le t}(\log p)/p\ll\ell(t)$ by dyadic summation. For $t\ge3$ take $\sigma=1+1/\log t$. Replacing $p^{-\sigma}$ by $1/p$ through $t$ costs $O(1)$ in total by the last estimate. The usual absolutely convergent Euler product gives $\sum_{p\le t}1/p\le\log\log t+O(1)$ since $\zeta(\sigma)\le1+1/(\sigma-1)$.

Take the ten Dirichlet characters $\psi$ modulo 11, given by $\psi_j(2^k)=e^{2\pi ijk/10}$, extended by zero on multiples of 11. Every nonprincipal $L(\sigma,\psi)$ is bounded as $\sigma\downarrow1$ by its zero period sum and Abel summation. The principal one is $(1-11^{-\sigma})\zeta(\sigma)$. Finite character orthogonality gives, for real $\sigma>1$,
\[
 \log\prod_\psi L(\sigma,\psi)=
 \sum_{p\ne11}\sum_{j\ge1}\frac{10\,\mathbf1_{p^j\equiv1\bmod11}}{j p^{j\sigma}}
 \ge10\sum_{p\equiv1\bmod11}p^{-\sigma}.
\]
The product is positive by conjugation and the real Euler factors. Consequently $\sum_{p\le t,\ p\equiv1\bmod11}1/p\le\frac1{10}\log\log t+O(1)$. No prime number theorem for progressions is needed.

Bounding the unrestricted primes at most $Y$ and those in class 1 by Euler products now gives
\[
 \sum_{m\le T}\frac{F_Y(m)}m
 \ll\ell(Y)\ell(T)^{1/10}
 \left(1+\sum_{p\le T}\frac1{p-1}\right)^4
 \ll\ell(Y)\ell(T)^{1/10}L_2(T)^4 .
\]
The four additional factors permit arbitrary exponents at at most four further primes. The indicator is hereditary under division, so by expanding $\log m$ over its exact prime powers,
\[
 \sum_{m\le T} F_Y(m)\log m
 \le\sum_{u\le T} F_Y(u)\sum_{p^j\le T/u}j\log p
 \ll T\sum_{u\le T} F_Y(u)/u.
\]
Use $\log m\ge(\log T)/2$ above $\sqrt T$ and the trivial count below it, proving (5).

For $W\le\sqrt X$, (5) with $T=X/W$ costs
$\ll X L_2(X)^4\ell(X)^{-9/10}\ell(\max(11,W))/W$.
These bounds sum by (4), including the dummy value. For $W>\sqrt X$ the trivial bound costs at most $X\sum_{W>\sqrt X}W^{-1}\ll_s X^{(1+s)/2}$ by (4). This proves (1) even for $\mathcal E$.

## 4. Sharpness for the compulsory-divisor test

We prove the matching order for $\mathcal E$ by producing squarefree exponents with $\chi(M_d)=\chi(\Phi_d(2))=1$ for **every** divisor $d$ of the exponent, including 1. We first justify the required prime supplies with elementary estimates.

### Reciprocal sums in each reduced class

The nonprincipal $L(\sigma,\psi)$ are Lipschitz down to 1. This follows by termwise differentiation for $\sigma>1$ and a uniform Abel bound on the tails of $\sum\psi(n)(\log n)n^{-\sigma}$ for $\sigma\ge1$, since the amplitudes decrease for $n\ge3$. The real nonprincipal character has first-period partial sums $1,0,1,2,3,2,1,0,1,0,0$, so its value at 1 is positive by partial summation. A zero at 1 for a nonreal character would force a conjugate zero as well. The product in §3 would then be $O(\sigma-1)$, contradicting its lower bound 1. All nonprincipal limits are therefore nonzero.

For each nonprincipal character the logarithm defined by its Euler expansion on the real ray $\sigma>1$ stays bounded as $\sigma$ decreases to 1. Indeed the image near 1 lies in a disk about a nonzero point avoiding zero. A continuous logarithm there differs from the Euler logarithm by a constant integral multiple of $2\pi i$. The contribution of higher prime powers to the logarithm is bounded absolutely. Thus by character orthogonality,
\[
 \sum_{p\equiv a\bmod11}p^{-\sigma}
 =\frac1{10}\log\frac1{\sigma-1}+O(1)
\]
for each reduced residue $a$ as $\sigma\downarrow1$. To remove the tail above $t$ when $\sigma=1+1/\log t$, Chebyshev gives at most $O(u/\log u)$ primes in $(u,2u]$. Hence the tail is bounded by a constant times
$\sum_{j\ge0} e^{-j\log2/\log t}/\log t=O(1)$.
Using the local replacement from §3 gives
\[
 \sum_{p\le t,\ p\equiv a\bmod11}1/p
 =\tfrac1{10}\log\log t+O(1).
 \tag{6}
\]

### A final large prime in class 1

A harmonic estimate alone does not justify a lower count on every large scale. We give the needed extra step. Let $a$ now be the Dirichlet convolution of the ten characters, and $b$ that of the nine nonprincipal ones. Denote their prefixes by $A$ and $B$. For $p\ne11$ the local series of $a$ is $(1-z^f)^{-10/f}$ with $f$ the order of $p\bmod11$. Thus $a\ge0$. Also
\[
 B(t)\ll t^{8/9}\ell(t)^8,\qquad
 \sum_{n\le t}|b(n)|\ll t\ell(t)^8 .
\]
For the first bound count nine-tuples with product at most $t$. If all coordinates are at most $t^{1/9}$ the cut is automatic and the nine signed sums are bounded individually. Otherwise select the first coordinate larger than this threshold. For each fixing of the others the selected sum over an interval is bounded, and the product of the other eight is at most $t^{8/9}$. The elementary count of $k$-tuples with product at most $u$ is $\le u(1+\log u)^{k-1}$ by summing the last coordinate trivially. This gives both assertions.

Consequently $\sum b(n)/n$ converges and equals $\prod_{\psi\ne\psi_0} L(1,\psi)>0$ by Abel summation and passage from $\sigma>1$ using absolute convergence there. The principal prefix is $P(t)=(10/11)t+O(1)$. Use the hyperbola decomposition with $D=\sqrt x$:
\[
 A(x)=\sum_{n\le D} b(n)P(x/n)+\sum_{k\le D}\psi_0(k)B(x/k)-P(D)B(D)
     =K x+O(x^{17/18}\ell(x)^8),
\]
where $K=(10/11)\sum b(n)/n>0$. The tail of the main term is $O(xD^{-1/9}\ell(D)^8)$, the second sum is $O(x^{8/9}D^{1/9}\ell(x)^8)$, and the corner is $O(D^{17/9}\ell(D)^8)$. In particular $A(x)=Kx+O(x^\theta)$ for a fixed $\theta<1$.

Define $\Lambda_a(p^j)=10\log p$ when $p^j\equiv1\bmod11$ and zero otherwise, with zero off the prime powers. Differentiating each formal local product or comparing coefficients yields $a(n)\log n=(a*\Lambda_a)(n)$. Then
\[
 Kx\log x+O(x)=\sum_{n\le x}a(n)\log n
 = Kx\sum_{d\le x}\Lambda_a(d)/d+O(x).
\]
Indeed partial summation gives the left estimate. The error from $A(x/d)$ is $O(x^\theta\sum_{d\le x}\Lambda_a(d)d^{-\theta})=O(x)$ by Chebyshev and dyadic subdivision. Higher powers cost a bounded amount in the harmonic sum. Therefore
\[
 10\sum_{p\le x,\ p\equiv1\bmod11}\frac{\log p}p=\log x+O(1).
\]
Subtract at $x$ and $x/C$ for a sufficiently large fixed $C$. The remaining sum is bounded below by a positive constant and each term is $O_C(\log x/x)$. There are $\gg x/\log x$ primes in class 1 in this interval, for every sufficiently large real $x$.

### Constructing the lower family

Take $U=X^\eta$ for a sufficiently small fixed $\eta>0$. Choose squarefree $m$ with all prime factors in $(11,U]$, exactly one in class 8, exactly three in class 7, and any number in class 1 modulo 11. The total reciprocal weight of these $m$ is
\[
 \asymp (\log U)^{1/10}(\log\log U)^4.
\]
For class 1 use the product $\prod(1+1/p)$ and (6). For class 8 use (6) directly. For the three distinct class 7 primes, subtract the repeated-coordinate contributions from the cube of the reciprocal sum and divide by six. The removed terms cost $O(\log\log U)$ by convergence of $\sum p^{-2}$. In the probability measure proportional to these weights, the expected $\log m$ is at most
$4\log U+\sum_{p\le U}(\log p)/(p+1)\ll\log U$.
Choose $\eta$ so small that this is $\le(\log X)/8$ eventually. By Markov at least half the mass lies at $m\le X^{1/4}$.

For each retained $m$ append one prime $P\equiv1\bmod11$ in $(X/(Cm), X/m]$, with the fixed $C$ above. There are $\gg X/(m\log X)$ choices. This prime exceeds $\sqrt X$ eventually and is uniquely determined by $mP$, so the constructions are distinct. All subset products have good class by the length-four row of the table. Every divisor $d\mid mP$ has $\chi(M_d)=1$, whence also $\chi(\Phi_d(2))=1$. These exponents lie in $\mathcal E$ without needing any exceptional witness. Summing gives
\[
 \#\{n\le X:n\in\mathcal E\}\asymp
 X(\log X)^{-9/10}(\log\log X)^4 .
\]
Thus improving (1) for actual representation requires an obstruction that can still operate on integers passing all these character tests. Products of two distinct inert primes can have positive quadratic character, so this lower family is no proof of representation.

## Verification and library scope

[Mersenne.py](Mersenne.py) uses exact integers only. It checks the residue classes, every multiset of length at most five, the primitive and nonprimitive witness examples, all 64 divisors of one sample lower skeleton and the real character prefixes. The [output](Mersenne.json) records the script hash. These checks supplement the proof.

The local [pair proof](../mass/pair/README.md) gets the inverse relationship between representation counts and the mass and signed rows, and exact finite facts at 11 and 23. The Night and matrix searches covered Mersenne, mersenne_lt_mersenne, history and equivalents, orderOf_pow and cyclotomic evaluation. The first structural bridge from the loaded Mathlib Mersenne monotonicity lemma was [OrbArithmetic.Peak.Alternating.representative](../../orb-arithmetic27/WidthAlternating.lean#L36), using positive multiplication monotonicity on an ordered semiring. It takes an alternating band configuration and chooses an integer dilation index with prescribed zero parity. Its multiplication step transfers the power inequality but does not give the finite-band hypotheses or any prime valuation. I inspected this lead as a comparison, without relying on it. The argument in §1 derives its own order and valuation facts, and the upper count and sharpness proofs use no analytic continuation, prime number theorem or Prime Orb receiver. There is no new Lean declaration in this note.

