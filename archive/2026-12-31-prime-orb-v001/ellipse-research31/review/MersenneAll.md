# Mersenne exponents, all divisor indices and exact exclusions

31 December 2026. Independent written review of [the density proof](Mersenne.md). The new exact constraints concern actual representation. The character-test lower bound has a different scope, specified below. [AllIndices.py](AllIndices.py) and [its output](AllIndices.json) verify the numerical certificates by exact integer arithmetic. There is no new Lean run in this review.

Let $M_n=2^n-1$, and let $\mathcal R$ consist of positive exponents for which either integral form $x^2+xy+6y^2$, $2x^2+xy+3y^2$ represents $M_n$. Put $\chi(u)=(u/23)$ and call primes with $\chi(p)=-1$ inert. As in [§1](Mersenne.md), the valuation of every inert prime in $M_n$ is even for $n\in\mathcal R$. The prime 23 is ramified. The elementary order formula for odd primes, with $f_p=\operatorname{ord}_p 2$, is
\[
 p\mid M_a\ \Longleftrightarrow\ f_p\mid a,\qquad
 v_p(M_{ab})=v_p(M_a)+v_p(b)\quad(p\mid M_a).
\]
In particular an odd valuation at any divisor index $a\mid n$ forces $p\mid n/a$ if $p$ is inert. This works with repeated prime factors.

**Results.** For $n\in\mathcal R$,
\[
 3\nmid n,\qquad 4\nmid n,\qquad 10\nmid n,\qquad 11\nmid n.
 \tag{1}
\]
In particular $23\nmid M_n$. The even branch satisfies
\[
 \#\{n\le X:n\in\mathcal R,\ 2\mid n\}\ll X(\log X)^{-9/10}\log\log X.
 \tag{2}
\]
The global bound remains $O(X(\log X)^{-9/10}(\log\log X)^4)$. Both orders are attained up to constants for the corresponding tests using the quadratic character at every divisor index, including prime powers. Neither lower bound applies to actual representation.

## 1. The ramified branch is empty

Suppose $11\mid n$. Since $M_{11}=23\cdot89$ and $\chi(89)=-1$, we have $v_{89}(n)$ odd. In particular $979=11\cdot89\mid n$.

Here is a maximal-prime argument in a form suggested by the rows reviewer. If an inert prime other than 89 divides $n/11$, take the largest such prime $\ell$. Then
\[
 S=M_{11\ell}/M_{11}=\sum_{i=0}^{\ell-1}2^{11i}
 \equiv \ell\pmod{23}.
\]
Thus $\chi(S)=-1$. Choose an inert $p$ of odd valuation in $S$. Since $2^{11}\equiv1\bmod89$ also gives $S\equiv\ell\bmod89$, we have $p\ne89$. Hence $p\nmid M_{11}$, so $f_p\mid11\ell$ and $f_p\nmid11$. Even if $\ell=11$ this implies $\ell\mid f_p$, whence $p>\ell$. Also $p\ne11$ since $f_{11}=10$ cannot divide the odd number $11\ell$. Its odd valuation in $M_{11\ell}$ forces $p\mid n/(11\ell)$. This contradicts maximality. It follows that every inert prime dividing $n/11$ equals 89.

A fixed coprime divisor at index 979 finishes the proof. The [Cunningham Project main tables, Table 2−, row 979](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt) give the candidate
\[
 D=7883576248112389199.
\]
Direct integer arithmetic gives
\[
 D\mid M_{979},\qquad \gcd(D,M_{979}/D)=1,\qquad
 \gcd(D,11\cdot89)=1,\qquad D\equiv19\bmod23.
\]
The last residue is a nonsquare, so some inert $p\mid D$ has odd valuation there, and coprimality preserves its odd valuation in $M_{979}$. This forces $p\mid n/979$ and $p\ne89$, a contradiction. The argument needs neither primality of $D$ nor completeness of any table. The direct verification uses just a power of two, a division, two gcd calculations and a small residue. This proves $11\nmid n$. Since $f_{23}=11$, also $23\nmid M_n$.

The inert prime 11 occurs once in $M_{10}=1023$. Thus $10\mid n$ would force $11\mid n$. The inert prime 5 occurs once in $M_4=15$, so $4\mid n$ would force $5\mid n$, hence $10\mid n$. This proves the two even exclusions, including all higher powers of 2.

In contrast, the values $M_n$ are odd and both forms locally represent every odd 2-adic unit. For the first, set $x=1$ and solve in $y$ starting at $y=0\bmod2$. For the second, set $y=1$ and solve in $x$ starting at $x=0\bmod2$. Both derivatives are odd, so changing the variable by $2^k$ toggles exactly the next bit modulo $2^{k+1}$. The restrictions on the exponent came from odd inert primes.

## 2. A largest inert divisor and an order test

There is a short proof that $3\nmid n$. For every prime $q\mid n$ the character $\chi(M_{n/q})$ is negative precisely when $q$ is inert and $q\mid M_n$. Indeed, the inert primes already dividing $M_{n/q}$ lose $v_p(q)$ from their even valuations in $M_n$, and $q\mid M_n$ implies $q\mid M_{n/q}$ by Fermat. Let $G=\{1,2,5,7,8\}$ be the positive index classes modulo 11. If $3\mid n$, then $7\mid n$ by the odd valuation in $M_3$. With $T=n\bmod11\in G$, the split prime 3 forces $T/3\in G$ and the inert 7 forces $T/7\notin G$. Among $T\in G$ the first condition forces $T=2$, while the second forces $T=8$. The [order profile argument](OrderProfiles.md) extends this one-step test to all prime powers and all smaller prime divisors.

The following independent proof gives a useful criterion on a largest inert prime.

Assume $11\nmid n$ and $n\in\mathcal R$. For $11\nmid a$, put $s(a)=\chi(M_a)$, a function of $a\bmod11$ with positive classes $G=\{1,2,5,7,8\}$. Suppose there is an inert prime dividing both $n$ and $M_n$, and let $\ell$ be the largest one. For every $a\mid n/\ell$,
\[
 \frac{s(a\ell)}{s(a)}=(-1)^{\mathbf 1_{f_\ell\mid a}}.
 \tag{3}
\]
Indeed, an inert prime $p$ dividing $M_{a\ell}/M_a$ and already dividing $M_a$ occurs with valuation $v_p(\ell)$, hence only $p=\ell$ contributes. Otherwise $f_p\mid a\ell$ and $f_p\nmid a$, giving $p>\ell$. An odd valuation would force $p\mid n/(a\ell)$ and contradict maximality since $M_{a\ell}\mid M_n$. Thus the only possible odd contribution is the stated one.

Setting $a=1$ gives $s(\ell)=1$. Since $f_\ell\mid n$ and $f_\ell\mid\ell-1$, we may also set $a=f_\ell$ and obtain a sign change. Hence $r=\ell\bmod11$ lies in $\{2,5,7,8\}$. Define $N_r=\{t\in(\mathbb Z/11)^\times:s(rt)\ne s(t)\}$. Equation (3) says the divisors $a\mid n/\ell$ with residue in $N_r$ are precisely the multiples of $f_\ell$. In particular this property is preserved on passing to a multiple that still divides $n/\ell$.

Suppose $3\mid n$. The following table lists inert primes, each of valuation one at the indicated index. Primality follows by trial division through the square root, and valuation by modular powering.

| $a$ | $p$ | $p\bmod23$ | $2^a\bmod p^2$ |
|---:|---:|---:|---:|
| 3 | 7 | 7 | 8 |
| 21 | 337 | 15 | 52910 |
| 7077 | 42463 | 5 | 1522553329 |

Successive applications force $3\cdot7\cdot337\cdot42463\mid n$. The largest $\ell$ above exists and is at least 42463. Equality is impossible since $42463\equiv3\bmod11$. The whole product now divides $n/\ell$. The following pairs have $a\mid b\mid n/\ell$, $a\bmod11\in N_r$ and $b\bmod11\notin N_r$, contradicting (3) in every case.

| $r$ | $N_r$ | $a$ | $b$ | residues of $a,b$ |
|---:|---|---:|---:|---|
| 2 | 2,4,5,6,7,9 | 7 | 21 | 7,10 |
| 5 | 2,5,6,9 | $7\cdot337$ | $3\cdot7\cdot337$ | 5,4 |
| 7 | 2,9 | $3\cdot42463$ | $7\cdot3\cdot42463$ | 9,8 |
| 8 | 3,8 | 3 | 21 | 3,10 |

This proves the remaining exclusion in (1).

## 3. Prime powers and the even branch

For arbitrary $d$, set $C_d=\Phi_d(2)$ and write $u^*=u/23^{v_{23}(u)}$. Whenever $\chi(C_d^*)=-1$, choose one inert $p=p(d)$ of odd valuation there and put $W_d=\operatorname{lcm}(d,p)$. For $f=f_p$ the exact valuation at any index, extending [equation (2) of the original proof](Mersenne.md), is
\[
 v_p(C_d)=\mathbf1_{d=f}\,v_p(M_f)+\mathbf1_{d=fp^j\text{ for some }j\ge1}.
\]
Indeed, for $r=d/f$ integral the extra term in Möbius inversion is
$\sum_{a\mid r}\mu(r/a)v_p(a)$, which is the indicator of a positive power of $p$ by writing $v_p(a)=\sum_{j\ge1}\mathbf1_{p^j\mid a}$. If $f\nmid d$ the valuation vanishes.

For $n\in\mathcal R$ and $d\mid n$, each such $W_d$ divides $n$. In the primitive case $d=f$ the odd valuation is that of $M_d$, so $p\mid n/d$ and $W_d=dp>d^2$. In the other case $W_d=d$ automatically. As before, $\sum_d W_d^{-s}<\infty$ for $2/3<s<1$, with the sum over negative signs only. In fact, the primitive case costs at most $\sum d^{-2s}$. For each $f$ in the other case sum $(fp^j)^{-s}$ geometrically over $j\ge1$. There are at most $f$ possible primes $p$ dividing $M_f$, each of the form $1+kf$ with distinct positive $k$. Their contribution is $O_s(f^{-2s}\sum_{k\le f} k^{-s})=O_s(f^{1-3s})$.

Let $W$ be the maximum of 1 and all such $W_d$ for $d\mid n$. For every prime $\ell>\max(11,W)$ dividing $n$ and every $a\mid n/\ell$, the factors of $M_{a\ell}/M_a$ are precisely the $C_j$ with $j\mid a\ell$ but $j\nmid a$. Each such $j$ is divisible by $\ell$, even when $\ell\mid a$, so all their unit signs are positive. Therefore $s(a\ell)=s(a)$ when $11\nmid n$. Iterating shows all products of large prime factors, counted with multiplicity, have good residue. The multiset calculation in [the original proof](Mersenne.md) still gives length at most four outside residue 1.

For even $n$, take $a=1,2$ for each such prime. Its residue belongs to $G\cap 2^{-1}G=\{1,8\}$. Two copies of residue 8 already give $8^2\equiv9$, which is bad. Thus there is at most one exceptional prime, even counting multiplicity. Applying the count of [§3](Mersenne.md) with one exceptional prime in place of four gives (2), with the same summation over $W$.

## 4. Precise lower-bound scope

For a test that inspects every sign $\chi(M_d^*)$ and $\chi(C_d^*)$ for $d\mid n$ and imposes compulsory divisors whenever a sign is negative, the odd squarefree family in [§4](Mersenne.md) still passes. All its divisor signs are positive. It uses three distinct primes of residue 7, one of residue 8 and any number of primes of residue 1 modulo 11. One may omit any fixed finite list of primes from that construction. This changes the constants only. Hence the global order for that test remains sharp after adding every prime power and every other divisor index, as well as the exact exclusions (1).

For the even branch take twice an odd squarefree product with one prime of residue 8 and any number of primes of residue 1, all larger than 11. Every divisor residue then belongs to $\{1,2,5,8\}$. The lower count follows by the same harmonic product and final large-prime argument as in [§4](Mersenne.md), with one exceptional prime and $X$ replaced by $X/2$. It has order $X(\log X)^{-9/10}\log\log X$.

Neither family is asserted to satisfy the separate valuation tests at all inert primes. Positive total sign permits two distinct inert primes of odd valuation. Testing those valuations individually, even for $d=n$ alone, would give a much stronger test. The sharpness claim is confined to the sign conditions and any consequences that are automatic in the absence of negative signs.

