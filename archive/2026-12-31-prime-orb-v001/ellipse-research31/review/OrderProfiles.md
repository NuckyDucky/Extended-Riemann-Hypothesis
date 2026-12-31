# A finite classification of the prime divisors of represented exponents

31 December 2026. Written proof with an exhaustive finite step. [OrderProfiles.py](OrderProfiles.py) performs the finite step twice, and [OrderProfiles.json](OrderProfiles.json) lists every surviving ordered profile. These are necessary conditions. A surviving residue pattern does not assert the existence of primes realizing it.

Let $M_n=2^n-1$ and let $\mathcal R$ denote exponents for which one of $x^2+xy+6y^2$, $2x^2+xy+3y^2$ represents $M_n$. Assume $n\in\mathcal R$. By [the fixed obstruction at 979](MersenneAll.md), $11\nmid n$. Put $\chi(a)=(a/23)$ and $G=\{1,2,5,7,8\}\subset(\mathbb Z/11)^\times$. Write $b(a)=\mathbf1_{a\bmod11\notin G}$. Thus $\chi(M_a)=(-1)^{b(a)}$ for $a\mid n$. Call a prime $p$ active if it is inert, meaning $\chi(p)=-1$, and divides both $n$ and $M_n$. For an odd prime write $f_p=\operatorname{ord}_p(2)$.

## Conclusions

1. No prime $\equiv-1\bmod11$ divides $n$. After removing all prime factors $\equiv1\bmod11$, there are **at most five prime factors counted with multiplicity**. At most one distinct prime divisor has residue outside $G$. It can occur twice only in residue 9 and never more than twice.
2. The active primes $p_1<\cdots<p_k$ satisfy
\[
 k\le3,\quad v_{p_i}(n)=1,\quad p_i\bmod11\in\{2,5,7,8\},\qquad
 f_{p_i}p_i \mid f_{p_{i+1}}\quad(1\le i<k).
\]
3. For **every** $d\mid n$ at most one inert prime has odd valuation in $M_d$. There is one precisely when $d\bmod11\notin G$. Thus for a divisor of a represented exponent, $d\in\mathcal R$ if and only if $d\bmod11\in G$. In particular any $d$ with $11\nmid d$ and $\chi(M_d)=1$ but $d\notin\mathcal R$ rules out every multiple of $d$.
4. If $n$ is even, deleting all prime powers in residue 1 (that is, with base prime $\equiv1\bmod11$) leaves one of $2,2q,2qr$. In the second case $q\equiv8\bmod11$. In the third $q<r$, $q\equiv7\bmod11$, $r\equiv8\bmod11$, $r$ is active, and $f_r=2q$. Here $q,r$ are odd primes.
5. The number of $n\in\mathcal R$ up to $X$ with at least one active prime is $O(X(\log X)^{-9/10}\log\log X)$. Restricting to even $n$ with an active prime improves the bound to $O(X(\log X)^{-9/10})$.

The implication from even inert valuations to representation in conclusion 3 uses the [mass identity](../mass/Mass31.lean). Its positive integer coefficient is $(A+2B)/2$ for the two representation counts. By multiplicativity and the prime-power formula $\sum_{j=0}^e\chi(p)^j$, it is positive exactly when every inert valuation is even. The other implications need only the elementary even-valuation obstruction.

## 1. Exact change on removing a prime power

Write $T=n\bmod11\in G$. For $d\mid n$ the parity of $b(d)$ satisfies
\[
 b(d)\equiv\sum_{\substack{p\ {\rm active}\\ f_p\mid d}}v_p(n/d)\pmod2.
 \tag{1}
\]
Indeed any inert $p\mid M_d$ divides $M_n$ and has $v_p(M_n)$ even. The order formula gives $v_p(M_d)\equiv v_p(n/d)\pmod2$. Only primes dividing $n$ can contribute.

For a prime $p^e\parallel n$, take any $D\mid n$ supported on primes strictly smaller than $p$ and $1\le j\le e$. Then
\[
 b(T/(Dp^j))\oplus b(T/D)
  =(j\bmod2)\,\mathbf1_{p\ {\rm active}}\,\mathbf1_{f_p\mid n/D}.
 \tag{2}
\]
Here division in the arguments of $b$ means multiplication by the inverse modulo 11, and $\oplus$ denotes addition modulo 2. For an inactive prime the last indicator is omitted and the expression on the right is zero. To prove (2), compare (1) at $d=n/(Dp^j)$ and $n/D$. Larger primes have removal exponent zero. For every smaller prime $q$ the order $f_q$ divides $q-1$, so removing $p$ cannot change the condition involving $f_q$. For $p$ itself the order is prime to $p$, giving exactly the displayed term.

Taking $D=1,j=1$ determines whether $p$ is active from $b(T/p)$. For $p\equiv1$ it is inactive. Such a prime cannot divide the order of any active prime $q$, since then $p<q$ and removing the entire $p$-part as $D$ in (2) for $q$ would give zero on the right and one on the left. For $p\equiv-1$, the relation $b(-a)=1-b(a)$ gives one on the left for all $D$ at $j=1$. This would require $p$ active and $f_p\mid n/D$ even after removing every smaller prime. That is impossible since $f_p>1$ divides $p-1$. This proves the exclusion without a computation.

## 2. Finite enumeration, including repeated powers

List the remaining distinct primes in increasing order as $p_1,\ldots,p_m$ with residues $r_i\in\{2,\ldots,9\}$ and exponents $e_i$. In this section the list includes inactive primes. For each active prime its order divides $n$, uses only earlier primes and excludes all primes of residue 1 by §1. Write its order as $\prod_{i<k}p_i^{F_i}$ for the current index $k$. This nonzero vector $F$ satisfies $0\le F_i\le e_i$. Inactive primes receive the symbol null.

Fix the final $T$ among the five good residues, independently of the partial product. At a proposed next prime of residue $r$ consider all vectors $v=(v_i)_{i<k}$ with $0\le v_i\le e_i$ and compute $t(v)=T/\prod r_i^{v_i}\bmod11$. Put
\[
 B_j=\{v:b(t(v)/r^j)\ne b(t(v))\}.
\]
By (2), for an inactive prime all $B_j$ must be empty. For an active prime $B_1$ must be a nonempty proper box
\[
 B_1=\prod_{i<k}\{0,\ldots,e_i-F_i\}.
\]
The coordinate maxima recover the only possible $F$. For either case, even $j$ give the empty set and odd $j$ give $B_1$ up to the full exponent. These conditions depend only on the prefix and $T$. They can therefore be tested before choosing any later primes. A last exponent truncated at any smaller positive value also passes the same tests up to that value.

The first enumeration extends every prefix by all eight residues and all exponents up to total multiplicity six. The second tries every possible order vector directly, treating the zero vector as inactive and checking (2) on each predecessor divisor. Both start separately at each $T\in G$. Their counts agree.

| Total multiplicity | Surviving prefixes with prescribed $T$ | Completed with $\prod r_i^{e_i}=T\bmod11$ |
|---:|---:|---:|
| 0 | 5 | 1 |
| 1 | 20 | 4 |
| 2 | 88 | 17 |
| 3 | 180 | 41 |
| 4 | 114 | 23 |
| 5 | 24 | 9 |
| 6 | 0 | 0 |

A longer actual list would have a passing prefix of multiplicity six, truncating its last exponent as needed. This proves the global five-factor bound. The two enumerations agree on all 95 completed ordered profiles, including their proposed order vectors. The checker verifies (1) again at every divisor of every completed profile. Each record in the output gives the residue, exponent and order vector of each prime in increasing order.

There are 42 profiles without active primes, 46 with one, six with two and one with three. All active primes have exponent one and good nonidentity residue. For consecutive active primes, the earlier order vector extended by a 1 at the earlier prime and by zeros at intervening primes is coordinatewise bounded by the later order vector. This is exactly the asserted divisibility chain. The script checks this and the distinct bad-prime restriction on all 95 profiles.

Of the nine profiles of total multiplicity five, eight consist of residue 7 with total multiplicity four, followed by one active prime of residue 8 whose order equals the entire preceding product. These eight possibilities correspond to the ordered compositions of four. The other profile is $q^4p$ after removing residue 1, with $q<p$, $q\equiv8$, $p\equiv2$, and $f_p=q^2$. The even cases in conclusion 4 come from the three profiles beginning in residue 2 at exponent one, since $4\nmid n$ and the smallest prime must then be 2.

## 3. Divisor criterion and examples

For $d\mid n$, any inert prime of odd valuation in $M_d$ must be active. By the exponent-one condition and (1) its order divides $d$ but the prime itself does not. There cannot be two such primes. The earlier one would divide the order of the later one by the chain and hence divide $d$. This proves conclusion 3.

For instance $17\mid n$ would force the inert prime 131071 of residue 6 into the active set. Similarly $31\mid n$ would force the inert prime 2147483647 of residue 1. Both are impossible. The two inert primes 1103 and 2089 occur to odd valuation in $M_{29}$, so $29\mid n$ is impossible as well. The checker verifies all four certificates by trial division and modular exponentiation modulo the prime and its square.

## 4. Counting the part with an active prime

Among the 53 profiles with active primes, 41 admit an active $p$ such that $p f_p$ contains all the distinct base primes of nonidentity residue. In the remaining 12 there is a choice omitting only one distinct such prime. This is a count of prime supports. The exponents in $p f_p$ may be smaller than in $n$. For each $p$ selected this way let $W$ contain the full powers from $n$ of every prime dividing $p f_p$. There are at most $5^5$ choices per $p f_p$ since the total multiplicity is at most five.

For $2/3<s<1$, the sum of $W^{-s}$ over these possible charges converges. Indeed each fixed $f$ gives at most $f$ primes of order $f$ since they divide $2^f-1$. They are $1+kf$ with distinct positive $k$. Thus
\[
 \sum_p (pf_p)^{-s}
 \le\sum_{f\ge2} f^{-2s}\sum_{k\le f} k^{-s}<\infty.
\]
Only odd primes are intended. For $W\le\sqrt X$, count $n/W$ by the elementary argument in [§3 of the density note](Mersenne.md) allowing every prime in residue 1 and at most one extra distinct prime. This gives $O((X/W)(\log X)^{-9/10}\log\log X)$. Summing over $W$ preserves the bound. The trivial sum for $W>\sqrt X$ is $O_s(X^{(1+s)/2})$. In the even active case, the sole profile has $p f_p=2qr$, so the remaining integer has only primes in residue 1 and the extra $\log\log X$ disappears.

These bounds isolate the role of inert primes dividing both $n$ and $M_n$. No lower estimate for the represented exponents follows from the count of admissible profiles.

