# An exact sparse inverse using only the even factorial rows

**Written theorem.** For a fixed set of prime marks in a multiplicative interval of ratio \(Y\), a signed combination of \(O(Y)\) original rows gives the exact total. The last factorial endpoint is at most one above the interval. A single list of row numbers and integer coefficients works for every assignment of the marks, including real, complex, signed and vector marks. No change of the selector, prime set or individual weights is involved. For intervals extending past the first prime square, [a second inversion](#prime-marks-through-arbitrary-endpoints) removes all repeated powers. The [application to the actual Gaussian test](SparseTest.md) keeps its one common selector. The [integer checks](OddInverse.py) and log are separate from the proof.

## Statement in the general cylinder

Let \(L\ge3\) be odd and \(U\ge L\) an integer. For marks \(x_d\) in any abelian group, supported on odd \(d\ge L\), write
\[
 E(n)=\sum_d (\lfloor 2n/d\rfloor\bmod2)x_d,\qquad
 S(U)=\sum_{d\le U} x_d .
\]
Only finitely many terms enter each reading. This is [LiuParity.track](../../../../liu-cylinder/LiuParity.lean#L23) at even inputs. Set
\[
 K=\lfloor U/L\rfloor,\quad R=\lfloor(U-1)/(L-1)\rfloor,\quad
 b(2^j u)=\mu(u)\max(1,2^{j-1})\quad(u\ {\rm odd}),\quad B(t)=\sum_{k\le t}|b(k)|.
\]
Here \(\mu\) is Möbius's function. There are explicitly computable integers \(w_n\), for \(\lceil L/2\rceil\le n\le\lceil U/2\rceil\), with
\[
 S(U)=\sum_n w_n E(n),\qquad
 \#\{n:w_n\ne0\}\le 2R-\lceil R/2\rceil,\qquad
 \sum_n |w_n|\le B(R)\le R(1+\tfrac12\lfloor\log_2 R\rfloor).
\]
For \(4U<L^2\), at least \(K/4\) rows are necessary and \(\sum|w_n|\ge B(K)\ge K/4+K\lfloor\log_2 K\rfloor/16\) for this general odd support. The coefficients are unique in the specified range. In particular \(K\ge3\) then forces a negative coefficient. Bounded per-row errors cost exactly \(\sum |w_n|\) times their bound in the unrestricted real minimax problem. The lower bounds concern all odd indices. Restricting the marks to primes can make fewer rows suffice.

For prime marks and \(U<L^2\), each \(2n\le U+1\) is even and strictly below \(p^2\) for all supported primes. Thus \(E(n)=\sum_p x_p v_p\binom{2n}{n}\) by [carry_eq](../../../../liu-cylinder/LiuAveragePhase.lean#L107). The [original decoded row](../../../../liu-cylinder/LiuAverageRows.lean#L247) realizes these observations at [any nonzero phase height](../../../../liu-cylinder/LiuAveragePhase.lean#L84). The same argument handles any earlier prefix of these fixed marks simply by using the earlier endpoint. One may also include all powers \(p^a\) of each odd prime \(p\) with mark \(x_p\), using the factorial valuation formula without the restriction \(U<L^2\). In that case the result counts each power through \(U\).

## The inverse

Define \(h_r=\sum_{d\mid r} x_d\), \(F(m)=\sum_{1\le r\le m}h_r\) and \(A(m)=\sum_{1\le r\le m,\ r\ {\rm odd}}h_r\). Odd support implies \(h_{2r}=h_r\). Counting multiples gives \(F(m)=\sum_d\lfloor m/d\rfloor x_d\) and \(E(n)=F(2n)-2F(n)\), exactly [recut](../../../../liu-cylinder/LiuParity.lean#L29). Consequently, for \(M=\lceil m/2\rceil\),
\[
 A(m)=A(2M)=F(2M)-F(M)=E(M)+F(M),\qquad
 F(m)=E(M)+F(M)+F(\lfloor m/2\rfloor).
\]
The second formula is used only for \(m\ge L\), and smaller arguments of \(F\) vanish. It replaces every missing odd endpoint by a balanced split. Finally,
\[
 S(U)=\sum_{\substack{1\le u\le K\\u\ {\rm odd}}}\mu(u) A(\lfloor U/u\rfloor).
\]
Indeed the coefficient of \(x_d\) on the right is \(\sum_{a\ {\rm odd},\ a\le U/d}\sum_{u\mid a}\mu(u)\), which equals \(1\) precisely for \(d\le U\). This proves the inverse with no real division in the group of marks.

Rounding an odd endpoint down in an all-index inverse can spoil the answer even at a dyadic upper endpoint. For \(L=5,U=16,x_5=1\) and other marks zero, the naive expression \(\sum_{k\le3} b(k)E(\lfloor16/(2k)\rfloor)\) is \(1+1-0=2\). The correct expression is \(E(8)+E(4)-E(3)=1\). Taking \(A(m)=E(M)+F(M)\) before inverting avoids this loss.

## Explicit rows and cost

For each odd \(u\le K\) put \(m=\lfloor U/u\rfloor,\ M=\lceil m/2\rceil\). Add \(\mu(u)E(M)\). For every \(s=1,2,4,\ldots\) satisfying \(M>s(L-1)\), let \(M=sq+r\) with \(0\le r<s\) and add
\[
 \mu(u)\left[(s-r)E(\lceil q/2\rceil)+rE(\lceil(q+1)/2\rceil)\right],
\]
omitting each term whose argument **before** halving is below \(L\). At depth \(\log_2s\) in the expansion of \(F(M)\), the balanced split gives \(s-r\) arguments \(q\) and \(r\) arguments \(q+1\). This follows inductively since the two child sizes differ by at most one across the whole level and sum to \(M\). One can keep splitting zero subtrees formally. They contribute no reading. No later level contributes once \(M\le s(L-1)\).

Index the first row by \(k=u\) and each subsequent level by \(k=2su\). The level condition implies \(m\ge 2s(L-1)+1\), so \(k\le R\). Each odd \(k\) contributes at most one row and each even \(k\) at most two adjacent rows. Their absolute coefficients before combining sum to at most \(|b(k)|\). Summing gives both upper bounds, since level \(j\ge1\) in \(B(R)\) costs at most \(2^{j-1}\lfloor R/2^j\rfloor\).

For \(k\le K\), every argument at the level is at least \(L\), so the contribution is exactly \(|b(k)|\) in absolute weight. Different \(k\) do not overlap when \(4U<L^2\). In fact every argument \(a\) before the final halving satisfies \(|a-U/k|\le1\). For even \(k=2su\), \(M/s\) differs from \(U/k\) by at most \(1/(2s)\), and rounding \(M/s\) costs at most \(1-1/s\). For odd \(k\) the assertion follows from \(a=\lfloor U/k\rfloor\). When \(R>1\), the spacing of the centers is at least \(U/(R(R-1))>(L-1)/(R-1)>4\), using \(R-1\le(U-L)/(L-1)<(L-1)/4\). Thus even the final ceiling after division by two cannot merge rows from distinct \(k\).

At least \(N/4\) integers through \(N\) are odd and squarefree. At least \(N/2\) are odd, and the loss is at most \(N\sum_{j\ge1}(2j+1)^{-2}<N/4\) by comparison with \(1/(4j(j+1))\). Apply this at \(N=K\) for the row lower bound and at \(N=\lfloor K/2^j\rfloor\) for each level of \(B(K)\). Since \(\lfloor K/2^j\rfloor\ge K/2^{j+1}\) for the included levels, each positive level costs at least \(K/16\). The level \(k=3\), when present, contributes a negative coefficient.

### Leading noise constant

In the range \(4U<L^2\) and \(K\to\infty\), the precise order of the absolute weight is
\[
 \sum|w_n|=\frac{K\log_2 K}{4}\prod_{p\ {\rm odd\ prime}}(1-p^{-2})+O(K).
\]
To see this, the number of odd squarefree integers through \(X\ge1\) is
\[
 \sum_{\substack{r\le\sqrt X\\r\ {\rm odd}}}\mu(r)
   \#\{b\le X/r^2:b\ {\rm odd}\}
 =\frac X2\prod_{p\ {\rm odd\ prime}}(1-p^{-2})+O(\sqrt X)
\]
by square-divisor inclusion and exclusion, absolute convergence and the integral bound on the tail of the reciprocal squares. The \(j\)-th level of \(B(K)\), \(j\ge1\), multiplies this estimate at \(X=K/2^j\) by \(2^{j-1}\). Each level has the same main term and their errors sum to \(O(K)\) by a geometric series. The odd level adds \(O(K)\). As \(U/(L(L-1))<1\) here, \(R-K\in\{0,1\}\) and \(B(R)-B(K)\le R\), proving the formula.

## Prime marks through arbitrary endpoints

For **unmodified** central binomial valuations on odd primes \(p\ge L\), let \(S_*(V)\) be the total produced by the odd-index inverse through \(V\), using exactly the same given marks at every call. The factorial formula
\[
 v_p\binom{2n}{n}=\sum_{a\ge1}\big(\lfloor2n/p^a\rfloor\bmod 2\big)
\]
follows by counting multiples in the numerator and denominator. Thus \(S_*(V)=\sum_{p^a\le V}x_p\), even if many powers contribute. Applying Möbius inversion in the **exponent** gives
\[
 \sum_{L\le p\le U}x_p
 =\sum_{1\le m\le\log_L U}\mu(m)\, S_*(\lfloor U^{1/m}\rfloor).
\]
Indeed, for each \(p^b\le U\) the sum of coefficients over \(am=b\) is one for \(b=1\) and zero otherwise. The integer roots are exact cutoffs.

Write \(Y=U/L\). The first call costs \(O(Y)\) rows. Each later call has ratio \(\le\sqrt U/L\le\sqrt Y\), and there are at most \(\log_L Y\le\log_3 Y\) later calls. Hence the total is \(O(Y)\) rows and \(O(Y\log(2Y))\) absolute weight, using no factorial endpoint above \(U+1\). This extension assumes access to the full valuations. If a selector is applied by gcd with a squarefree integer, it can clip higher powers. The Gaussian application stays strictly below every square.

## Necessity in the odd-index model

As \(n\) runs over the allowed range, the largest odd input \(2n-1\) enters \(E(n)\) with coefficient one. Hence the rows are triangular coordinates for the whole vector of odd marks in \([L,U]\). Every real vector of readings occurs. This proves uniqueness and implies that an exact deterministic algorithm, even with adaptive queries, must read every nonzero coordinate of the inverse on each input. A missed reading can be changed freely without affecting the answers it received.

With adversarial errors of size at most \(\epsilon\), consider true row vectors \(\pm\epsilon\,\mathrm{sgn}(w_n)\), both reported as zero. Their totals differ by \(2\epsilon\sum|w_n|\), which proves the minimax claim by the matching triangle inequality. These arguments use neither positivity of the marks nor an individual height bound.

Exact checks compare the sparse formula against a dense triangular solve for every odd \(L\ge3,\ L\le U\le256\). For \(31\le p\le209\) the formula is \(E(105)+E(53)-E(35)+E(27)+E(26)-E(21)-E(18)\). Direct divisibility counts in the actual binomial coefficients gave one for each of the 36 primes. The second inversion passed 15,776 prime and endpoint checks using actual binomial coefficients for \(L=3\) and all \(3\le U\le384\).
