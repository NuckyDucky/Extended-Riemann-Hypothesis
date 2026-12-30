# How many choices of separator are necessary?

This is a written theorem for a specified random model. It counts **choices**. The cost of finding a mark or storing the list of choices is a separate question.

Write \(n=2^w\) and \(1\le r\le n\). Draw the \(r\) squares independently. In each square use the saturated balanced split, in either orientation, with independent uniform entries in \(\{-1,0,1\}\). A menu is fixed before the draw. Afterward one can choose any one member of it, but no new coefficients. Success means exact zero against all \(r\) columns and nonzero against \(X=[a=c][b=d]\).

For all sufficiently large \(n\), let \(M\) denote the minimum menu size for success probability at least \(1/2\). The same estimate holds for any fixed success probability strictly between zero and one, changing constants. Then

\[
  (c n\sqrt r)^r\ \le M\le\ (C n\sqrt r)^r.
\]

The lower bound allows arbitrary real marks. One upper bound uses ternary marks on at most \(6r\) coordinates, all on the support of \(X\). A different construction below guarantees exactly **one** signal coordinate and substantially smaller support. Thus the number of bits needed to select one of the marks is

\[
 r\left(w+\tfrac12\log_2 r+O(1)\right).
\]

In particular, along \(r=2^{\lfloor w/D\rfloor}\) for fixed positive \(D\), the ratio to \(rw\) tends to \(1+1/(2D)\). The logarithm of the number of marks is itself exponential in \(w\). Individual integer coefficients have height one.

## The lower bound

By [the Fourier calculation](Atoms.md), for every mark of support size \(h>0\) the chance of zero on one column is at most \(C/(n\sqrt h)\). First exclude tiny supports uniformly. Let \(m=\lfloor r/8\rfloor\). When \(m>0\), on a specified set of \(m\) coordinates, failure of full row rank means that some \(m-1\) of the restricted columns span every other restricted column. Condition on them. Fix any nonzero normal in these coordinates. The other columns are independent and each obeys this normal with probability at most \(C/n\). The chance of some nonzero annihilator supported on at most \(m\) cells is at most

\[
 {n^4\choose m}{r\choose m-1}(C/n)^{r-m+1}
 \le (C_1)^r n^{5m-r-1}.
\]

This tends uniformly to zero. If \(m=0\) there are no such nonzero marks. A fixed mark on more than \(m\) cells succeeds on the whole list with probability at most \((C\sqrt{8}/(n\sqrt r))^r\). Take a union bound over the menu, adding the tiny-support exception only once. No assumption of independence between menu entries occurs.

## Two quite different menus

The [construction with signs](review/Menus.md) uses only signal coordinates. When all physical inputs on the first and second site may independently change sign, changing the two families of signs in the tests as well preserves the law. Inside every dense product of row and column labels, simultaneous nulls occur frequently by comparing the readings on two signed sparse subsets. Entropy on a putative large exceptional set of sign patterns supplies enough nearly unbiased signs on one such product to force a nonzero signal. This gives exponentially small exceptional probability in \(n\), with \(O(w)\) additional bits if \(r<w\). The construction also works at unbalanced saturated splits. The proof of its energy estimate uses conditioning on three faces and a trace bound on quadratic forms in the fourth.

Here is another proof using **only permutations**. It also gives stronger control on support and the exact value of the nonzero reading.

### An arbitrary list, before relabeling

Let \(W\) be any integer matrix with \(r\) rows on \(N=n^4\) coordinates \((a,b,c,d)\), and assume
\(\|W\|_F^2\le A r n^6\) with \(A\ge1\) fixed. Write
\[
 \alpha=\log_n r,\qquad
 \gamma=\frac{1+\alpha/2}{4-\alpha},\qquad
 k=\left\lceil(\gamma+\epsilon)r\right\rceil
 \quad(0<\epsilon<1/10).
\]
In particular \(1/4\le\gamma\le1/2\), and \(1\le k\le r\).
Draw independent uniform \(k\)-subsets \(x,y\) of the \(N\) cells, identified with their indicators. Call a subset a matching if it never repeats a pair \((a,c)\) or a pair \((b,d)\).

For any \(B\) of size at least \(N/2\), the probability of a pair with
\[
  x,y\subset B,\quad x,y\text{ each matchings},\quad Wx=Wy,\quad x\ne y
\]
is at least \(\mu=(c_A/(n\sqrt r))^r\) for all sufficiently large \(n\). To see this, first condition both sets to lie in \(B\), which costs a factor at most \(3^{2k}\). For \(x\) uniform there, the chance of a matching is at least an absolute positive constant \(p_0\). At step \(i+1\) the forbidden pairs have removed at most \(2i n^2\) cells. The product of the remaining fractions is bounded below by \(\exp(-Ck^2/n^2)\).

Let \(b=|B|\) and let \(\bar W\) be the mean column on \(B\), with \(W_i\) denoting one column. Direct expansion of the second moment for sampling without replacement gives
\[
 \mathbb E\|Wx-k\bar W\|_2^2
 =\frac{k(b-k)}{b(b-1)}\sum_{i\in B}\|W_i-\bar W\|_2^2
 \le 2Akr n^2.
\]
Thus the event of a matching with image in a ball around this center of radius \(C_A n\sqrt{kr}\) has probability at least \(p_0/2\). That ball contains at most
\(U=(C'_A n\sqrt k)^r\) lattice points. For example, dominate the ball indicator at \(z\) by \(e^r\exp(-\|z-k\bar W\|_2^2/(C_A^2 n^2 k))\) and sum by products, comparing each one-dimensional sum to the Gaussian integral plus two terms. The collision probability for the two good subsets is at least \(p_0^2/(4U)\) by Cauchy–Schwarz.

The chance of \(x=y\) given both in \(B\) is at most \((2k/N)^k\). This is negligible because \(k(4-\alpha)\ge r(1+\alpha/2+3\epsilon)\), while \(\log_n U\le r(1+\alpha/2+O_A(1/w))\). This proves the claim. In fact one may take \(\epsilon=K_A/w\) for a sufficiently large fixed constant, by comparing the same two estimates with \(p_0^2/(8U)\).

Let \(E_j\) be the event that both sets are matchings, \(Wx=Wy\), and \(x_j\ne y_j\). Call \(j\) active if \(\Pr(E_j)\ge\mu/(2N)\). At least half of the coordinates are active. Otherwise take \(B\) to be the inactive coordinates in the preceding argument and sum their upper estimates. This use of **all dense subfamilies** prevents the collisions from concentrating on a small part of the array.

### Finding a unique hit

Take independent uniform permutations \(\sigma,\tau\) of the \(n\) letters, and put
\(S=\{(a,b,\sigma a,\tau b): a,b\in[n]\}\). Every cell belongs to \(S\) with probability \(1/n^2\). The number \(H\) of active cells hit has mean at least \(n^2/2\) and variance \(O(n^3)\). Indeed \(H\) is a sum of \(n^2\) indicators indexed by \(a,b\). Only \(O(n^3)\) ordered pairs share an input. For any remaining pair, sampling images without replacement increases the joint probability over the product by at most a factor \((n/(n-1))^2\). Consequently \(H\ge n^2/3\) except with probability \(O(1/n)\).

Fix \(j\) active. For any pair contributing to \(E_j\), conditional on \(j\in S\), the chance that the support of \(x-y\) hits \(S\) a second time is at most
\[
  \frac{2}{n-1}+\frac{2k}{(n-1)^2}=O(1/n).
\]
Indeed at most two other cells can share one of the ordered pairs with \(j\), since each subset is a matching. For any other cell, each remaining permutation constraint is either impossible or has conditional probability \(1/(n-1)\).

Average this estimate over the pairs in \(E_j\). Given that \(j\) is hit, the chance that more than half its mass is lost to a second hit is \(O(1/n)\). The expected number of active hits losing that much mass is \(O(n)\). Hence, except with probability \(O(1/n)\), at least \(n^2/4\) active hits each retain mass \(\mu/(4N)\) or more. The retained events for distinct \(j\)'s are disjoint, so the probability over the two sampled sets of a collision with **exactly one hit** in the difference is at least \(\mu/(16n^2)\).

### A single distribution on marks

In the original coordinates sample the two uniform sets conditional on \(\mathop{\mathrm{supp}}\nolimits(x-y)\) meeting the standard target in exactly one cell. The event has positive probability and probability at most \(2k/n^2\) by a union bound. Its definition uses only \(n,r,k\) and the target. Negate the mark if needed to make its target reading \(+1\). The preceding estimate says that after uniform relabeling of sites three and four, except on an \(O(1/n)\) fraction of relabelings, this one distribution produces a separator with probability at least \(\mu/(32k)\). This follows by transporting the uniform sets through the relabeling, including their conditioning event.

If the original list law is invariant under these relabelings and its energy bound fails with probability \(\eta\), drawing \(M\) independent such marks and averaging fixes one deterministic menu with failure probability at most
\[
  \eta+O(1/n)+\exp(-M\mu/(32k)).
\]
Taking \(M=(C_A n\sqrt r)^r\), rounded up and with the constant enlarged as needed, proves the upper bound. For the model at the start the energy estimate follows from the [strong tail proof](review/Menus.md), or simply from the second moment and Markov's inequality with \(A\) large.

### The support scale

Among ternary marks with \(h\) cells there are at most \((2eN/h)^h\) choices. The Fourier atom bound shows that with probability tending to one there is no successful ternary mark of support below
\[
 \frac{r(w+\tfrac12\log_2 r)}{4w-\log_2r}-O(r/w).
\]
Indeed the tiny-support argument already covers \(h\le r/8\), and otherwise \(\log_2 h=\log_2 r+O(1)\) in the range of interest. Apply the atom bound to each mark, with a union over \(h\). In particular the expression gives the leading scale as \(r\to\infty\). The permutation construction comes within a factor two while using far less distributional information. For \(r\) fixed one must keep integer rounding and the presence of the signal in mind.

All distributional statements here leave the original quantifier over **every** legal signed list to be supplied separately.
