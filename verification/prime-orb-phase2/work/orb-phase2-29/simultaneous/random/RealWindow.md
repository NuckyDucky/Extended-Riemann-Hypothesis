# The critical integer window for real support

We work in the independent uniform ternary balanced saturated model of [Normal](../../Normal.md). This is a written theorem about random signed lists. The concentration of the minimum among arbitrary real marks is stronger here than a first-order support comparison. The input estimates used below are the [global Fourier bound](../../Atoms.md), the [inverse estimate](../../SharpAtoms.md), and the regular-support interpolation and counting arguments in [SharpSupport](SharpSupport.md).

Let \(n=2^w\), \(r\to\infty\), \(r\le n\) and \(\sigma=4/9\). The two alternating bond dimensions on each square multiply to \(n\) and their ratio is at most two. Any orientations may be prescribed, separately for each of the \(r\) independent squares. A mark is successful if it has zero inner product with every square and nonzero inner product with the fixed target \([a=c][b=d]\). Support is the number of nonzero coefficients. Mark directions identify nonzero scalar multiples.

Put
\[
 B=1+\tfrac12\log_n r,\quad \gamma=\frac{B}{4-\log_n r},
 \qquad
 A_{s,r}=\sum_{v\in(\mathbb Z\setminus\{0\})^s}\|v\|_2^{-r},
 \qquad
 \Lambda_s=\frac{n^{4s-2} A_{s,r}}{2(s-1)!\,(\sigma n\sqrt{2\pi})^r} .
 \tag{1}
\]
The sum defining \(A_{s,r}\) converges for \(s<r\). Fix a sufficiently small absolute \(c_*>0\) and take
\[
 r/8\le s\le(\gamma+c_*)r .
 \tag{2}
\]
Precisely, take \(0<c_*\le0.01\) strictly below the constant supplied by the refinement of [SharpAtoms](../../SharpAtoms.md) for exponent \(b_0=1/10\). One can take \(c_*=1/2000\) with the constants there. The range includes all sizes with a nontrivial transition, as quantified below.

**Theorem.** Let \(N_s\) count successful real directions of support exactly \(s\), allowing infinity. Let \(S\) be the smallest support of a successful real mark, with infinity allowed.

1. If \(\Lambda_s\to0\) then \(\Pr(S\le s)\to0\).
2. If \(\Lambda_s\to\infty\) then \(N_s/\Lambda_s\to1\) in probability. A subfamily with a single signal cell, primitive integer coefficients bounded by \(\lceil\log s\rceil\), and at most \(\lceil\log s\rceil\) cells on any physical slice, already has this concentration.
3. If \(\Lambda_s\to\lambda\) with \(0<\lambda<\infty\), then \(N_s\) converges in distribution to \(\mathop{\mathrm{Poisson}}\nolimits(\lambda)\). The limiting probabilities of \(S=s\) and \(S=s+1\) are \(1-e^{-\lambda}\) and \(e^{-\lambda}\), respectively.

Here and below unmarked logarithms are natural. All claims allow the support size to grow with the list length. No expectation bound is asserted for \(N_s\) itself. The all-zero list, for instance, has positive probability for each finite size and can make \(N_s\) infinite. Expectations will concern finite families obtained by truncation. The argument also shows that at a critical size, with probability tending to one every successful direction of that size has a representative in the bounded subfamily in part 2.

## 1. Discarding very small atoms

For an integer vector \(f\) on a fixed support write \(P(f)\) for the largest zero probability on a single square over the allowed orientations. Call it retained if
\[
 P(f)\ge n^{-B-b_0},\qquad b_0=1/10.
\]
By [SharpAtoms](../../SharpAtoms.md), with probability tending to one there is no integer null at any size up to \((\gamma+c_*)r\) violating this condition. The conclusion is simultaneous over supports and heights, and does not even require a nonzero target value. The proof there only uses the coarse distributional estimate and the short-relations argument. The [tiny-support bound](../../Menu.md) excludes nonzero nulls of sizes below \(r/8\) with probability tending to one.

A nonempty family of real successes on a specified support contains a rational one. Indeed the restricted kernel is a rational space, and avoiding zero coordinates and zero target means avoiding finitely many proper rational hyperplanes. A one-dimensional such kernel gives exactly one direction represented by a primitive integer vector up to sign. If its dimension is at least two there are infinitely many rational directions avoiding the hyperplanes, hence primitive vectors of unbounded norm. The following estimate shows there are only finitely many retained primitive vectors on each support. Thus, except on the exceptional event just excluded, counting successful real directions is the same as counting retained successful primitive integer vectors up to sign.

## 2. All important phases lie near the origin

Let \(f\) be primitive and retained, and write \(m=\|f\|_2^2\). Put \(D_f(t)^2=\sum_i\|f_i t\|_{\mathbb R/\mathbb Z}^2\). Take \(\Delta=C_0\sqrt{\log n}/n\) with \(C_0\) large enough that the modulus of the characteristic function off \(T=\{t:D_f(t)\le\Delta\}\) is bounded by \(n^{-12}\). This is uniform over both orientations by [Atoms](../../Atoms.md). Fourier inversion gives \(|T|\ge n^{-B-b_0}/2\).

For two nonzero coefficients write their absolute ratio in lowest terms as \(p/q\), \(p\ge q\), after exchanging them if necessary. The two corresponding circle conditions have simultaneous measure at most
\[
 2\Delta(4\Delta+1/p).
\]
In fact one may remove their common divisor by Haar measure preservation. Then \(\|pt\|\le\Delta\) puts \(t\) in \(p\) intervals of length \(2\Delta/p\) about \(j/p\). To have \(\|qt\|\le\Delta\) there requires \(\|qj/p\|\le2\Delta\), possible for at most \(4p\Delta+1\) centers. Since \(B+b_0\le1.6\), comparison with \(|T|\) shows
\[
 p,q\le C n^{B+b_0}\Delta,\qquad (p+q)\Delta=o(1).
\]
For any \(t\in T\) all nearest integers \(l_i\) to \(tf_i\) therefore have exactly the same signed ratios as the coefficients whenever these integers are nonzero. More precisely \((f_j l_i-f_i l_j)/\gcd(|f_i|,|f_j|)\) is an integer of modulus at most \((p+q)\Delta<1\) for every pair. Hence \(l_i=k f_i\) for a common \(k\), an integer by primitivity. It follows that
\[
 T=\{t:\|t\|\le\Delta/\sqrt m\},\qquad
 \sqrt m\le4\Delta n^{B+b_0}.
 \tag{3}
\]
The reverse inclusion follows by direct substitution. In particular there is a deterministic norm bound for retained primitive vectors.

Write \(p_m=(\sigma n\sqrt{2\pi m})^{-1}\). On \(T\) make the substitution \(u=2\pi\sigma n\sqrt m\,t\) using the representative nearest to zero. The resulting interval has radius \(C_1\sqrt{\log n}\). The uniform rate (1) in [SharpSupport](SharpSupport.md) approximates the normalized characteristic function by \(e^{-u^2/2}\) with error \(C u^4/a\), where \(a\ge\sqrt{n/2}\) is the smaller bond dimension. Outside \(T\) the error \(n^{-12}\) has relative size \(O(n^{-10})\) by (3). Uniformly in retained primitive \(f\) we get
\[
 P(f)\le p_m(1+O(\delta_n)),\qquad
 \delta_n=(\log n)^{5/2}/\sqrt n=o(s^{-1/4}).
 \tag{4}
\]
This upper estimate alone generally loses a growing subexponential factor after \(r\) powers. For that reason we refine it below.

## 3. The coefficient law in the count

The following estimates are uniform for (2), even for the slightly enlarged interval \(0.12\le s/r\le0.52\). With \(Z(t)=\sum_{j\in\mathbb Z\setminus\{0\}} e^{-t j^2}\),
\[
 A_{s,r}=\frac1{\Gamma(r/2)}
 \int_0^\infty t^{r/2-1}Z(t)^s\,dt .
 \tag{5}
\]
Indeed integrate each positive term separately. For \(0<t\le1\) we have \(Z(t)\le\sqrt{\pi/t}\) by integral comparison, and \(Z(t)\le C e^{-t}\) for \(t\ge1\). These bounds prove convergence. The probability law on coefficient vectors proportional to \(m^{-r/2}\) is obtained by drawing \(t\) with density proportional to the integrand, then drawing the \(s\) entries independently from
\[
 \pi_t(j)=e^{-t j^2}/Z(t),\qquad j\ne0 .
\]
To normalize the sign at the first coordinate take its absolute value. All assertions about magnitudes are unchanged.

Except with probability \(O(e^{-c s})\), \(t\) lies in a fixed compact interval \([t_0,t_1]\subset(0,\infty)\). Indeed the integrand with respect to \(dt/t\) is \(\exp(s(\kappa\log t+\log Z(t)))\) with \(\kappa=r/(2s)\) bounded and uniformly larger than \(1/2\). On \([1,2]\) the exponent per coordinate is bounded below by \(\log 2-2\). For \(t\le t_0\) it is at most \(\tfrac12\log\pi+(\kappa-1/2)\log t\), and for \(t\ge t_1\) at most \(-t/2\) when \(t_1\) is large. Integrating these gives the claimed exponential bound. Also,
\[
 \log A_{s,r}=-(r/2)\log s+O(r),\qquad A_{s-1,r}/A_{s,r}\asymp1.
 \tag{6}
\]
The first follows from Stirling and the same integral bounds. For the second truncate both integrals to the same compact interval, where the integrands have ratio \(1/Z(t)\) bounded above and below.

By (6),
\[
 \frac{\Lambda_{s-1}}{\Lambda_s}\asymp\frac{s}{n^4},\qquad
 \log\Lambda_s=s(4\log n-\log r)-r(\log n+\tfrac12\log r)-2\log n+O(r).
 \tag{7}
\]
In particular critical sizes have \(s/r=\gamma+O(1/r+1/\log n)\) and eventually lie strictly inside (2), by a distance growing proportionally to \(r\) from each endpoint. The small shift \(2\log n\) accounts for requiring a signal cell, and can matter at the integer scale.

Choose sufficiently large fixed \(C_2\) and sufficiently small fixed \(\eta>0\). The following properties hold with probability \(1-o(1)\) under the coefficient law. Here \(D=\lceil\log s\rceil\).
\[
 \begin{gathered}
 m\le C_2 s,\quad \#\{i: |f_i|=1\}\ge\eta s,\quad
 \max |f_i|\le D,\\
 \sum_{i\in J} f_i^2\le C_2 h\log(es/h)\quad
 \text{for every nonempty }J,\ h=|J| .
 \end{gathered} \tag{8}
\]
Indeed, conditional on a compact \(t\), the squares have a uniformly bounded exponential moment at a fixed positive parameter, and the probabilities of a unit magnitude are uniformly bounded below. The norm tail at \(C_2s\) and the probability of too few units are exponentially small in \(s\), by exponential Markov. A union bound gives the maximum. For a specified \(h\)-subset, exponential Markov at parameter \(\theta>0\) gives an upper bound \(C^h\exp(-\theta C_2h\log(es/h))\) for the last failure. Sum over at most \((es/h)^h\) subsets and then all \(h\), choosing \(C_2\) large. The sum tends to zero, for instance by splitting at \(\sqrt s\). The norm tail is exponentially small also unconditionally.

## 4. An error that can be averaged after taking \(r\) powers

For a retained primitive mark with \(m\le C_2s\), let \(H\) consist of all support cells touching some site-label used more than \(D\) times or having \(|f_i|>D\). Write \(G\) for the other support cells. Put
\[
 v=\sum_{i\in H}f_i^2,\qquad \xi=v/m,\qquad h=|H|\le v\le C_2s\xi.
\]
We claim, uniformly in these marks and orientations,
\[
 P(f)\le p_m\bigl(1+o(1/s+\xi)\bigr),\qquad
 P(f)^r\le p_m^r\exp(\epsilon_s(1+v)),\quad \epsilon_s\to0.
 \tag{9}
\]
For \(\xi\ge s^{-1/4}\) equation (4) proves this at once. For \(\xi<s^{-1/4}\), by (3) and the global Fourier bound, restrict to \(|u|\le R=C_3\sqrt{\log s}\), losing relative \(o(1/s)\) from the tails. Indeed on \(T\) the envelope is \(e^{-c u^2}+O(e^{-c'a})\). We can take the constant \(C_0\) in (3) as large as needed. No assumption on a positive proportion of units is needed here.

Use the notation \(P_1=\sum_{i\in H}d_i X_i\), \(Q=\sum_{i\in G}d_iX_i\), \(d_i=uf_i/\sqrt m\), with \(X_i=L_i/(\sigma n)\). Any partial phase has \(L^2\) norm the Euclidean norm of its coefficients and \(L^4\) norm at most a constant times that norm. This is the uniform fourth moment calculation in [Normal](../../Normal.md). In particular \(\mathbb E P_1^2=u^2\xi\). A partial phase on \(j\) cells of \(G\) has \(L^4\) norm at most \(C |u|D\sqrt{j/s}\).

Taylor expand the heavy phase,
\[
 \mathbb E e^{i(P_1+Q)}
 =\mathbb E e^{iQ}+i\mathbb E P_1e^{iQ}
  -\tfrac12\mathbb E P_1^2e^{iQ}
  +O(|u|^3\xi^{3/2}).
\]
All constants below allow a fixed polynomial in \(D\), denoted by \(\mathop{\mathrm{poly}}\nolimits(D)\). The crucial feature is that these logarithmic factors multiply errors having a further negative power of \(s\).

For the linear term fix \(i\in H\). There are at most \(4D\) neighbors of \(i\) in \(G\) and \(16D^2\) further neighbors in \(G\). These bounds hold even if \(i\) has many neighbors in \(H\), since overused labels do not occur in \(G\). As in the proof of (4) in [SharpSupport](SharpSupport.md), expand the first neighboring phase through order one. The constant term vanishes by independence. In the linear term remove the further neighboring phase to get zero by pairwise orthogonality. The cost per \(i\) is
\[
 |\mathbb E X_i e^{iQ}|\le C |u|^2\mathop{\mathrm{poly}}\nolimits(D)/s
\]
by Hölder using the displayed partial phase bounds. Since \(\sum_{i\in H}|d_i|\le |u|\sqrt{h\xi}\le C |u|\sqrt s\,\xi\), the combined cost is at most \(C|u|^3\mathop{\mathrm{poly}}\nolimits(D)\xi/\sqrt s\).

For the quadratic term remove from \(Q\) the phase on at most \(4Dh\) neighbors of \(H\). The remaining phase is independent of \(P_1\). Restore the removed phase in the resulting product of expectations. By Cauchy–Schwarz both errors together are at most \(C|u|^3\mathop{\mathrm{poly}}\nolimits(D)\xi^{3/2}\). This gives the main quadratic term \(u^2\xi\,\mathbb E e^{iQ}\).

By (3) in [SharpSupport](SharpSupport.md), the characteristic function on \(G\) may be replaced by \(e^{-(1-\xi)u^2/2}\). That proof only uses the maximum degree and coefficient bound for the interpolation step, with another fixed power of \(D\) allowed here because \(|d_i|\le |u|D/\sqrt s\). The integrated cost is \(o(1/s)\), even after multiplying by \(1+u^2\). Now
\[
 (1-u^2\xi/2)e^{-(1-\xi)u^2/2}
 =e^{-u^2/2}+O(u^4\xi^2).
\]
Thus the quadratic term restores the variance of the heavy cells. Every remaining integrated error is \(o(1/s+\xi)\), since \(\xi^{1/2}\le s^{-1/8}\) and \(D,R\) grow at most logarithmically. This proves (9). An \(O(\xi)\) error with an uncontrolled constant would be insufficient for the next averaging step.

## 5. The finite first moment

Choose an ordered random support with a distinguished signal cell and assign the independent coefficient law from (5), with sign normalized at that cell. The first cell is uniform from the signal, and the remaining \(s-1\) cells are uniform without replacement from all other cells. Let \(H_0\) consist of cells touching an overused site-label, regardless of their coefficients. The occupancy calculation in [SharpSupport](SharpSupport.md) gives \(\mathbb E e^{c|H_0|}=1+o(1)\) for every fixed \(c>0\).

Conditional on \(t\) in the compact interval, for a sufficiently small fixed \(\theta>0\) we have
\[
 \mathbb E e^{\theta v}=1+o(1).
 \tag{10}
\]
Indeed \(v\le\sum_{i\in H_0}f_i^2+\sum_{i:|f_i|>D}f_i^2\). For the first sum the conditional exponential moment at \(2\theta\) is bounded by \(\mathbb E C^{|H_0|}=1+o(1)\). For the second it is at most \((1+C e^{-cD^2})^s=1+o(1)\) by the discrete Gaussian tail. Apply Cauchy–Schwarz. All bounds are uniform on the compact interval.

The number of supports with a distinguished signal, counting multiple signals with multiplicity, is \(n^2\binom{n^4-1}{s-1}\). Multiplying by the sum over coefficient arrays normalized at that signal of \(p_m^r\) gives
\[
 n^2\binom{n^4-1}{s-1}
 \frac{A_{s,r}}{2(\sigma n\sqrt{2\pi})^r}
 =(1+o(1))\Lambda_s .
\]
Every successful primitive direction occurs at least once. In averaging just the retained primitive marks, we may use (4) at all sizes. The multiplier from taking \(r\) powers there is bounded by \(e^{o(s)}\). Thus the exponentially small parts with \(t\) outside the compact interval or \(m>C_2s\) have relative weight \(o(1)\), even with that multiplier. On the rest, (9) and (10) bound the averaged multiplier by \(1+o(1)\). We have proved the upper expectation bound for the count of retained successful primitive directions.

For the lower estimate use the finite family \(\mathcal F\) of marks with exactly one signal normalized positive, no overused site-label, and coefficients satisfying (8). Its total weight
\[
 W_s=\sum_{f\in\mathcal F}p_{\|f\|^2}^r=(1+o(1))\Lambda_s
\]
follows from (8), the uniform support law and the probability \(1-o(1)\) of a unique signal. All such marks are primitive. For each mark its probability of vanishing on one square is \(p_m(1+o(1/s))\), by (2) in [SharpSupport](SharpSupport.md) with maximum magnitude \(D\) in place of a fixed bound. Indeed the extra factors \(D\) in interpolation only give fixed logarithmic powers in its error, and (8) still gives a fixed fraction of units and \(m\le C_2s\) for the Gaussian envelope. In particular all these marks are retained, since \(n\sqrt s\asymp n^B\). Their expected success count is \((1+o(1))\Lambda_s\). Consequently the expected count of other retained successful primitive directions is \(o(\Lambda_s)\).

If \(\Lambda_s\to0\), sum these upper bounds over sizes from \(r/8\) to \(s\) using the first ratio in (7). All first moment estimates are uniform over (2). The smaller sizes and discarded directions were excluded in Section 1. This proves part 1.

## 6. The finite factorial moments

Assume \(\Lambda_s\) stays bounded below by a positive constant. For fixed \(k\), draw \(f_1,\ldots,f_k\) independently from \(\mathcal F\) with probabilities \(p_{m_j}^r/W_s\), where \(m_j=\|f_j\|^2\) for a selected vector. The supports are independent uniform regular single-signal supports since the coefficient conditions and weights are invariant under permutations and sign changes. Let \(h_j\) denote the overlap of support \(j\) with the union of the earlier supports. As in (6) of [SharpSupport](SharpSupport.md),
\[
 \Pr(h_j\ge l\mid\text{earlier})
 \le C_k\left(\frac{z^l}{l!}+\frac1{n^2}\frac{z^{l-1}}{(l-1)!}\right),
 \quad l\ge1,\quad z=C_k s^2/n^4 .
 \tag{11}
\]
We first consider independent **vectors**, meaning linear independence of the chosen marks over the rationals, and normalize their joint success probability by \(\prod_j p_{m_j}^r\).

If each \(h_j\le\delta s\) with \(\delta\) sufficiently small, each mark has at least \(\eta s/2\) private units. This follows since a pairwise overlap is bounded by the overlap count of its later member. We may therefore apply the multivariate version of (2) in [SharpSupport](SharpSupport.md) at this fixed \(k\), again with logarithmic maximum coefficient and \(m_j\le C_2s\). The covariance matrix \(V\) of the normalized sums has diagonal one and, for \(i<j\),
\[
 |V_{ij}|\le C_2 (h_j/s)\log(es/h_j)
\]
by (8) and Cauchy–Schwarz, interpreted as zero at \(h_j=0\). Choose \(\delta\) so small that the norm of \(V-I\) is below \(1/2\). Then
\[
 -\log\det V \le C_k \sum_j (h_j/s)^2\log^2(es/h_j).
\]
The trace of \(V-I\) vanishes, giving the quadratic estimate. As \(x\log^2(e/x)\) is bounded on \((0,1]\) and \(r=O(s)\), the normalized probability over \(r\) squares is at most \(\exp(o(1)+C\sum_j h_j)\). It is \(1+o(1)\) when all overlaps vanish. Equation (11) gives \(\mathbb E[e^{C h_j}\mid\text{earlier}]\le1+O_k(n^{-2})\), so the expected contribution here with at least one overlap is \(O_k(n^{-2})\). The implied constant may also depend on the fixed profile bounds and the ratio range. The no-overlap contribution tends to one.

For the other independent tuples let \(p\) be the number of \(h_j>s/2\). For any \(j\) with \(h_j\le s/2\), there are at least \(s/2\) new cells. At most \(k C_2s/M_0^2\) cells can have an entry larger than \(M_0\) in absolute value in any of the \(k\) marks. Choose \(M_0\) fixed and large enough that this is at most \(s/4\). Pigeonholing among the remaining new cells gives at least \(c_k s\) copies of a common coefficient vector in \(\mathbb Z^k\). These vectors, one for each such \(j\), are linearly independent by their distinct first nonzero coordinates. Extend them to a basis using other occurring vectors with one copy each. The joint Fourier bound in [Atoms](../../Atoms.md) now gives
\[
 q\le C_k n^{-k}s^{-(k-p)/2}
\]
on a single square by torus Haar preservation, as in (7) of [SharpSupport](SharpSupport.md). It follows that the normalized probability on \(r\) squares is at most \(C_k^r s^{pr/2}\).

If \(p=0\), some overlap is larger than \(\delta s\), with probability at most \(\exp(-c s\log n)\) by (11). Its contribution is \(o(n^{-2})\). If \(p\ge1\), (11) bounds the probability of the specified \(p\) large overlaps by
\([n^2(C_k s/n^4)^{s/2}]^p\). By (1), (6) and the assumed positive lower bound on \(\Lambda_s\),
\((s/n^4)^s\le C^r(n\sqrt s)^{-r}\).
The contribution is therefore at most
\[
 C_k^r[n^2(C_k s^{1/4}/\sqrt n)^r]^p=o(n^{-2}),
\]
using \(s\le n,\ r\to\infty\). There are boundedly many choices of indices. This proves the independent contribution to the factorial moment is \((1+o(1)) W_s^k\), with overlapping supports contributing \(O_k(n^{-2}) W_s^k\).

A tuple of distinct marks of rank \(l<k\) has a basis subfamily of \(l\) marks. There are at most \((2D+1)^l\) possibilities for each additional mark in their span, by restricting to \(l\) independent coordinates. When the basis supports are pairwise disjoint, no such continuation is possible. Any combination involving two or more supports has more than \(s\) nonzeros, and any proportional primitive integer vector with the prescribed sign is identical. Thus a basis of a dependent tuple has an overlap. Its joint probability equals that of the full tuple. By the preceding bound at order \(l\), summing over dependent tuples costs at most
\[
 C_k (2D+1)^{k^2} n^{-2}\sum_{l=1}^{k-1} W_s^l=o(W_s^k).
\]
The polynomial in \(D\) is harmless because the overlap contribution was bounded quantitatively.

All factorial moments of the success count in \(\mathcal F\) are now \((1+o(1))\Lambda_s^k\) at each fixed positive order \(k\). Order two proves relative concentration in the diverging case, and all orders give convergence to the Poisson law in the critical case by the method of moments. The retained successes outside \(\mathcal F\) are negligible by their first moment. The other directions are absent with probability tending to one by Section 1. This proves parts 2 and 3, including the assertion about the minimum by (7), since the adjacent sizes of a critical sequence lie in (2).

The parameter \(\Lambda_s\) is a convergent one-dimensional integral by (5). The count in (1) includes nonprimitive vectors only as a summation device. Their total weight is negligible by (8). The estimates never bound the expected number of all real directions on the exceptional event, which would be false.
