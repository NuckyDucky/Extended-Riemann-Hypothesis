# When aggregate ellipse counts retain the whole trace

**Written theorem.** Fix positive half-height \(N\), \(d\ge1\) [independent axes](../../../../liu-cylinder/research/hankel/EllipseTower.lean#L11), and take arbitrary real linear combinations of the original [scalar traces](../../../../liu-cylinder/research/hankel/HelixAllTraces.lean#L14). A reading returns the sum with those same weights at one exponent vector. The objective is the entire aggregate function. Individual constituents can remain ambiguous even on unbounded grids, as the [concrete example](PrimeTrade.md) shows.

Count prime factors of \(N\) **with repetitions**. Write \(K=\Omega(N)\), and let \(L\) count only factors congruent to zero or two modulo three. Put \(D_b=\sum_{i=0}^{\min(b,d)}\binom di\).

* The exact minimum number of scalar observations, adaptive or fixed, is \(D_K+D_L\).
* All binary exponents together suffice exactly when \(d>K+L\). In that case the optimal number of observations is achieved using only the two ends of the Boolean cube, at weights \(\le K\) or \(\ge d-L\).
* In the remaining range the smallest maximum exponent is two if \(L<d\) and three if \(L\ge d\). In both cases there is an explicit schedule attaining the optimal count at this cap.
* These statements hold for arbitrary nonnegative real mixtures as well, without a sparsity bound. With a bound on the number of constituents, the [sign of the weights changes the adaptive cost](HelixSparse.md).

For example \(N=6\) gives \(K=L=2\). Four axes require 22 observations, including six beyond the binary grid. Five axes require all 32 binary readings. At higher dimensions \(2(1+d+\binom d2)\) binary readings determine the infinite aggregate. In contrast, the [single-trace census](../../../../liu-cylinder/research/hankel/HelixVisitCapacity.lean#L27) concerns a single start and one fixed unnamed ellipse.

## Two spaces of functions

Write \(\chi\) for the character \(0,1,-1\) on residues \(0,1,2\). By [grids_image](../../../../liu-cylinder/research/hankel/HelixMarks.lean#L89), [read_shift](../../../../liu-cylinder/research/hankel/HelixAlong.lean#L27) and [trace_model](../../../../liu-cylinder/research/hankel/HelixAllTraces.lean#L27), any constituent has the form
\[
 3 f(j)=A(j)+C(j),\quad
 A(j)=\frac{2N}{P}\prod_i(x_i+j_i),\qquad
 C(j)=u\prod_i\chi(x_i+j_i),\qquad P=\prod_i x_i\mid N,
\]
with \(x_i\ge1\). Conversely, every such \(x\) admits two different coefficients \(u\) at the same mass polynomial, by [hidden_labels](../../../../liu-cylinder/research/hankel/HelixCover.lean#L22). Therefore the span contains each side separately up to nonzero scaling. In what follows \(A,C\) also denote sums of their respective terms.

Put \(g_i=1+j_i\). The mass space has basis
\[
 \prod_{i\notin S}g_i,\qquad |S|\le K.
\]
At most \(K\) coordinates can have \(x_i>1\), giving containment by expansion. For any set of up to \(K\) positions place one available prime factor in each, setting all other entries to one. The coefficient of the displayed monomial is nonzero, and all other subsets occurring are strictly smaller. Induction gives the reverse inclusion.

The periodic space is a tensor product of one-coordinate periodic functions of period three and zero sum, with the following restriction. Start each axis with \(\chi(1+j_i)\) and allow up to \(L\) replacements by an independent zero-sum function on that axis. Indeed \(x_i\not\equiv1\) consumes a prime factor counted by \(L\), and every permitted set of replacements is realized in the span. Assign a factor congruent to zero or two to each designated axis and repeat the same triangular induction. Both alternate shifts of \(\chi\) are independent of the original one.

A polynomial and a periodic function lying in both spaces would be constant, by restricting to coordinate lines, then zero by the zero-sum property. Thus the dimensions add. On the full real span any deterministic adaptive algorithm using fewer readings has a nonzero invisible perturbation along the zero-answer transcript. For nonnegative mixtures choose one basis from the original traces, start at the sum of its elements and perturb along the resulting transcript by a sufficiently small multiple of a nonzero kernel vector. This preserves positivity of the coefficients on that basis. The argument requires no continuity of the algorithm.

## Binary coordinates and a minimal sampling set

On a binary coordinate use \(a=(1,2)\), \(b=(1,-1)\). In the tensor product basis \(v_T\) with \(b\) on \(T\) and \(a\) elsewhere, the mass space uses \(|T|\le K\), the periodic space uses \(|T|\ge d-L\). Each space separately restricts injectively because affine and zero-sum periodic functions are both determined by their two binary values. The overlap consists exactly of indices
\[
 \mathcal I=\{T\subseteq[d]: d-L\le |T|\le K\}.
\]
This proves the asserted threshold and gives binary nullity \(|\mathcal I|\). The nullspace is rational, so a failure also yields distinct aggregate functions realized by two positive integer sums after clearing denominators and separating signs.

For a vertex with ones on \(S\),
\[
 v_T(S)=2^{|S\setminus T|}(-1)^{|S\cap T|}.
\]
Restrict to both rows and columns indexed by \(\mathcal D=\{S:|S|\le K\ \text{or}\ |S|\ge d-L\}\). Modulo two the matrix is the inclusion matrix \(\mathbf1_{S\subseteq T}\), triangular with diagonal one in increasing size. The determinant is odd. Consequently these \(|\mathcal D|\) readings determine the entire binary function. This proof works for **every** principal submatrix of the binary evaluation matrix. It gives invertibility over the reals and makes no assertion about numerical conditioning.

## Repairing the overlap with the fewest extra visits

For each nonempty \(S\in\mathcal I\), choose any \(i\in S\), and change just that coordinate of \(\mathbf1_S\) from one to two. These provide \(|\mathcal I|\) extra readings when \(\varnothing\notin\mathcal I\). To prove injectivity, take a function zero on the binary grid. There \(A=-C\). On a single line through the other binary entries, affine extrapolation and zero-sum periodicity give
\[
 A(2)+C(2)=2A(1)-A(0)-C(0)-C(1)=3A(1).
\]
The extra readings therefore recover \(A(S)\) on the overlap rows. The principal submatrix argument applied to \(\mathcal I\) forces \(A=0\) and then \(C=0\).

If \(\varnothing\in\mathcal I\), then \(L\ge d\) and the overlap is the entire cube. Use all the preceding nonempty rows and one extra point with one coordinate three and all others zero. On that line \(A(3)+C(3)=3(A(1)-A(0))\). This gives the missing value. No grid through exponent two can suffice here. The nonzero product \(\prod_i(1-j_i)\) agrees on the entire ternary cube with the product of the zero-sum periodic row \((1,0,-1)\) on each axis. Both are available separately, and their difference vanishes on the entire cube. Together these constructions have exactly \(|\mathcal D|+|\mathcal I|=D_K+D_L\) readings.

## Verification scope

The joint Lean 4.37.0 replay pin and [earlier interface checks](HelixFaults.md#verification-scope) apply. MCP erh437 occurrence 2567535 identifies trace_model. The HelixAllTraces.olean files in joint-project20 and cylinder-thesis-437 have the same hardlink identity and SHA256 8f5c93b83db19da2007f6e5dc5cdff259ea3ab122bcedc87ac3d7d1cb129a02c. The bounded full traversal truncated. No new independent replay or Lean check is claimed. The aggregate results are written arguments with separate finite checks.
