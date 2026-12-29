# Sparse positive tests for balanced random squares

Assume the independent, uniform ternary, saturated balanced model of [Menu](Menu.md). This is a written probability theorem. All successes in it are exact integer identities. It neither assumes nor proves the original universal tests.

Set \(n=2^w\), \(\sigma=4/9\) and let the two virtual dimensions be \(a,b\), with \(ab=n\), \(a\le b\le2a\). The tables are independent, including across all physical slices. A physical matching is a set of cells in \([n]^4\) which has no repeated letter at any given site. Thus no two distinct members use the same slice of any table.

## Uniform moments

For a cell \(i\), let \(X_i=L_i/(\sigma n)\). Then
\(\mathbb E X_i=0\) and \(\mathbb E X_i X_j=[i=j]\). Indeed the only surviving pairs of monomials agree at all four table entries, hence at all four edge indices, and \((2/3)^4=\sigma^2\).

In fact for **any** real coefficient array \(f\) of Euclidean norm one and each fixed positive integer \(k\),
\[
 \mathbb E\langle f,X\rangle^{2k}=(2k-1)!!+O_k(1/a).
 \tag{1}
\]
Odd moments vanish by signing a whole face. Here and below the constants do not depend on the number of cells in the support.

To expand the moment, at each table use the joint moment formula as a sum over partitions of the \(2k\) copies into even blocks. A block of size \(d\) requires equality of the physical and both incident internal indices throughout the block, with weight \(\kappa_d\). For clarity one may define the weights recursively by requiring that the sum of products over partitions of \(d\) indistinguishably indexed copies equal the ternary moment of degree \(d\), using distinct labeled positions in the partitions. These requirements determine \(\kappa_d\) by subtracting all terms except the single block. Odd weights vanish, \(\kappa_2=2/3\), and independence then gives the formula by partitioning the positions for each distinct entry separately.

For an edge of dimension \(q\) its internal sum is \(q^{j}\), where \(j\) is the number of blocks after imposing the identifications from both ends. Always \(j\le k\), with equality only for identical pairings at the two ends. At the four sites the external sum has absolute value at most one. To see this, replace the coefficients by their absolute values and split each even block arbitrarily into pairs, relaxing equality conditions. Each external variable now occurs in two different factors. Apply Cauchy–Schwarz to that one variable, replacing each incident factor by its partial \(\ell^2\) norm. Repeat until each factor has become its full norm. Thus any loss of one internal loop costs at least a factor \(a\), after division by the natural \(n^{2k}\). The square is connected, so only one common pairing at all sites can keep all the loops. Each such pairing contributes exactly one after normalization. This proves (1).

The same calculation for four individual cells, including repeats, gives
\[
 \mathbb E X_iX_jX_lX_h
 = [i=j][l=h]+[i=l][j=h]+[i=h][j=l]+O(1/a).
 \tag{2}
\]
Absolute moments through degree six are bounded. Equation (1) also proves convergence of the characteristic functions of **all** these unit linear forms to the standard Gaussian, uniformly for bounded arguments. For example, truncate the exponential after degree \(2k-1\), use the absolute moment of degree \(2k\) in the remainder, pass to the limit in \(n\) for fixed \(k\), then let \(k\) increase. The limiting remainder bound on \([-R,R]\) is \(R^{2k}/(2^k k!)\).

## Interpolation for an error smaller than one over the support

Consider one or two sums over physical matchings of \(s\) cells, with \(s\le n\), and all coefficients \(+1\). Write \(Z\) for the vector of the sums of \(X_i/\sqrt s\). In the two-dimensional case write \(h\) for the common cell count, \(\rho=h/s\). The covariance \(V\) has ones on the diagonal and \(\rho\) off the diagonal.

On the union of distinct cells put an edge between cells sharing a physical slice. The maximum degree is four, and any two disjoint vertex sets with no connecting edge use independent table entries. Give each cell a fresh independent standard normal \(G_i\), independent also of the tables. Put
\(Z_i(t)=X_i\cos t+G_i\sin t\) and \(Y_i(t)=-X_i\sin t+G_i\cos t\).
For a frequency \(u\) write \(u\cdot Z=\sum_i d_i X_i\), so \(|d_i|\le\sqrt2\,|u|/\sqrt s\).
Then
\[
 \left|\mathbb E e^{\mathrm i u\cdot Z}-e^{-u^tVu/2}\right|
 \le C\left(\frac{|u|^4}{as}+\frac{|u|^5}{s^{3/2}}\right).
 \tag{3}
\]
Differentiate \(\mathbb E\exp(\mathrm i\sum_j d_jZ_j(t))\) and consider the term with \(\mathrm i d_i Y_i(t)\). Expand the exponential of the phase on the radius-four ball about vertex \(i\) to degree three. Keep the exponential outside the ball intact. The ball has bounded size. Hölder and the bounded moments give an integrated remainder per vertex of at most \(C(|u|/\sqrt s)^5\).

In each retained monomial take the component of the distinguished vertex using only the vertices in that monomial and the distinguished vertex. Its radius is at most three. It is independent of all other factors, including the complete exterior phase. Its expectation contains one \(Y_i(t)\) and at most three \(Z_j(t)\)'s, with multiplicity. It vanishes for fewer than three, by centering, zero mixed covariances and joint sign symmetry. With three factors it is \(O(1/a)\) by (2), since the corresponding expression for independent Gaussian cells vanishes by orthogonality. The other factors have bounded absolute expectation. Summing over at most \(2s\) vertices and integrating from zero to \(\pi/2\) proves (3).

## The lattice probability

Let \(p\) be the probability that one such sum of the unnormalized integers \(L_i\) vanishes. Let \(q_h\) denote the joint probability for any given pair with overlap \(h\). The notation allows dependence on the actual two matchings. Uniformly for \(s\le n\) we have
\[
 p=\frac{1+o(1/s)}{\sigma n\sqrt{2\pi s}},
 \qquad
 q_h=\frac{1+o(1/s)}{2\pi\sigma^2 n^2s\sqrt{1-\rho^2}}
 \quad (h\le s/2).
 \tag{4}
\]

Use Fourier inversion and rescale by \(\sigma n\sqrt{s}\), so the integration region is \([-\pi\sigma n\sqrt{s},\pi\sigma n\sqrt{s}]^d\) for \(d=1,2\) in the \(u\) variable of (3). The [square Fourier estimate](Atoms.md) on this region is bounded by \(e^{-c|u|^2}+O(e^{-c'a})\), using just the \(s-h\) private cells of each matching. The constant error integrates to less than any fixed negative power of \(n\). When \(s\to\infty\), truncate to radius \(R=C_0\sqrt{\log s}\) for large \(C_0\). The Gaussian tails are \(o(1/s)\), also for the comparison Gaussian since the smallest covariance eigenvalue is at least \(1/2\). Inside the ball (3) integrates to
\(O(R^{d+4}/(as)+R^{d+5}/s^{3/2})=o(1/s)\).
When \(s\) remains bounded, the uniform Gaussian convergence from (1) on fixed balls and the same tails suffice. The main integrals are the Gaussian densities at zero after restoring the scale. This proves (4). For \(s/2<h<s\) retain the common cells and those private to the first sum. The associated frequencies are the sum and the first frequency, a measure-preserving change on the two-dimensional torus. Integrating the Fourier upper bound gives
\[
 q_h\le C/(n^2\sqrt{s(s-h)}).
 \tag{5}
\]

## Counting, including shared coordinates

Let \(1\le r\le n\) and take \(s\asymp r\), \(s\le 0.8n\). Use physical matchings with exactly one cell of the target and all marks \(+1\). Write \((n)_s=n(n-1)\cdots(n-s+1)\). The family size is
\[
 F=\frac{(n)_s^4}{s!}\,\frac{s}{n^2}(1+O(s/n^2)).
 \tag{6}
\]
Indeed a uniform ordered matching is given by four independent injections. A given row hits the signal with probability \(1/n^2\), and given one hit each other row hits with chance \(1/(n-1)^2\). Choosing the hit first and excluding the others proves (6).

The expected number of successes is \(\Lambda=F p^r\). The exact law for one sum does not depend on orientation, since all its cells use mutually independent slices and each single cell has the same law. For **any** such \(r,s\) with \(\Lambda\to\infty\), the fraction of successful marks is \((1+o(1))p^r\) with probability tending to one.

Draw two independent matchings from this family. Write \(H\) for their overlap. For any fixed first matching,
\[
 \Pr(H\ge j)\le
 2\frac{z^j}{j!}+\frac{2}{n^2}\frac{z^{j-1}}{(j-1)!},\qquad
 z=C s^2/n^4,\quad j\ge1.
 \tag{7}
\]
Generate the second by placing the signal first, then independent injections into the remaining letters at each site, conditioning on no further hits at the end. This conditioning costs at most two. The signal has chance \(1/n^2\) of equaling the first. For \(l\) specified further common cells the chance is at most \((s-1)_l/(n-1)_l^4\), allowing zero if an assigned label is unavailable. Sum over at most \(\binom{s-1}{l}\) choices. This proves (7).

Divide the second moment of the count by \(\Lambda^2\). It is the expectation over pairs of the product of the \(r\) joint-to-independent probability ratios. At \(H=0\) this product tends uniformly to one by (4), since \(r=O(s)\). For \(1\le H\le s/2\) it is bounded by \(\exp(o(1)+CrH^2/s^2)\le C'e^{C'H}\). Its contribution tends to zero by (7). For \(s/2<H<s\), (5) gives the bound \((C\sqrt s)^r\). If \(s\) is bounded (7) suffices. Otherwise (7) and the factorial bound \(j!\ge(j/e)^j\) give total contribution at most
\[
 n^2(C s/n^4)^{s/2}(C\sqrt s)^r.
\]
By (6), (4) and \(\Lambda\ge1\), we have \((s/n^4)^s\le C^{r}(n\sqrt s)^{-r}\). Thus the last contribution is at most \(n^2(C s^{1/4}/\sqrt n)^r=o(1)\). Finally \(H=s\) contributes exactly \(1/\Lambda\). This proves the claim by the second moment inequality.

## Consequences

For \(r\to\infty\), put
\[
  s=\left\lceil
    \frac{r(w+\tfrac12\log_2 r+K)+3w}{4w-\log_2 r}
   \right\rceil
\]
with \(K\) a sufficiently large absolute constant. Equations (4) and (6) give \(\log_2\Lambda\ge w+r\) for large \(n\).
In particular the minimum ternary support, with probability tending to one, is
\[
 \frac{r(w+\tfrac12\log_2 r)}{4w-\log_2 r}
   +O(r/w+1).
\]
The lower bound is in [Menu](Menu.md). The upper bound has a positive witness hitting the target once, with all four projections of its support injective. It is an indicator function of a physical matching. A menu of \(\lceil r p^{-r}\rceil\) such marks suffices for probability tending to one, by sampling independently and using the fraction estimate. This costs
\[
 \log_2 M\ \le\ r\left(w+\tfrac12\log_2 s+\log_2(\sigma\sqrt{2\pi})+o(1)\right).
\]
See [SharpAtoms](SharpAtoms.md) for the matching lower constant.

## The transition for fixed list length

For fixed positive \(r,s\), the expected number (6) times \(p^r\) tends to infinity if \(4s-2>r\). Thus such a positive mark exists with high probability. If \(4s-2<r\), there is with high probability no successful ternary mark on at most \(s\) cells. Indeed it needs at least one signal, so the total number is \(O_s(n^{4s-2})\), and [Atoms](Atoms.md) gives an \(O_s(n^{-r})\) bound per mark.

At \(r=4s-2\), count ternary successes up to overall sign, normalizing the signal coefficient to \(+1\) when unique. The count at support \(s\) converges to a Poisson random variable of mean
\[
 \lambda_s=\frac{2^{s-1}}{(s-1)!}\left(\frac{9}{4\sqrt{2\pi s}}\right)^{4s-2}.
\]
For the positive family alone remove \(2^{s-1}\). Indeed all nonmatching supports or those with more than one signal contribute \(O_s(n^{-1})\) to the expectation, by counting choices after specifying one signal. The remaining signed matches have equal probabilities by symmetry of the independent cells. Equation (6) gives the mean.

For the limiting law index this remaining family by \(i\). Let \(I_i\) be its success indicator, \(p_i=\mathbb E I_i\), \(W=\sum I_i\), \(\lambda_n=\sum p_i\). Join two indices when their supports share any physical slice, and write \(B_i\) for the closed neighborhood. It has size \(O_s(n^{4s-3})\). The sum \(W_i\) outside \(B_i\) is independent of \(I_i\). Distinct marks have rank two since we removed overall sign, so the joint bound from [Atoms](Atoms.md) gives \(\mathbb E I_iI_j=O_s(n^{-2r})\). For \(0\le z\le1\), \(G(z)=\mathbb E z^W\) satisfies
\[
 |G'(z)-\lambda_n G(z)|
 \le\sum_i\sum_{j\in B_i\setminus\{i\}}\mathbb E I_iI_j
       +\sum_i p_i\sum_{j\in B_i}p_j=O_s(1/n).
\]
Here on \(I_i=1\) replace \(z^{W-1}\) by \(z^{W_i}\), factor, then restore \(z^W\). Integrating from \(G(1)=1\) gives the Poisson generating function in the limit. Bounded expectations ensure tightness and the power series determines its law. In particular the smallest ternary support is \(s\) with limiting probability \(1-e^{-\lambda_s}\), and \(s+1\) otherwise. At \(r=2,s=1\), the limiting probability of a single usable signal coordinate is \(1-\exp(-81/(32\pi))\), approximately \(0.553\).

[Independent derivation](review/Matching.md) uses a local characteristic function recursion in place of the Gaussian interpolation above.
