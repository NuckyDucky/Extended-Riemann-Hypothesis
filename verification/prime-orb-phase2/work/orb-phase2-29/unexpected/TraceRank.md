# Rank and degree of signed quaternion observations

**Written results.** Let \(N=2^w,\ w\ge2,\ n=N^2\). Associate each label with a common unit quaternion, fixed once for all uses. Allow real polynomial readings of four such quaternions including scalar parts of ordered products. For the actual crossing with the modular tolerance and bounded output below, the sharp order of the degree in each input is \(\Theta(N^{1/3})\) for fixed \(A>1\). A separate obstruction counts terms with one ordered quaternion block per slot. Injectivity alone imposes neither restriction.

The [actual target](../../../../cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryJoint.lean#L68) after **any** injective coding is \(\mathbf1_{a=c}\mathbf1_{b=d}\), hence the identity in the ordered split \((a,b)\mid(c,d)\). The [price input](../../../../cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryPrice.lean#L33) supplies a real approximation with
\[
|F_{ij}-\mathbf1_{i=j}-M Z_{ij}|\le M^{-1},\quad Z_{ij}\in\mathbb Z,
\quad M=N^A,\qquad |F_{ij}|\le N^{A+B}.
\]
Here \(B=3\) works for the original limits when \(D\ge1\). Each scaled multiplier is at most \(N^A\), each binary contraction is bounded by \(N^2\) by [read_bound](../../../../liu-cylinder/research/prime-orb/comparison/CylinderRelation.lean#L29), and there are at most \(N\) terms. We take \(B\ge0\) fixed. The additional assumptions below restrict the observation model. No such factorization of arbitrary competing tables follows solely from Fit.

## Rank under modular approximation

Put \(r=\mathop{\mathrm{rank}}\nolimits_{\mathbb R}F\). If \(M>1\) is an integer then \(\det(I+M Z)\equiv1\bmod M\), so its modulus is at least one. Write \(I+M Z=F+E\) and expand the determinant by columns. Every summand with more than \(r\) columns of \(F\) vanishes. The column Euclidean norms are at most \(N^{A+B+1}\) and \(N^{1-A}\). The volume bound by the product of column lengths gives
\[
1\le 2^n N^{(1-A)n+(2A+B)r},
\qquad
\boxed{\quad r/n\ \ge\ (A-1-1/w)/(2A+B).\quad}
\]
For \(A\ge2,\ B=3\) the fraction is at least \(1/14\). For \(A=1\) use a principal \(n/16\) square. Each column bound gains a factor of \(1/4\), so \(r\ge n/[16(2+B)w]\). At \(A=0\) zero output passes the entrywise tolerance. For exact unwrapped equality the rank is \(n\).

**Why increasing precision cannot force full rank.** Even with \(B=0\), on each consecutive pair of indices take the rank-one block
\[
\begin{pmatrix}1&M\\1/M&1\end{pmatrix}.
\]
The resulting rank is \(n/2\). The upper-right entry disappears modulo \(M\), and the lower-left uses the full error allowance. The example is dyadic at the actual denominator. Pair indices differing only in their second letter. Each block is then \(M\) times a product of four real single-slot functions bounded by one. This does not exhibit admissible binary tables. For fixed \(B\), as \(A\to\infty\) the lower fraction tends to this sharp half. For \(A=2,3,\ B=3\), use triples with entries \(M^{j-i}\) for local indices \(i,j=0,1,2\), plus any leftover singleton. The blocks have rank one and height \(M^2\le N^{A+3}\). Their lower entries all fit the tolerance and the common dyadic denominator also works. These examples leave a finite-\(A\) gap between the lower bound and constructions.

**If outputs are too small to wrap.** Under \(\max|F_{ij}|+1+M^{-1}<M\) the integer correction is forced to vanish. More generally suppose \(Z=0\). Each unit vector in the kernel of \(F\) is unchanged by \(I-F\), hence
\[
 n-r\le\|I-F\|_{\rm Frob}^2\le n^2/M^2 .
\]
At \(A>2\) the rank is full. At \(A=2\) the bound \(n-1\) is sharp via \(I-\mathbf1\mathbf1^\top/n\). At \(A=1\), using \((\mathop{\mathrm{tr}}\nolimits F)^2\le r\|F\|_{\rm Frob}^2\) gives \(r/n\ge (1-1/N)^2/(2+2/N)\). This trace inequality follows by inserting the orthogonal projector onto the image on the left of \(F\) and applying Cauchy–Schwarz. The limiting half is sharp. Take \(F=I-H/N\), with \(H_{xy}=(-1)^{x\cdot y}\) for binary vectors of length \(2w\). Summing signs gives \(H^2=nI\) and zero trace, so \(F\) has rank \(n/2\) and attains the error. All these examples have bounded output. In particular the degree order below also holds at \(A=1\) under a uniform constant output bound.

## Ordered blocks and polynomial degree

A scalar term \(\Re(U(a,b)V(c,d))\) with quaternion-valued \(U,V\) has matrix rank at most four. Expand the scalar part as one positive and three negative coordinate products. This includes one arbitrary quaternion function per slot multiplied in cyclic order. More generally \(\Re\mathop{\mathrm{tr}}\nolimits(UV)\) with matching \(h\times l\) and \(l\times h\) blocks has rank at most \(4hl\). Under the height limit this forces
\[
\sum_j h_jl_j\ge\frac{n(A-1-1/w)}{4(2A+B)} .
\]
In particular \(2^{w/D}\) bounded-size ordered quaternion blocks fail for all sufficiently large \(w\), even for \(A=1\) by the smaller-square argument. A word interleaving the two sides repeatedly need not have rank four.

For polynomial observations of degree at most \(d\) per unit input, regardless of order or repetition, the relation \(q_0^2=1-q_1^2-q_2^2-q_3^2\) reduces the per-input dimension to at most
\[
H(d)=\binom{d+3}{3}+\binom{d+2}{3}\le(d+1)^3.
\]
Only exponents zero and one on \(q_0\) are needed. Grouping monomials on the first two slots factors the matrix through \(H(d)^2\) coordinates. Therefore
\[
d+1\ge N^{1/3}\left(\frac{A-1-1/w}{2A+B}\right)^{1/6}
\]
when the numerator is positive. Exact equality has the same bound with the parenthesis replaced by one. At \(A=1\) the lower bound becomes \(N^{1/3}(16(2+B)w)^{-1/6}\). Unequal degree budgets use \(H(d_a)H(d_b)\) and \(H(d_c)H(d_d)\) separately.

## Matching degree using rational axes

Set \(m=\lceil N^{1/3}\rceil,\ L=32m\). Use any \(N\) distinct grid positions \(b\in\{0,\ldots,m-1\}^3\), and the rational unit quaternions
\[
q_b=\frac{(m^2-|b|^2,\,2mb)}{m^2+|b|^2}.
\]
Each denominator is at most \(4m^2\). Their chord distances satisfy
\[
|q_b-q_c|=\frac{2m|b-c|}{\sqrt{(m^2+|b|^2)(m^2+|c|^2)}}\ge\frac{\|b-c\|_\infty}{2m}.
\]
For two units let \(p\bar q\) have real part \(\cos\theta\), \(0\le\theta\le\pi\). The following real polynomial is evaluated by **ordered trace powers**,
\[
K(p,q)=\left|\frac1L\sum_{j=0}^{L-1}e^{ij\theta}\right|^4
=\sum_{h=0}^{2L-2}\lambda_h\,\Re((p\bar q)^h).
\]
The \(\lambda_h\) are the nonnegative proportions of quadruples with \(|j_1+j_2-j_3-j_4|=h\). They sum to one. Each quaternion lies in a complex slice. Geometric summation gives \(0\le K\le\min(1,(2/(L|p-q|))^4)\) off the diagonal and \(K(p,p)=1\).

Let \(G_{bc}=K(q_b,q_c)\). In a row, the off-diagonal sum is at most
\[
\sum_{t\ge1}\frac{24t^2+2}{(8t)^4}\le52/4096<1/64
\]
by counting grid shells and \(\sum t^{-2}\le2\). Thus \(G^{-1}\) has maximum absolute row sum at most \(64/63\) by the geometric series. For every unit \(p\), the vector \(v(p)_b=K(p,q_b)\) has one-norm at most \(1+16/64=5/4\). Use a closest grid point and the triangle inequality to bound every other term by 16 times the corresponding entry of that grid row. Define \(P(p)=G^{-1}v(p)\). Then \(P(q_b)=e_b\), and symmetry gives \(\|P(p)\|_1\le80/63\). The polynomial
\[
\big(P(q_a)^\top P(q_c)\big)\big(P(q_b)^\top P(q_d)\big)
\]
is exact on the code, bounded by \((80/63)^4<3\) on all unit inputs, and has degree at most \(2L-2=O(N^{1/3})\) in each input. It uses \(N^2\) products of scalar single-slot functions, within a constant factor of the ordered-block rank bound. The dense inverse is precomputed from the whole chosen alphabet.

## What the coefficient budget means

Expand each equality into \(v(p)^\top G^{-2}v(q)\), then expand \(K\) in the indicated real trace powers. Each resulting four-slot coefficient has magnitude at most \((64/63)^4\). There are at most \((2LN)^4\le2^{28} N^{16/3}\) entries. Rounding **these coefficients** to the nearest multiple of \(N^{-A-9}\) changes the output uniformly on unit inputs by at most \(2^{27}N^{16/3-A-9}\le N^{-A}\) for \(w\ge8\). For \(A\ge1\) the cleared integers have magnitude at most \(N^{2A+9}\). This uses the same outer dyadic scale and coefficient caps as the actual tolerance. There are many more readings than allowed competitors in Fit.

The powers are bounded observations of rational axes and unit inputs. Their **expanded coordinate coefficients** and exact rational evaluation denominators need not have these bounds. This construction uses a fresh code from known labels. It cannot take a raw mixed Taylor vector as a substitute for those labels. See [RawLabels](RawLabels.md) for the independent integral obstruction there.
