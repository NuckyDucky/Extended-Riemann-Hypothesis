# Concentration of a random signed square

Take independent uniform entries in \(\{-1,0,1\}\) on all four faces. Let the two edge sizes be \(a\le b\) with \(ab=n=2^w\). One can interchange the roles of the two sizes by rotating the square. Write \(\|x\|\) for distance to the nearest integer and \(e(x)=\exp(2\pi i x)\).

**Fourier bound.** For any real array \(\theta\) on the physical labels, the random reading \(L\) satisfies, with absolute positive constants,
\[
 \left|\mathbb E e(\langle\theta,L\rangle)\right|
 \le e^{-c a}+e^{-c'n}
   +\exp\left(-c'n^2\sum_{x,y,z,l}\|\theta_{xyzl}\|^2\right).
\]
In particular if \(a\ge\sqrt{n/2}\) and a nonzero real mark \(f\) has \(m\) nonzero coordinates, every atom of \(\langle f,L\rangle\) has probability \(O(1/(n\sqrt m))\), uniformly in the magnitudes and signs of \(f\). All constants may be enlarged to include small widths.

## A linear estimate

For a real matrix \(D\) of any rectangular size and an independent ternary vector \(\xi\),
\[
  \mathbb E\min\left(1,\sum_i\|(D\xi)_i\|^2\right)
  \ \ge c\min\left(1,\sum_{ij}\|D_{ij}\|^2\right).
\]
The assertion continues to hold with arbitrary integer repeat counts on the output rows. No independence of the coordinates of the output is assumed.

To see this, center all matrix entries modulo one. Put \(t_i=\sum_j D_{ij}^2,\ S_i=\|(D\xi)_i\|^2,\ S=\sum S_i\) and \(T=\sum_i\min(1,t_i)\). The one-variable characteristic function is \((1+2\cos 2\pi x)/3\), of absolute value at most \(e^{-c\|x\|^2}\).
Consequently \(2\pi^2\mathbb E S_i\ge1-e^{-ct_i}\). The second and fourth moments of the lifted real sum give \(\mathbb E S_i\le C\min(1,t_i)\) and \(\mathbb E S_i^2\le C\min(1,t_i^2)\), by independence, zero means and the bound \(S_i\le1/4\). Cauchy–Schwarz gives \(\mathbb E S^2\le CT^2\). Unless \(T=0\), a second application yields
\[
 \mathbb E\min(1,S)\ge \mathbb E\frac{S}{1+S}
 \ \ge\ \frac{(\mathbb E S)^2}{\mathbb E S+\mathbb E S^2}
 \ \ge\ c\min(1,T).
\]
This proves the assertion. Equivalently, averaging \(\exp(-c_0 S)\) costs at most \(\exp(-c_1\min(1,T))\) for a positive \(c_1\) depending only on the fixed \(c_0>0\).

## A square calculation

Write the four tables in cyclic order as \(A_{xit}, B_{yis}, C_{zjs}, D_{ljt}\). Given \(B,C,D\), average \(A\). The absolute characteristic function is bounded by the expectation over the remaining tables of
\[
 \prod_{i,t}\exp(-c\sum_x\|M_{it,x}\|^2),\quad
 M_{it,x}=\sum_{j,s,y,l} B_{yis}D_{ljt} G_{js,xyl},\quad
 G_{js,xyl}=\sum_z\theta_{xyzl}C_{zjs}.
\]
Partition the \(a\)-by-\(b\) cells into \(b\) matchings of size \(a\), using cyclic offsets. Apply the arithmetic-geometric mean inequality to the \(b\) products, each raised to the power \(b\). In a matching the \(B\) and \(D\) slices are disjoint, so the terms are independent *conditional on the entire \(C\)*. They have the same conditional law.
This leaves the bound
\[
 \mathbb E_C\left(\mathbb E_{B,D}
  \exp(-cb\sum_x\|M_{it,x}\|^2)\right)^a.
\]
Apply the linear estimate to the \(D\) variables, with \(b\) identical copies of each row, and then to the \(B\) variables in the resulting clipped sum of squared distances. Explicitly the first coefficient array is \(\sum_{ys}B_{yis}G_{js,xyl}\) indexed by \(x,j,l\), and the second is \(G\) itself. The loss in the expectation from one is at least \(c\min(1,b\sum\|G\|^2)\). Raising to power \(a\) therefore gives at most
\[
 e^{-c a}+\exp(-c n\sum\|G\|^2).
\]
There are \(n\) independent \(C\) slices at \((j,s)\). Apply the same linear estimate in each slice, repeating every output row \(n\) times. Multiplication yields
\(\exp(-c'n\min(1,n\sum\|\theta\|^2))\) for the expectation of the second term. Splitting according to the minimum proves the stated Fourier estimate.

## Point probabilities and joint observations

For an integer mark apply Fourier inversion over the unit interval to \(\theta=t f\). Hölder on the \(m\) nonconstant factors bounds the integral of the Gaussian term by
\[
 \int_0^1\exp(-c'n^2 m\|x\|^2)\,dx\le \frac C{n\sqrt m}.
\]
Multiplication by a nonzero integer preserves uniform measure modulo one. At balanced widths the two exponential remainders are absorbed since \(m\le n^4\). For a real mark, take the finite rational span of its entries, choose a rational linear functional to the rationals nonzero on every nonzero entry, then clear denominators. Every nonempty original level set is contained in one level set of this integer mark, with the same support size. The argument works for complex marks as well.

For \(r\) independent integer marks, take \(r\) linearly independent columns of their coefficient matrix and retain just these in the Gaussian term. The resulting nonsingular integer matrix sends Haar probability on the torus to Haar probability. Thus every joint point has probability at most
\[
 e^{-ca}+e^{-c'n}+(C/n)^r.
\]
If one can take \(k\) disjoint bases of columns, Hölder across those bases gives \((C/(n\sqrt{k}))^r\) in the last term. The two remainders still enter just once.

The scale \(1/n\) at \(m=1\) is necessary for the largest atom. For a coordinate mark the \(n^2\) summands are pairwise uncorrelated, including when they share some but not all entries. Their variance sum is at most \(n^2\). A fixed positive fraction of the mass lies on the \(O(n)\) integers of absolute value at most \(2n\). The same argument gives a matching lower scale for any sign mark on \(m\) coordinates, since different external coordinates also have zero covariance. This is a statement about the largest atom. It need not name the atom at zero.

This is an elementary written proof, independent of the arithmetic and price suppliers. It controls marks fixed before drawing the tables. A mark chosen after seeing them is a different random variable.
