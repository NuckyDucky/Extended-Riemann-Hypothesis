# Ternary separators for invariant random lists

Private written argument. Put \(n=2^w\), \(N=n^4\), and \(X_{pqrz}=[p=r][q=z]\). Let \(t=(t_1,\ldots,t_m)\) be any list of integer arrays on these \(N\) coordinates, with
\[
 D(t)=\sum_{j=1}^m\frac12\log_2\left(2\pi e\left(\frac1{12}+\frac{\|t_j\|_2^2}{4}\right)\right).
\]
Assume the random list law is jointly invariant under independent signed permutations on the first two physical labels, applied in common to the whole list. No independence between columns is required. For \(0\le D_0<N\),
\[
 \Pr(\text{no ternary separator})\le
 \Pr(D(t)>D_0)+
 2\exp\left(-\frac{3(n^2-\sqrt{D_0})}{8n}\right).
\]
A ternary separator has entries in \(\{-1,0,1\}\), annihilates the entire list and pairs nontrivially with \(X\). The selection can depend on the list. This theorem has no bound on the size of a common menu.

## Entropy controls the codimension

For a fixed list, let \(A\) be the real span of its ternary annihilators, \(H=A^\perp\). For a uniform binary \(x\) in \(N\) coordinates let \(Y_j=\langle x,t_j\rangle\). Each fiber of \(Y\) lies in a translate of \(A\) since the difference of two binary vectors in that fiber is a ternary annihilator. Any affine subspace of dimension \(d\) admits an injective projection to \(d\) entries, by choosing pivot rows of a basis matrix. Each fiber thus has at most \(2^{\dim A}\) points. In bits,
\[
 \dim H\le N-H_{\rm ent}(x\mid Y)=H_{\rm ent}(Y)\le \sum_j H_{\rm ent}(Y_j)\le D(t).
\]
For the last bound add independent uniform noise on \([-1/2,1/2]\) to each integer variable separately. The resulting differential entropy equals the discrete entropy because the occupied unit intervals have disjoint interiors. Its variance is \(1/12+\|t_j\|_2^2/4\). The Gaussian entropy upper bound follows by comparing to the Gaussian of the same mean and variance, using nonnegativity of relative entropy.

The elementary subset alternative also works. If \(2^s>(s n^2+1)^m\) for some \(s\le N\) and each entry has absolute value at most \(n^2\), pigeonhole on every \(s\)-subset gives a nonzero ternary annihilator supported there. The integer interval for each response has length at most \(s n^2\), even for signed entries. If \(\dim H\ge s\), some \(s\) coordinates project \(H\) onto all of \(\mathbb R^s\), contradicting that annihilator. Thus \(\dim H<s\). The entropy bound saves on the width of the typical response interval.

## Signed permutation matrices in a subspace

Let \(U\) be a \(k\)-dimensional subspace of \(n\times n\) matrices. Let \(\sigma\) be a uniform signed permutation matrix, with underlying permutation and \(n\) signs all independent. A pivot set of \(k\) entries determines a matrix of \(U\) uniquely. This yields
\[
 \Pr(\sigma\in U)\le
 \frac{\sum_{0\le j\le\min(n,k)}\binom kj 2^j}{2^n n!}.
\]
There is also a bound effective near \(k=n^2\). Call cells outside the pivot set forbidden, and let \(Z\) count the occupied forbidden cells of the underlying permutation. Conditional on that permutation, the fraction of allowed sign patterns is at most \(2^{-Z}\) by the same injectivity.

If there are \(b=n^2-k>0\) forbidden cells, choose one uniformly and force the permutation to occupy it by swapping the image of its row with the current holder of its column. For each chosen cell this gives a uniform permutation conditional on occupying it, since each output has exactly \(n\) preimages. The new count \(Z'\le Z+2\) therefore satisfies
\[
 \mathbb E[Z h(Z)]=(b/n)\mathbb E h(Z')
\]
for any function \(h\), by summing over forbidden cells. With \(g(\lambda)=\mathbb E e^{-\lambda Z}\) this gives
\[
 -g'(\lambda)\ge (b/n)e^{-2\lambda}g(\lambda)\qquad(\lambda\ge0).
\]
Integrating from zero to \(\log 2\) gives
\[
 \Pr(\sigma\in U)\le\mathbb E 2^{-Z}\le e^{-3(n^2-k)/(8n)}.
\]
The case \(k=n^2\) is immediate.

## Applying two independent signed permutations

After regrouping physical labels as \((p,r)\) and \((q,z)\), a random signed relabeling of \(X\) has distribution \(\sigma\otimes\tau\) for independent uniform signed permutation matrices. At a fixed list, the bad target event is precisely \(\sigma\otimes\tau\in H\). Let \(d=\dim H\). For each \(\sigma\) write \(W_\sigma=\{\tau:\sigma\otimes\tau\in H\}\). For any \(s>0\), the span of the \(\sigma\) with \(\dim W_\sigma\ge s\) has dimension at most \(d/s\). Indeed for linearly independent such \(\sigma\), the corresponding subspaces \(\sigma\otimes W_\sigma\) form a direct sum inside \(H\). Use the preceding bound for this span at \(s=\sqrt d\) and for all remaining conditional \(W_\sigma\). If \(d=0\), the event is impossible. Otherwise
\[
 \Pr(\sigma\otimes\tau\in H)\le2e^{-3(n^2-\sqrt d)/(8n)}.
\]
Alternatively, direct pivot projection on \(H\) counts at most \(3^d\) ternary matrices. Each nonzero product has exactly two preimages among signed permutation pairs, differing by simultaneous sign reversal. This gives the alternative bound \(3^d/(2^{2n-1}(n!)^2)\).

The action is orthogonal and preserves the ternary cube. Randomizing the target and keeping the list fixed therefore gives the same averaged failure as keeping the target fixed and randomizing the list. Both its dimension bound and energy are invariant under relabeling. This proves the theorem.

## Consequences

* If all entries have magnitude at most \(n^2\), then \(D(t)\le m(4w+2)\). For \(m\le(1-\delta)n^4/(4w+2)\) the failure probability is at most \(2e^{-3\delta n/16}\).
* If each column has squared norm at most \(C n^6\), then \(D(t)\le m(3w+C')\) with \(C'=\tfrac12\log_2(2\pi e(1/12+C/4))\). For \(m\le (1-\delta)n^4/(3w+C')\) the same bound holds up to the energy failure probability. The [energy estimate](Menus.md#diagonal-and-full-energy) gives that failure probability \(e^{-\Omega(n)}\) for any polynomial number of marginally independent-entry ternary networks at arbitrary saturated splits, even with correlations across columns. The joint law must still have the signed relabeling symmetry for the separator conclusion.
* These results use arbitrary information from the given list. No claim follows about a specific arithmetic selector or a fixed small collection of tests.
