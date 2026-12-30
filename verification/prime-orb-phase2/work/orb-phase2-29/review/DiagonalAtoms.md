# Small diagonal minors on a single random signed network

Use the balanced saturated independent ternary law of [Atoms](../Atoms.md). Put \(n=2^w\) and let \(a\le b\le2a\), \(ab=n\), be the two bond sizes. For **any** nonzero real polynomial \(P\) in the \(n^4\) physical entries of total degree at most \(D\), \(1\le D\le a\), the random network \(Y\) satisfies
\[
 \Pr\{P(Y)=0\}\le q_D:=\min\left(1,(C D^3/n)^{1/2^{4D}}\right).
\]
There is no height or sparsity restriction. In particular \(q_D\to0\) for fixed \(D\), and even when \(D\le(1/4-\epsilon)\log_2\log n\). This is an elementary bound, with no claim of optimal decay.

Let \(h\ge1\) be the true degree, the constant case being immediate. Choose physical cells \(q_1,\dots,q_h\), with repetitions allowed, on whose basis vectors the polarization \(\Phi\) of the leading part is nonzero. In each edge reserve \(h\) disjoint sets of \(m=\lfloor a/h\rfloor\) indices. Use the \(4h\) subarrays as in [Diagonal](Diagonal.md), but in slot \(i\) keep just the slice of each subarray belonging to the corresponding physical letter of \(q_i\). Take two independent copies of the entries in each such group, keeping the entire complement fixed. The probability that **all** \(2^{4h}\) corners of this box satisfy \(P(Y)=0\) is at least \(\Pr(P(Y)=0)^{2^{4h}}\). Indeed at each doubling step condition on all variables other than the next group and use \(\mathbb E Z^2\ge(\mathbb E Z)^2\) for the preceding joint conditional probability \(Z\).

On this event the alternating sum of values is zero. Every term not using each of the \(4h\) groups vanishes in this sum, so every surviving term uses each group exactly once. Disjoint edge labels force each surviving network contraction to use a single slot, and all lower-degree terms disappear. The alternating sum equals
\[
 h!\,\Phi(e_{q_1},\ldots,e_{q_h})\prod_{i=1}^h Z_i ,
\]
where \(Z_i\) is the scalar contraction on slot \(i\) with independent differences of ternary entries. This uses the top degree in the ambient table variables before any reduction on the ternary grid.

Each \(Z_i\) vanishes with probability at most \(C/m^2\). The [Fourier argument](../Atoms.md) applies unchanged with a different absolute constant. Each difference is centered and bounded with characteristic function the squared modulus of the ternary one, and the linear estimate there applies directly by concatenating the two coefficient matrices with opposite signs. With \(m^2\) in place of \(n\), integration gives \(C/m^2+O(e^{-cm})\le C'/m^2\). The union bound over \(h\) slots and \(m\ge a/(2h)\) now prove the result.

## Matrix consequence

Let \(P\) be any polynomial matrix of degree at most \(d\), including inhomogeneous matrices, and \(R=\mathop{\mathrm{rank}}\nolimits P(X)>0\). Restrict once to \(R\) independent columns at \(X\). Choose a positive integer \(L\) with \(dL\le a\). On independent draws, let \(\rho_r\) be the restricted vertical stack rank of the actual matrices \(P(Y_i)\). Then
\[
 \rho_r\ \text{stochastically dominates}\
 \min\!\left(R,L\,\mathop{\mathrm{Bin}}\nolimits(r,1-q_{dL})\right).
\]
In fact restrict the next test further to the current kernel. Its target is injective there. Choose a minor of size the smaller of \(L\) and the remaining dimension, nonzero at \(X\). Its determinant is a nonzero polynomial of degree at most \(dL\), so conditionally the stack gains at least that size with probability at least \(1-q_{dL}\). Count a full space as a success from then on. Iterating conditional probability, or thinning the successes by fresh independent uniforms, proves the bound.

In particular for \(R\le L\) the chance of any deficit after \(r\) readings is at most \(q_{dL}^{\,r}\). This version is useful for small output ranks and arbitrary polynomial coefficients. The [large-rank comparison](Diagonal.md) is uniform over all matrix sizes and shows why a degree-independent small deficit for one draw cannot hold at arbitrarily large ranks.
