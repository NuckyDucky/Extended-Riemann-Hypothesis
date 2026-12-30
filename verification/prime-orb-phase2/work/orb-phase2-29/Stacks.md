# Testing several columns at once

This is a consequence of the [square rank bound](simultaneous/matrix/Menus.md) or, for general networks, [the cut comparison](GraphRank.md). It applies to arbitrary multilinear matrix maps. All ranks here are exact.

Suppose a random vector \(Y\) in a finite-dimensional vector space over a field, and a fixed target \(X\) in the same space, satisfy
\[
 \mathbb E\mathop{\mathrm{rank}}\nolimits\Psi(Y)\ge p\mathop{\mathrm{rank}}\nolimits\Psi(X)
 \tag{1}
\]
for **every** linear map \(\Psi\) to arbitrary finite rectangular matrices. Here \(0<p\le1\). Fix a \(d\)-linear map \(F\) to matrices, \(d\ge1\), and write \(R=\mathop{\mathrm{rank}}\nolimits F(X,\ldots,X)>0\). Restrict the source of these matrices once to an \(R\)-dimensional subspace on which the target matrix is injective. For \(r\) independent draws form the vertical stack of all
\[
 F(Y_{i_1},\ldots,Y_{i_d}),\qquad 1\le i_1<\cdots<i_d\le r
\]
on the restricted source, and let \(\rho\) be its rank. Then
\[
 \boxed{\qquad\mathbb E(R-\rho)\le R\,\Pr(\mathop{\mathrm{Bin}}\nolimits(r,p)<d).\qquad} \tag{2}
\]
The same bound holds if each new draw satisfies (1) conditionally on the past, with the same lower bound \(p\). No repeated index is needed. For a mixture with a two-point law \(Y=X\) with probability \(p\) and \(Y=0\) otherwise, equality holds. Thus (1) alone cannot improve this tail.

## Proof

After \(j\) draws let \(K_{j,k}\) be the common kernel of all matrices with \(k\) increasing chosen indices among the first \(j\), followed by \(d-k\) target slots. Write \(D_{j,k}=\dim K_{j,k}\). For \(k=0\) the kernel is zero. For \(k>j\) there are no matrices, so \(D_{j,k}=R\).

For \(1\le k\le d\), condition on the first \(j\) draws. Stack the matrices with \(k-1\) increasing indices, a linear slot \(Z\), then \(d-k\) copies of \(X\). Restrict this entire stack to \(K_{j,k}\). At \(Z=Y_{j+1}\) its rank is exactly the drop \(D_{j,k}-D_{j+1,k}\). At \(Z=X\) its kernel is \(K_{j,k}\cap K_{j,k-1}\), so its rank is at least \(D_{j,k}-D_{j,k-1}\). Using (1),
\[
 \mathbb E[D_{j+1,k}\mid Y_1,\ldots,Y_j]
 \le (1-p)D_{j,k}+pD_{j,k-1}.
\]
The subspaces need not be nested in \(k\). Averaging and comparing the recurrence with the last Bernoulli trial proves (2). In particular the same draws advance all \(d\) levels. There is no division of the list into \(d\) independent batches.

## What this excludes

Let \(q=\Pr(\mathop{\mathrm{Bin}}\nolimits(r,p)<d)\). For a menu of maps of degrees at most \(d\) and target ranks \(R_i>0\), the following hold, even with a final choice of map based on the entire list.

* If \(\sum_i R_i q<1\), some single list gives full restricted rank for every map in the menu. Indeed every strict rank drop costs at least one.
* If every list admits a map in a menu of size \(m\) with stack rank at most \(\eta R_i\), for fixed \(0\le\eta<1\), then \(m\ge(1-\eta)/q\) when \(q>0\). Apply Markov's inequality to the relative deficit. At \(q=0\) no such finite menu works.
* When \(d\le rp/2\), \(q\le\exp(-rp/8)\). For example apply Markov to two to the power minus the binomial variable. Its mean is \((1-p/2)^r\), and \(\log(2)/2-1/2<-1/8\).

For the signed square, even the uniform split law yields \(p=1/(2025(w+1))\) for \(w\ge1\). Hence at \(r=2^{\lfloor w/D\rfloor}\), fixed \(D>0\), this excludes a fixed fractional deficiency with a polynomial or singly exponential in \(w\) menu, even using multilinear tests of degree up to \(\lfloor r/(4050(w+1))\rfloor\). The stronger weighted law in [Menus](simultaneous/matrix/Menus.md) is available for \(w\ge12\).

## Polynomial applications and limits

In characteristic zero let \(F\) be the symmetric polarization of a homogeneous matrix polynomial \(P\) of degree \(d\). For any \(d\) distinct indices, inclusion-exclusion applied to \(P(\sum_{i\in S}Y_i)\) over subsets of these indices gives \(d!F\) on the chosen inputs. Thus if we stack the evaluations of \(P\) on all subset sums of size at most \(d\), their common kernel is contained in that from (2). The same conclusion holds for the stack over the full linear span of the columns.

For an inhomogeneous polynomial of maximum degree \(d\), homogenize to \(\widetilde P(Z,t)\), with a new target \((X,1)\). At each replacement step use **both** \((Y,0)\) and \((0,1)\) as alternative entries of the stack. This costs no loss in \(p\). For a linear map \(L\) on this enlarged space, let \(K=\ker L(0,1)\). The expected stacked rank is
\[
 \mathop{\mathrm{rank}}\nolimits L(0,1)+\mathbb E\mathop{\mathrm{rank}}\nolimits(L(Y,0)|_K)
 \ge\mathop{\mathrm{codim}}\nolimits K+p\mathop{\mathrm{rank}}\nolimits(L(X,1)|_K)
 \ge p\mathop{\mathrm{rank}}\nolimits L(X,1).
\]
The same argument works on every current kernel. Use it in the recurrence and then apply polarization.

The stack over evaluations of \(P\) on the linear span suffices, since \(P(\lambda Z)\) at \(d+1\) different \(\lambda\)'s gives all homogeneous parts on \(Z\) by interpolation. It even suffices to include these scalar multiples of the subset sums of at most \(d\) distinct draws. After removing the constant slots the mixed evaluation is the polarization of the corresponding homogeneous part up to a nonzero binomial factor.

The conclusion concerns a **common kernel**, or an equivalent vertical stack. It does not bound the rank on just one individual sum from below by that stacked rank. For example a matrix with one row can take many independent row values while its individual rank never exceeds one. Moreover the full span may include sums of arbitrarily many signed columns with unbounded coefficients. Using those sums as actual inputs to a height-limited certificate would require a separate argument.
