# How much can a fixed linear matrix test detect?

**Written theorem.** Over the rationals, fix \(w\ge1\), put \(n=2^w\), and let \(\Psi\) be *any* linear map from four-index arrays to finite rectangular matrices. Write \(X_{abcd}=[a=c][b=d]\). Let \(R_\pm(\Psi)\) be the largest rank of \(\Psi(L)\) over all legal signed columns at this width, with the split chosen freely. Then
\[
 \boxed{\quad 1+\frac{3w}{5}
 \ \le\ \sup_{\Psi\ne0}\frac{\mathop{\mathrm{rank}}\nolimits\Psi(X)}{R_\pm(\Psi)}
 \ \le\ \frac{81}{16}(394w-198).\quad}
\]
The left side is exact among direct sums of the bit flattenings below. The upper bound applies to **all** linear maps, including maps chosen with very large matrices or very large coefficients. Each unit tensor is a legal column, so the denominator is positive for nonzero maps. At \(w=0\) the ratio is one. Over any infinite field and arbitrary entries the upper factor \(81/16\) drops out. A finite grid of \(s\ge2\) distinct scalars in an infinite field costs \((s/(s-1))^4\). The proof uses no price, patch failure, separation, arithmetic estimate or assumption on entry heights of the linear map.

This result concerns **one common rank ceiling across all legal columns**. A certificate may still choose its rows after seeing the list, exploit relations across the rows or use a nonlinear operation. In particular, a separator itself gives a one-row linear functional on a specified list. The theorem does not deny the existence of such separators.

## The extremal bit flattenings

Split the two labels \(b,d\) after bit \(j\), with prefix of length \(j\). The \(j\)-th flattening has rows \((a,b_{\rm pre},d_{\rm suf})\) and columns \((c,b_{\rm suf},d_{\rm pre})\). It sends \(X\) to a permutation matrix of rank \(n^2\). On a square column with widths \(u,v\), the ranks at \(j=0,w\) are at most \(4^u,4^v\). Moving from either endpoint to \(j\) moves two bits per step. Each moved bit costs a factor at most two by slicing. Thus at \(j\) the rank is at most
\[
 \min(4^{u+j},4^{v+w-j})\le n^2 4^{-|v-j|}.
\]
For any \(v\) set \(u=w-v\) and make each site read its two incident indices in the orders
\[
 a=(i,t),\qquad b=(s,i),\qquad c=(j',s),\qquad d=(t,j').
\]
The faces are equality indicators. At split \(v\) every edge bit occurs once on each side of the matrix. Moving the split by \(h\) steps moves exactly \(2h\) different edge bits to the side of their other occurrence. A matched pair lying entirely on one side contributes rank one, a separated pair contributes rank two. Tensoring proves simultaneous equality at **every** \(j\) for this one legal binary column.

Let \(G_{ij}=4^{-|i-j|}\). Give the endpoints weight four and every interior index weight three. These positive integers \(b_j\) satisfy \(Gb=5\mathbf1\) by the geometric sum. The direct sum with these multiplicities has rank \((3w+5)n^2\) on the target and maximum \(5n^2\) on columns. Any other nonnegative multiplicities \(z\) have \(\max Gz\ge b^\top Gz/\sum b=5\sum z/(3w+5)\), proving optimality within this class.

## A rank calculation at a maximal minor

Temporarily allow arbitrary entries over an infinite field. Put \(R_{u,v}\) for the maximum at split \(u,v\) and \(R=\max R_{u,v}\). The following calculation still holds after restricting the domain of every output matrix or quotienting its range.

Let \(M\) be the matrix output on four local tables and \(r\) its maximum rank at the chosen split. At a maximizing tuple choose \(r\) pivot rows \(I\) and columns \(J\). Perturb each table by an independent scalar variable times a basis vector. Thus the four edge labels occur at the two ends of their edges as independent indices. All larger minors vanish identically. At the pivot the central inverse exists as a formal power series and
\[
 M=M_{:,J}(M_{I,J})^{-1} M_{I,:}.
\]
The case \(r=0\) is immediate. Treat the last two factors as one. Taking the coefficient of the product of the four variables gives a sum of sixteen matrix products \(L_S R_{S^c}\) of inner dimension \(r\), one per subset of the four sites. Each factor depends only on its indicated basis labels. The left side is \(\Psi(e_{abcd})\) times the four edge equality indicators. This is the multilinear version of a rank-method expansion at a generic point. For broader context see [Efremenko, Garg, Oliveira and Wigderson](https://arxiv.org/abs/1710.09502).

For a tensor \(Z\) of auxiliary matrices of size \(D\) on these eight edge ends and four external labels, write \(\nu_S(Z)\) for the rank divided by \(D\) with the labels at sites in \(S\) joining the auxiliary row and all others joining its column. Auxiliary row and column always stay put. Contract by summing the tensor product of each coefficient with the corresponding entry of \(Z\). The rank divided by \(D\) is at most
\[
   r\sum_S\nu_S(Z).
\]
Indeed sandwich the block matrix of \(Z\), tensored with an identity of size \(r\), between the block row of left factors and the block column of right factors, each tensored with the auxiliary identity. This gives the corresponding summand. Normalized cut ranks multiply when taking tensor products on disjoint sets of indices with independent auxiliaries.

## Exterior powers interpolate between the two directions

On \(H_h=\bigwedge^h\mathbb F^n\), use exterior multiplication \(\epsilon_a\) and contraction \(\iota_c\). Define operator blocks
\[
 (E_h)_{ac}=\epsilon_a\iota_c,\qquad (F_h)_{ac}=\iota_a\epsilon_c.
\]
The label transpose of \(E_h\) equals \(I-F_h\), with \(I_{ac}=\delta_{ac}1_{H_h}\). This is the anticommutation step. The two block matrices factor through degrees \(h-1,h+1\), so their normalized forward ranks are at most
\[
 \frac{h}{n-h+1},\qquad \frac{n-h}{h+1}.
\]
Repeat each auxiliary by a suitable number of copies and identify the resulting spaces by fixed bases to a common dimension \(d\), for instance the product of the original dimensions. The identities and normalized bounds survive. On
\[
 \mathcal L=\{-w,-w+2,\ldots,w\},\qquad
 h_\ell=\left\lfloor\frac{(n+1)2^{\ell+1}}{1+2^{\ell+1}}\right\rfloor,\qquad
 K_\ell=E_{h_\ell}-E_{h_{\ell-2}},
\]
one has \(h_{-w-2}=0\) and \(h_w=n\). Consequently \(\sum_\ell K_\ell=I\). The first fraction at \(h_\ell\) is at most \(2^{\ell+1}\), the second at most \(2^{-\ell-1}\). The forward rank of \(K_\ell\) divided by \(d\) is at most \(5\cdot2^\ell/2\). Its reverse rank is at most \(5\cdot2^{-\ell}/2\) because the identity terms cancel. With both physical labels on the same side the bound is one.

## Cancel the powers of two with legal edge labels

Choose \(K_\ell\) on \(a,c\) and \(K_k\) on \(b,d\) independently. Their charges at the four sites are \((\ell,k,-\ell,-k)\). Use signed clockwise currents
\[
 (A,B,-A,-B),\quad A=(\ell-k)/2,\quad B=(\ell+k)/2.
\]
The net outflows are exactly the charges. The alternating widths \(u=|A|,v=|B|\) satisfy \(u+v=\max(|\ell|,|k|)\le w\).

Orient each edge in its current direction. On an edge of dimension \(m\), with tail label \(i\) and head label \(j\), attach an independent matrix unit \(|i\rangle\langle j|\) of size \(m\). The normalized rank is \(1/m\) with tail alone in \(S\), since this is an outer product. With head alone the rank is \(m\) after normalization, since this is a permutation matrix. With both ends or neither the rank is at most one. The product of these four factors cancels the power of two from the two physical pairs on every cut. The sixteen bounds therefore sum to at most
\((1+1+5/2+5/2)^2=49\).

Each equality indicator contracts its two edge ends to an auxiliary identity. Removing those identities gives
\[
 Z_{\ell k}=\sum_{abcd}\Psi(e_{abcd})\otimes (K_\ell)_{ac}\otimes(K_k)_{bd},
 \qquad \mathop{\mathrm{rank}}\nolimits Z_{\ell k}\le49d^2 R_{u,v}.
\]
The matrices now live on one common space, independent of the split. Their sum is \(\Psi(X)\otimes I_{d^2}\). Crucially, the same estimate works on every common restriction and quotient of the original matrices.

## Pack the interior into a linear number of groups

There are \(4w\) ordered pairs on the boundary \(\max(|\ell|,|k|)=w\). For each interior pair put
\[
 t=(w-u-v)/2>0,\qquad U=u+t,\quad V=v+t .
\]
Here \(U+V=w,\ U,V\ge1\). For fixed \(U\) and each \(1\le t\le\min(U,V)\), at most four charge pairs use widths \(U-t,V-t\), since signs of \(A,B\) recover the whole pair.

Fix \(U,V\). An arbitrary scalar linear combination of one unrestricted square from each such distinct width can be represented by **one** legal square of widths \(U,V\). Indeed the disjoint label blocks on the horizontal edges use at most \(\sum_{t\ge1}2^{U-t}\le2^U\) states, and similarly on the vertical edges. Require both incident blocks to agree at each site, and scale one site in each block by the chosen coefficient. Connectivity forces a common block. This packing is performed with unrestricted tables before passing to a finite alphabet.

Process the splits in any order. At stage \(i\) maximize the output rank on the remaining domain and codomain, obtaining \(P_i\) of rank \(r_i\). Restrict to its kernel and quotient by its image. Then \(\sum_i r_i\le R\). To see this, work backwards. A combination of the later outputs realizing the sum of their ranks after this step has a corresponding nonzero minor there. In bases reducing \(P_i\) to an identity block, add an indeterminate times that combination of the original outputs to \(P_i\). The enlarged minor has lowest nonzero coefficient equal to the later determinant times the pivot determinant. Some scalar realizes at least the summed rank. At the start this scalar combination is a legal packed network.

Each charge matrix in the group has rank at most \(49d^2 r_i\) on its current projection and hence on the final one. Restoring domain and range costs at most \(2d^2\sum_i r_i\), once per group. Thus each of the \(w-1\) interior groups costs at most \((4\cdot49+2)d^2R\).

Adding the boundary contribution and dividing by \(d^2\) yields \(196w+198(w-1)=394w-198\). One can save eight per interior group. On its final projection each pivot has been removed. In the corresponding coefficient expansion the empty left set lands in the pivot image and the empty right set vanishes on the pivot kernel. Omitting both removes two from the coefficient 49 before multiplying by four.

## Return to signed entries

For a polynomial of degree at most \(d_0\), the average multiplicity of a nonzero polynomial on a Cartesian grid of \(s\) distinct values per variable is at most \(d_0/s\). Induct on the number of variables, expanding to degree \(j\) in the last variable. At each base point take a lowest-order nonzero Taylor coefficient of the leading coefficient polynomial, of order \(m\). The same Taylor coefficient of the whole polynomial is univariate of degree \(j\). Its multiplicities sum to at most \(j\). The original orders are at most \(m\) plus these multiplicities. Now average, using degree at most \(d_0-j\) in the induction.

Freeze three faces at a maximum. A nonzero maximal minor of size \(r\) has degree at most \(r\) in the remaining face. At rank \(r'\) its vanishing order is at least \(r-r'\), by constant row operations at that point and determinant multilinearity. Hence one choice on the grid retains at least \((1-1/s)r\). Fix it and continue with the other faces. For \(s=3\) the four costs multiply to \(81/16\). This is the only loss for restricting the entries. No digit expansion is needed.

## Checks and scope

The [two product orientations](review/RankBarrier.md) explain the first Clifford calculation and the unequal-weight refinement. [NetworkRank](review/NetworkRank.md) reviews the full network argument with the original finer grid. The upper proof here uses the improved grid and the projection packing argument. Proof status and computational checks are separate. No Lean verification of the full rank theorem is asserted.
