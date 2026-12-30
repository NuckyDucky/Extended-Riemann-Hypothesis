# Aligning consecutive exterior degrees

This is a written refinement of [SignedRank](SignedRank.md) and [RankPacking](../../review/RankPacking.md). It applies over every infinite field. For degrees \(h\le k\), write \(H_h=\bigwedge^h \mathbb F^n\) and use the exterior monomial bases. Put \(a=\dim H_h,\ b=\dim H_k\). On each space let
\[
 E^{(h)}_{ij}=\epsilon_i\iota_j,\qquad F^{(h)}_{ij}=\iota_i\epsilon_j,
\]
where \(\epsilon_i\) is left exterior multiplication and \(\iota_i\) the adjoint coordinate contraction. Both are block matrices with labels \(i,j\) in \([n]\). Their usual forward rank bounds divided by the auxiliary dimension are \(e_h=h/(n-h+1)\) and \(f_h=(n-h)/(h+1)\). Reversing the labels in \(E^{(h)}\) gives \(I-F^{(h)}\).

There exist amplifications and identifications in a common dimension \(D\) with
\[
 \frac{\mathop{\mathrm{rank}}\nolimits(E^{(k)}-E^{(h)})}{D}\le e_k,\qquad
 \frac{\mathop{\mathrm{rank}}\nolimits(F^{(k)}-F^{(h)})}{D}\le f_h .
\]
The same identifications can be chosen for **all consecutive pairs** of a given increasing sequence. The second inequality controls the reverse flattening of the difference of the two \(E\)'s. The single-space comparison by the triangle inequality would use \(e_h+e_k\) and \(f_h+f_k\), respectively.

## Constructing the isomorphism

Use an amplified map
\[
 T=\sum_{|\Delta|=k-h}\epsilon_{\Delta}\otimes U_\Delta :
 H_h\otimes\mathbb F^b\otimes\mathbb F^{2^n}\longrightarrow
 H_k\otimes\mathbb F^a\otimes\mathbb F^{2^n}.
\]
Here \(\epsilon_\Delta\) multiplies by the exterior basis monomial indexed by \(\Delta\), with its fixed ordering. The last auxiliary has basis indexed by subsets of \([n]\). For each \(j\in[b]\), \(i\in[a]\), and subset \(L\), take independent scalar indeterminates \(z_{\Delta,i,j,L}\) and put
\[
 U_\Delta(e_j\otimes e_L)=
 \sum_i z_{\Delta,i,j,L}\ e_i\otimes e_{L\triangle\Delta}.
\]
A transition from an \(h\)-subset \(A\) to a \(k\)-subset \(B\) has \(B=A\sqcup\Delta\). It preserves the subset \(Z=A\triangle L\), since \(B\triangle(L\triangle\Delta)=Z\).

At fixed \(Z\), the matrix has \(ab\) rows indexed by \((B,i)\), and \(ab\) columns indexed by \((A,j)\). An entry is nonzero exactly if \(A\subseteq B\). Every nonzero entry within this block uses a different indeterminate, up to its exterior sign. Indeed \(Z,L\) determine \(A\), and then \(\Delta\) determines \(B\). This bipartite graph is regular of positive degree, since the row degree \(b\binom{k}{h}\) and column degree \(a\binom{n-h}{k-h}\) are equal. Any set of columns has at least as many neighbors by counting incident edges. Hall's theorem supplies a perfect matching. In the determinant the resulting monomial occurs only once and has coefficient \(1\) or \(-1\). Each block determinant is therefore nonzero. Their product is nonzero despite reuse of variables **between** blocks. An infinite field admits one simultaneous specialization making \(T\) invertible.

## Which inclusions are needed

Write \(\widehat T=I_n\otimes T\), with the label unchanged. The column space of \(E^{(h)}\) lies in the image of \(v\mapsto(\epsilon_i v)_i\) from degree \(h-1\). Since each \(\epsilon_\Delta\) commutes with every \(\epsilon_i\) up to the same sign \((-1)^{k-h}\), multiplication by \(\widehat T\) carries this column space into the corresponding image at degree \(k\). For \(h=0\) the source is zero. Therefore the columns of \(E^{(k)}-\widehat T E^{(h)}\widehat T^{-1}\) are all in a space of dimension at most \(e_k D\).

Take ordinary **full** transposes in the exterior monomial bases. The full transpose of the block matrix \(F^{(j)}\) is itself, and \(T^\top\) is a sum of products of \(k-h\) contractions tensored with the \(U_\Delta^\top\). Each product commutes up to sign with every \(\iota_i\). The columns of \(\widehat T^\top F^{(k)}\) therefore lie in the image of \(v\mapsto(\iota_i v)_i\) from degree \(h+1\), as do the columns of \(F^{(h)}\widehat T^\top\). For \(k=n\) the first term is zero. Applying this to the full transpose of \(F^{(k)}\widehat T-\widehat T F^{(h)}\) proves the reverse bound. Right multiplication by \(\widehat T^{-1}\) preserves rank. This avoids any assumption that \(T^{-1}\) itself has a simple contraction formula.

For a chain of degrees choose \(D\) divisible by \(2^n\dim H_h\dim H_k\) for each consecutive pair. Repeat the corresponding map enough times for this dimension, and start with an arbitrary identification of the first amplified space with \(\mathbb F^D\). Transport the identification along each next map. The bounds are unchanged under simultaneous auxiliary conjugation. Under these identifications the differences telescope between the zero matrix and block identity. Repeated degrees may use the identity isomorphism.

## A bound with linear coefficient 124

For \(w\ge12\) let \(W=w-4\). Use the charges \(\ell=\pm(W-4m)\) for \(0\le m\le\lfloor W/4\rfloor\). Treat a duplicated zero as one charge. Write \(z_\ell\) for the exterior threshold between \(\ell\) and its successor. For each ordinary gap take the geometric midpoint \(z_\ell=2^{(\ell+\ell')/2}\). In the gap immediately below \(W\) use \(2^{W-1}\), and in the gap immediately above \(-W\) use \(2^{-W+1}\). Before the first charge use degree zero and after the last use degree \(n\), corresponding to threshold \(2^w\). As in [SignedRank](SignedRank.md) the threshold \(z\) gives degree \(\lfloor(n+1)z/(1+z)\rfloor\), with \(e\le z,\ f\le1/z\).

For a charge \(\ell\), write \(z_-,z_+\) for its preceding and following thresholds, taking \(2^{-w}\) before the first. The sum of the four normalized cut constants for this opposite pair is at most
\[
 c(\ell)=2+2^{-\ell}z_++2^\ell/z_- .
\]
This uses the aligned exterior differences proved above. The four membership choices include two with both labels on one side, each costing at most one. Thus \(c(\pm W)\le20,\ c(\pm(W-4))\le14\), and all remaining charges cost at most \(10\) except when \(W\equiv3\pmod4\), in which case \(c(\pm3)\le14\) by the central gap of six. For \(W\equiv1\pmod4\) the two central charges have \(c(\pm1)\le8\). For two opposite pairs the product \(c(\ell)c(k)\) bounds the sum of all sixteen normalized cut ranks after transporting the charges.

Use bins as in [RankPacking](../../review/RankPacking.md). For charge pair \((\ell,k)\) write \(L=\max(|\ell|,|k|)\), \(b=\min(|\ell|,|k|)\), and \(u=|\ell-k|/2,\ v=|\ell+k|/2\). Assign the pair to \(j=u+(w-L)/2\), so \(j=(w\pm b)/2\). Its relative load in each of the two dimensions \(2^j,2^{w-j}\) is \(2^{-(w-L)/2}\), with at most four pairs for each \(j,L\).

At each bin put all \(L=W\) pairs together, using at most \(4/4=1\) load. For the inner pairs put **three copies of each pair** in another group. This fits because
\[
 3\sum_{m\ge1}4\cdot 2^{-(4+4m)/2}=1 .
\]

Process each group by the projected rank argument. On the final projection both the empty-set and full-set terms of each Schur expansion vanish. One factors through the pivot image and the other vanishes on the pivot kernel. Each had normalized allowance one. If one pair is repeated \(t\) times and has cut allowance \(C\), its final projected rank divided by the exterior dimension is bounded by
\[
 (C-2)\min_i r_i\le \frac{C-2}{t}\sum_i r_i ,
\]
where \(r_i\) are the successive projected ranks at these copies. Restoration costs at most \(2\sum_i r_i\) for all the pivots. Since each entire group has \(\sum r_i\le R\), a uniform allowance \(C\) within a group gives cost at most \((2+(C-2)/t)R\). This charges the output tensor just once per distinct pair. Repeating a split in the packing is legal because it uses separate disjoint summand labels.

For \(b<W\) write \(C_b\) for the bound on the single-label-pair cost \(c(\pm b)\). The outer group costs at most \(20C_bR\) and the inner group costs at most \((2+(14C_b-2)/3)R\). Thus each bin costs at most \(248R\) for \(C_b=10\), \(347R\) for \(C_b=14\), or \(199R\) for \(C_b=8\). At \(b=W\) there is no inner group, and the bin costs at most \(400R\).

Count one bin for \(b=0\) when present and two for each positive \(b\). Relative to \(248R\) per bin, the two \(b=W\) and the two \(b=W-4\) bins together add at most \(2(400-248)+2(347-248)=502\) units of \(R\). For residue one the two central bins save \(2(248-199)=98\) units. For residue three they cost at most \(2(347-248)=198\) additional units. This gives the following bounds.

| \(w\bmod4\) | Number of bins | Additive constant beyond \(124w\) |
| --- | --- | --- |
| \(0,2\) | \(w/2-1\) | \(502-248=254\) |
| \(1\) | \(w/2-1/2\) | \(502-124-98=280\) |
| \(3\) | \(w/2-3/2\) | \(502-372+198=328\) |

Consequently for \(w\ge12\),
\[
 \boxed{\mathop{\mathrm{rank}}\nolimits\Psi(X)\le (124w+328)R.}
\]
This estimate and the small-width alternatives in [RankPacking](../../review/RankPacking.md) may be minimized. The finite-grid multiplier remains \((s/(s-1))^4\) for \(s\ge2\). This is a constant improvement only. No change to the quantifier order of the theorem is made.

[TransferCheck.py](TransferCheck.py) checks the scalar costs and the two edge loads from \(w=12\) to \(w=256\) with exact rational arithmetic. These finite checks are separate from the written argument.
