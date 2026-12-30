# A rank barrier with arbitrary cost ratio

Private mathematical argument, without a Lean build. Work over any infinite field. Let \(\Psi\) be a linear map from four tensors of side \(n>0\) to arbitrary rectangular matrices. Write \(p,q\) for the respective maximum output ranks on inputs \(U_{ab}V_{cd}\) and \(A_{ad}B_{bc}\), with factors unrestricted. For \(X_{abcd}=\delta_{ac}\delta_{bd}\) one has

\[
 \mathop{\mathrm{rank}}\nolimits\Psi(X)\le\min\{n^2\min(p,q),\,8n\sqrt{pq}\}.
\]

The first bound follows by expanding into elementary tensors. It handles zero ranks. Relabel \(b,d\) so \(p\ge q>0\). Set \(x=\sqrt{q/p}\). The first bound suffices if \(x<1/n\).

## The common projection

Choose maximizing outputs \(P,Q\) for the two cuts. Restrict the common domain to \(\ker P\cap\ker Q\), then project the codomain modulo \({\rm im}\,P+{\rm im}\,Q\). Recovering the original rank costs at most \(2(p+q)\). On this projection, write \(Y_{abcd}\) for the image of the elementary tensor.

For the first cut take bases putting \(P=\mathop{\mathrm{diag}}\nolimits(I_p,0)\), from maximizers \(U_0,V_0\). The matrix polynomial
\[
 \Psi((U_0+sU)\otimes(V_0+tV))
\]
has all minors of order \(p+1\) identically zero. Its upper left \(p\)-square block has a formal power series inverse. Thus its lower right block is the lower left times this inverse times the upper right. Both off-diagonal blocks have constant term zero. The coefficient of \(st\) in the lower right is the sum of the two products of first derivatives in opposite orders, with inner dimension \(p\). This lower right is the domain restriction to \(\ker P\) followed by projection modulo \({\rm im}\,P\). Passing to the stronger common projection and taking elementary \(U,V\) proves
\[
 Y_{abcd}=R_{ab}S_{cd}+T_{cd}W_{ab}.
\]
The second cut similarly gives two products in orders \(ad,bc\) and \(bc,ad\), each with inner dimension \(q\).

## Exterior auxiliaries

Choose \(1\le h\le n\) and put \(H=\bigwedge^h \mathbb F^n\), \(D=\dim H\). Write \(\epsilon_a\) for exterior multiplication and \(\iota_c\) for contraction by a dual basis vector. Consider block matrices, with label row \(a\) and column \(c\), of operators on \(H\)
\[
 E_{ac}=\epsilon_a\iota_c,\qquad F_{ac}=\iota_a\epsilon_c,\qquad I_{ac}=\delta_{ac}\,1_H.
\]
The ranks divided by \(D\) are at most
\[
 e=\frac h{n-h+1},\qquad f=\frac{n-h}{h+1}
\]
for \(E,F\) respectively. Indeed they factor through exterior degrees \(h-1,h+1\). Transposing **labels only** sends \(E\) to \(I-F\) and \(F\) to \(I-E\) by the exterior anticommutation relation.

Use two independent copies on \(ac,bd\), writing \(\tau_1,\tau_2\) for their respective label reversals. Define
\[
 C=E\otimes I+I\otimes E-E\otimes F-F\otimes E .
\]
Direct substitution gives
\[
 \tau_1\tau_2 C=C,\quad
 \tau_1(I\otimes I-C)=\tau_2(I\otimes I-C)
 = F\otimes I+I\otimes F-F\otimes F-E\otimes E.
\]
In orders \(ab|cd,cd|ab\) the rank of \(C\) is at most \(D^2(2ne-e^2)\). Its image lies in the sum of the two subspaces with one factor in \({\rm im}\,E\), whose intersection has dimension \((\mathop{\mathrm{rank}}\nolimits E)^2\). Here \(2nz-z^2\) increases on \([0,n]\). In orders \(ad|bc,bc|ad\) the complementary tensor has rank at most \(D^2(2nf-f^2+e^2)\), using the analogous sum for \(F\) and the last \(E\otimes E\) term. Reordering the label pairs within rows or columns has no cost.

Contract \(C\) against the first product decomposition of \(Y\) and its complement against the second, summing the tensor products of the matrix entries \(Y_{abcd}\) and the auxiliary operators. For example the term with \(R_{ab}S_{cd}\) equals the block matrix for \(C\) tensored with the identity of size \(p\), multiplied on the left and right by the horizontal and vertical block concatenations of \(R_{ab},S_{cd}\) tensored with the auxiliary identity. This costs at most \(p\) times that block rank. The total contraction is the projected \(\Psi(X)\) tensored with the identity of dimension \(D^2\). Dividing by \(D^2\) and restoring the projection cost bounds the original rank by
\[
 2(p+q)+4n(pe+qf)-2(p-q)e^2-2q f^2 .
\]

## Rounding pays the projection cost

Set \(h+\theta=(n+1)x/(1+x)\) with integral \(h\) and \(0\le\theta<1\). Then \(1\le h\le n\), \(e\le x\), \(f\le1/x\), and
\[
 2\sqrt{pq}-(pe+qf)
 =p(1+x)\left(\frac{\theta}{n-h+1}+\frac{x(1-\theta)}{h+1}\right).
\]
Since \(x\ge h/(n-h+1)\), the parentheses are at least \(h/((h+1)(n-h+1))\ge1/(2n)\). The saving after multiplication by \(4n\) is at least \(2p(1+x)\ge 2(p+q)\). This proves the stated bound.

The original equal-weight Clifford argument also checks. In characteristic zero, use \(\gamma_a=\epsilon_a+\iota_a\) on the full exterior algebra and \(G_{ac}=\gamma_a\gamma_c\). Its label transpose is \(2I-G\), with rank of \(G\) at most the auxiliary dimension. The proposed \((G\otimes I+I\otimes G-G\otimes G)/2\) is fixed under both label reversals together, and either single reversal gives the complement. The same image intersection saves one auxiliary unit per product and yields \(4n(p+q)\) including projection. Fixed exterior degree above permits unequal costs and works also in characteristic two over an infinite field.

## Scale check

For \(n=k\ell\), split \(b=(b_1,b_2),d=(d_1,d_2)\) into \(k,\ell\) labels. Flatten with rows \((a,b_1,d_2)\) and columns \((c,b_2,d_1)\). The output on \(X\) is a permutation matrix of rank \(n^2\). On first-cut products the rank is at most \(\ell^2\) by the two factors, attained by full rank choices. On the second cut the maximum is \(k^2\). Thus \(n\sqrt{pq}\) is attained without a constant loss for these ratios. The result concerns linear matrix-rank tests of unrestricted products, independent of entry heights. It does not construct a decomposition of \(X\).
