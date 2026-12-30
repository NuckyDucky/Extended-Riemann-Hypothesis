# Full square-network rank barrier

Private written argument. No Lean build. This verifies the proposed lifting, telescoping and flow proof. Let \(n=2^w\), \(X_{abcd}=\delta_{ac}\delta_{bd}\), and let \(\Psi\) be linear from the four-tensor space over an infinite field to arbitrary rectangular matrices. Let \(R\) be the maximum output rank over square-network contractions of four unrestricted tensors with alternating edge dimensions \(2^u,2^v\), for all \(u,v\ge0,\ u+v\le w\). Then

\[
 \mathop{\mathrm{rank}}\nolimits\Psi(X)\le\frac{169}{4}(2w+1)^2 R.
\]

The split is allowed to depend on the two telescoping indices. One cannot silently substitute the maximum at a fixed split. Over characteristic zero, replacing unrestricted tensors by ternary entries costs at most another \(81/16\).

## Coefficient expansion at a pivot

Fix any split. Attach an independent label at both ends of each edge. The four local input spaces have basis indexed by the physical and two incident labels. The four-linear matrix polynomial \(M(T_A,T_B,T_C,T_D)\) is the output of \(\Psi\) on their contraction. On the four basis elements its value is \(Y=\Psi(e_{abcd})\) multiplied by the four equality indicators matching the two labels of each edge.

Choose an input attaining maximum rank \(r\le R\) at this split. If \(r=0\), then \(Y=0\). Otherwise fix \(r\) pivot rows \(I\) and columns \(J\). Replace each input by its chosen value plus \(s_i\) times an arbitrary local direction. Over formal power series in these four scalar variables,
\[
 M=M_{:,J} (M_{I,J})^{-1} M_{I,:}.
\]
This follows from the identically vanishing larger minors over an infinite field and the invertible constant term of the pivot block. The coefficient of \(s_A s_B s_C s_D\) on the left is the value on the four directions alone. Group the two rightmost factors together. For basis directions the resulting identity is \(Y=\sum_{S\subseteq\{A,B,C,D\}} L_S R_{S^c}\), with inner dimension \(r\) and each factor depending only on its indicated labels. Directions outside its set disappear by setting the associated \(s_i\) to zero before extracting the coefficient.

For any block tensor \(Z\) on the four augmented label sets with entries acting on an auxiliary space of dimension \(D\), write \(r_S(Z)\) for its rank with row labels in \(S\) and column labels in \(S^c\), retaining auxiliary rows and columns in place. The contraction \(\sum Y\otimes Z\) has rank at most \(r\sum_S r_S(Z)\) by block multiplication, including \(S=\varnothing\) and the full set.

## Exterior differences

Use the [creation and contraction operators](RankBarrier.md) at each degree on independent summands, amplifying each degree by repetition to a common dimension \(d\) and identifying their spaces by arbitrary fixed bases. Write \(E_h,F_h\) for the resulting block matrices. The label transpose of \(E_h\) is \(I-F_h\). Their normalized ranks are bounded by \(h/(n-h+1)\) and \((n-h)/(h+1)\) respectively. Here \(E_0=0\), \(E_n=I\).

For \(-w\le l\le w\) set
\[
 h_l=\left\lfloor\frac{(n+1)2^l}{1+2^l}\right\rfloor,\qquad
 h_{-w-1}=0,\qquad K_l=E_{h_l}-E_{h_{l-1}}.
\]
Then \(h_w=n\), so \(\sum K_l=I\). Normalized forward and reverse ranks are at most \(1.5\cdot2^l\) and \(3\cdot 2^{-l}\). Indeed \(h_l/(n-h_l+1)\le2^l\), \((n-h_l)/(h_l+1)\le 2^{-l}\), and the two identity terms cancel in the reverse rank. For the exceptional predecessor the two bounds still hold since \(0\le 2^{-w-1}\) and \(n\le2^{w+1}\).

Take \(K_l\) on \(ac\) and \(K_k\) on \(bd\) with independent auxiliaries. For a pair with both labels on the same side, the normalized rank is at most one, since the other side consists only of the auxiliary indices. If \(l,k\) have opposite parity, decrease either one which is above \(-w\) by one. Call the adjusted pair \(L,K\). Relative to these adjusted powers of two the forward and reverse constants for the changed pair become \(3,1.5\) respectively.

## Edge flow and final contraction

Assign clockwise currents on \(AB,BC,CD,DA\) by
\[
 ((L-K)/2,(L+K)/2,(K-L)/2,-(L+K)/2).
\]
The four net outflows are \(L,K,-L,-K\). The magnitudes alternate, and the sum of the two widths is \(\max(|L|,|K|)\le w\). Orient each edge according to its signed current. For an edge of absolute current \(u\), dimension \(b=2^u\), append an independent auxiliary copy of dimension \(b\). For tail label \(i\) and head label \(j\) use the matrix unit \(M_{ij}=|i\rangle\langle j|\). Pairing with edge equality sums to the identity. Its normalized rank is \(1/b\) if the tail alone belongs to \(S\), \(b\) if the head alone belongs to \(S\), and at most one otherwise. Indeed the entry is \(\delta_{i,\text{aux row}}\delta_{j,\text{aux column}}\). The first orientation is an outer product and the reverse a permutation matrix.

Use \(Z\) equal to the tensor product of the two exterior differences and these four edge operators. The normalized ranks multiply under independent tensor products. The edge contribution cancels exactly the factor \(2^{\sum_{i\in S}\mathop{\mathrm{outflow}}\nolimits(i)}\) from the two physical pairs. Summing the remaining constants over all subsets gives \((1+1+1.5+3)^2=169/4\). Pairing with \(Y\) contracts each edge to an auxiliary identity. Removing those identities shows that the rank of \(\sum_{abcd}\Psi(e_{abcd})\otimes(K_l)_{ac}\otimes(K_k)_{bd}\) is at most \((169/4)R d^2\). This is now on a common space independent of the chosen split. Sum over \(l,k\), use the telescoping identities, and divide by \(d^2\). This proves the claimed bound even for \(w=0\).

## Bounded labels

Freeze three inputs at a maximum and vary the fourth. A nonzero maximal minor of size \(r\) is a polynomial of total degree at most \(r\) in that group. On a Cartesian grid of size \(s\) per variable its average order of vanishing is at most \(r/s\). To see this, expand in the last variable of degree \(j\). At each base point choose a lowest-order nonzero Taylor coefficient of the leading coefficient polynomial, of order \(m\). The corresponding Taylor coefficient in the original polynomial is univariate of degree \(j\), so at each last-coordinate point the total order is at most \(m\) plus the univariate order. Average and use induction on the leading coefficient of degree at most \(r-j\). At a point of rank \(r'\), the order of the chosen minor is at least \(r-r'\) by row reduction and multilinearity. Some grid value therefore retains rank at least \((1-1/s)r\). Repeating for each group gives factor \((s/(s-1))^4\) between unrestricted and grid maxima. For \(s=3\) use \(-1,0,1\) in characteristic other than two. This also permits larger grids if wanted.

This bound concerns linear matrix-valued tests with rank as complexity measure. It gives no expansion of \(X\) into a short list and does not apply to unrestricted nonlinear arguments.
