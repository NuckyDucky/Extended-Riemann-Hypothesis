# Integer tests from bounded matrix coefficients

The following statement is for one signed list. Write \(w>0\), let \(t_\ell\) be a binary list of legal terms, put \(g_\ell=\mathop{\mathrm{read}}\nolimits(t_\ell)\), and let \(X\) be the crossed target. Let \(I\) be a finite set and \(J\) any set. Take one common integral array
\[
 A_{ijq},\qquad |A_{ijq}|\le 2^{Ew},\qquad
 \Psi(x)_{ij}=\sum_{q\in\mathop{\mathrm{Quad}}\nolimits(w)} A_{ijq} x_q .
\]
Define \(R\) to be the rational rank of \(\Psi(X)\), and \(\rho\) the rational rank of the vertically stacked matrices \(\Psi(g_\ell)\). Ranks are dimensions of spans of columns. They are finite even when \(J\) is infinite.

## Sufficient condition

Take integers \(b,E\ge0,\ h>0\). If there exists an integer \(s\) with
\[
 0<s\le R,\qquad s\le2^{bw},\qquad (h+b+E+6)\rho\le hs,
\]
then **Separates \((h+b+E)\ t\)** holds. The height is pointwise \(2^{(h+b+E)w}\) on all quadruples. For example, \((d+1)\rho\le ds\) for a fixed positive integer \(d\) permits the fixed height exponent \(d(b+E+6)+b+E\). One can choose \(s=R\) whenever \(R\le 2^{bw}\), in particular whenever \(|I|\le2^{bw}\). No row bound beyond finiteness is needed when a particular \(s\) is supplied.

One can replace \(\rho\) by the sum of the individual ranks in the hypothesis. Indeed each block restriction of a stacked column lies in the corresponding column space. Restricting to all blocks gives an injective linear map from the stacked column space into the product of the individual spaces. Its target has dimension the sum of their dimensions. Shared columns are essential to this comparison.

## Proof

The width estimate gives \(|g_\ell(q)|\le 2^{2w}\) by using the capacity inequality stored in the term. There are \(2^{4w}\) quadruples. Thus \(|\Psi(g_\ell)_{ij}|\le2^{(E+6)w}\).

Choose \(s\) distinct indices \(c_k\in J\) whose columns in \(\Psi(X)\) are rationally independent. Restrict the stacked matrix to these columns. Its rank \(n\) is at most \(\rho\). Because this restriction is finite, its row span has the same dimension \(n\). Choose a basis of this row span among its original integer rows, as in [choose_rows](../../PrimeOrbFibreBasis29.lean). Each basis row has absolute row sum at most \(s2^{(E+6)w}\le2^{(b+E+6)w}\).

Set \(H=2^{hw}\) and \(D=2^{(b+E+6)w}\). Assess each chosen equation on \(\{0,\ldots,H\}^s\). Its outputs lie in an integer interval of at most \(HD+1\) values. If \(n=0\), the empty reading has one possible value and the box has more than one. For \(n>0\), one has
\[
 (HD+1)^n < (H+1)^n D^n \le (H+1)^n H^{s-n}\le (H+1)^s.
\]
Here \(D>1\) and \((b+E+6)n\le h(s-n)\). This explains why the nonstrict hypothesis suffices. The [integer kernel lemma](../../PrimeOrbBox29.lean) yields a nonzero difference \(z\in\mathbb Z^s\), of height at most \(H\), annihilating the basis rows. Consequently it annihilates all original equations. The intermediate row-span argument is rational, yet the input to the counting step is integral with its original bounds.

Since the chosen columns of \(\Psi(X)\) are independent, there is a row \(i\) with \(\sum_k z_k \Psi(X)_{i,c_k}\ne0\). Set
\[
 f(q)=\sum_k z_k A_{i,c_k,q}.
\]
The same row works against every listed reading since all rows of every block were killed. Interchanging the finite sums gives \(\sum_q f(q)x_q=\sum_k z_k\Psi(x)_{i,c_k}\) for all \(x\). Finally \(|f(q)|\le sH2^{Ew}\le 2^{(h+b+E)w}\).

The general argument also works for any finite feature space, any finite family of readings, and any known upper bound \(2^{Bw}\) on entries of the projected list. In that form use \((h+b+B)\rho\le hs\) with \(b+B>0\). The surviving target requires no entry bound.

## Scope and evidence

This is a sufficient criterion once an appropriate array is available. If one is allowed to start with an existing separator, a one-by-one array consisting of that separator already has target rank one and stacked rank zero. Thus one needs an independently specified family with a quantitative gap for the criterion to improve a list theorem. A congruence certificate for a fixed projection must supply the rational rank gap and coefficient bound above, or additional reasoning to obtain them.

[Lean source](../../../../drafts/orb-phase2-29/simultaneous/matrix/PrimeOrbMatrixTest29.lean.txt) and ordered input paths are private. The input evidence records digests of the captured modules. The argument above is written. The Lean draft awaits a guarded check.
