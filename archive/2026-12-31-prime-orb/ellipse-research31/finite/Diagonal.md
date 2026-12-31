# Diagonal refinement and a sublinear period loss

Written proof. The row transformation and reflection strategy were shared by the lead and the geometry researcher. The independent Fourier argument below uses only finite additive characters.

## Sharp constants for all periods starting at 2, 3, 4, or 5

Inside the common ellipse of [Review](../../digest31-review/Review.md) put \(j=(r+s)/2\). The two surviving parity classes correspond exactly to all odd \(j\) and arbitrary integral \(s\), with sign \((-1)^s\). Indeed \(r=2j-s\) gives \(r-s=2(j-s)\), which is two modulo four for even \(s\) and zero for odd \(s\) precisely when \(j\) is odd. Then
\[
 n=j^2+(3s^2-js)/2,\qquad 24n=(6s-j)^2+23j^2.
\]
Reflection through the origin removes the factor two when restricting to positive \(j\). Rows with \(3\mid j\) vanish by \(s\mapsto j/3-s\), an odd reflection that preserves \(n\). Every other row contributes in modulus at most \(c\). To see this, first take any additive Fourier character of exact conductor \(d\mid c\), \(e_d(a n)\) with \(\gcd(a,d)=1\). Translation of \(s\) by \(d\) changes \(n\) by \(d(6s+3d-j)/2\). For \(d\) odd the sign reverses, and for \(d\) even the character reverses since \(a,j\) are odd. Hence each Fourier mode has zero sum on a full \(2d\)-period, and the original weight has zero sum on a full \(2c\)-period. Use the shorter remainder or its complement.

If \(3\nmid c\), the bound on each surviving row improves to \(\lceil 2c/3\rceil\). Choose the odd integer \(\lambda=(j\pm2c)/3\). Under \(s\mapsto\lambda-s\) the norm changes by \((\lambda-2s)(3\lambda-j)/2\), a multiple of \(c\), and the sign reverses. The actual nonempty interval \([a,b]\) is obtained from a real interval centered at \(j/6\), so \(|a+b-j/3|<1\). Its reflection is shifted by the integer \(\lambda-a-b\), of absolute value at most \(\lceil2c/3\rceil\). The overlapping part is stable under the reflection and cancels.

Let \(T=\sqrt{24X/23}\). The number of positive \(j\le T\) coprime to 6 is at most \((T+2)/3\), by counting the residues 1 and 5. Consequently
\[
 \left|\sum_{n\le X}a(n)h(n)\right|
 \le c\sqrt X\left(\frac{\sqrt{24/23}}{3}+\frac{2}{3\sqrt X}\right).
\]
The coefficient of \(c\sqrt X\) is therefore at most the following sharp constants in the indicated ranges.

| Period restriction | Constant | Large \(X\) starts | Equality \((c,X)\) |
|---|---:|---:|---:|
| \(c\ge2\) | \(1/\sqrt2\) | 8 | (2,2) |
| \(c\ge3\) | \(1/\sqrt3\) | 8 | (3,3) |
| \(c\ge4\) | \(\sqrt3/4\) | 52 | (4,3) |
| \(c\ge5\) | \(\sqrt3/5\) | 12,736 | (5,3) |

[Diagonal.py](Diagonal.py) checks the four large-range inequalities by exact squaring and the smaller cutoffs directly. For each \(c<128\) sum the absolute signed residue totals, and for all \(c\ge128\) use the total unrestricted variation with comparison value 128. The coefficients are computed by the quadratic formula with repeated roots treated separately in [Sharper.py](Sharper.py). [Diagonal.json](Diagonal.json) records the cases and equality points. Equality follows by choosing the signs of the residue totals.

## A separable representation

Let \(\chi_{12}\) be zero on nonunits, +1 on \(\pm1\bmod12\) and −1 on \(\pm5\bmod12\). For fixed positive \(j\) coprime to 6 the map \(s\mapsto y=|6s-j|\) bijects integers with positive integers coprime to 6, since exactly one sign gives \(6s-j=\pm y\). Checking the residues modulo 12 gives \((-1)^s=\chi_{12}(j)\chi_{12}(y)\). Thus
\[
 a(n)=\sum_{\substack{y,j>0\\y^2+23j^2=24n}}\chi_{12}(y)\chi_{12}(j).
\]
Using \(y=|6u-1|,\ j=|6v-1|\) gives the exact two-variable expansion, \(P(t)=t(3t-1)/2\),
\[
 a(n)=\sum_{\substack{u,v\in\mathbb Z\\1+P(u)+23P(v)=n}}(-1)^{u+v}.
\]
This is the coefficient form of the product of the two pentagonal series, one with exponents multiplied by 23, shifted by one. No analytic product identity is required.

## A bound improving the exponent of the period

For every \(X\ge1\), \(c\ge1\), \(|h|\le1\) of period \(c\), writing \(S=\sum_{n\le X}a(n)h(n)\), one has
\[
 \boxed{|S|\ll \tau(c)(1+\log c)\bigl(\sqrt{cX}+cX^{1/4}\bigr)}. \tag{1}
\]
In particular for \(c\le\sqrt X\) the period cost is \(O(\sqrt c\,\tau(c)(1+\log c))\) at square-root scale. At all scales
\[
 |S|\ll \tau(c)(1+\log c)\,c^{2/3}\sqrt X.
\]
Indeed use (1) for \(X\ge c^{4/3}\), and use \(|S|\ll X\) from the representation for smaller \(X\). The implied constants are absolute.

**Proof of (1).** Expand \(h\) in additive characters, grouping by exact conductor \(d\mid c\). For the primitive indices \(a\bmod d\) let \(b_a\) denote the corresponding coefficients in this group, and \(B_d^2=\sum |b_a|^2\). Orthogonality gives \(\sum_{d\mid c}B_d^2\le1\). Write \(e_m(t)=\exp(2\pi it/m)\). Include the trivial character at \(d=1\).

For a fixed \(d\), partition the consecutive range of possible \(v\) into intervals of at most \(2d\) indices. In one such block of length \(L\), the \(u\)-interval for each \(v\) may be arbitrarily long. Its summand \((-1)^u e_d(aP(u))\) reverses under translation by \(d\), exactly as above, so discard full periods and keep a cyclic interval of length \(<2d\). Expand its indicator on \(\mathbb Z/(2d)\) with normalized Fourier coefficients \(\beta_z(v)\). The geometric-series formula yields
\[
 |\beta_z(v)|\le M_z,\qquad M_0=1,\quad M_z=\frac1{2\min(z,2d-z)}\quad(0<z<2d),\qquad \sum_z M_z\le 2+\log d.
\]
This permits a different cutoff and starting point for every \(v\). The complete sum
\[
 G_a(z)=\sum_{u\bmod 2d} (-1)^u e_d(aP(u)) e_{2d}(zu)
\]
satisfies \(|G_a(z)|^2\le 2d\,\gcd(6a,2d)\le12d\). Indeed on squaring and fixing the difference \(t\), the inner linear character sums to zero unless \(2d\mid 6at\).

For the other variable set \(V_a(z)=\sum_v(-1)^v e_d(23aP(v))\beta_z(v)\) in the given block. Extend the squared sum to all \(a\bmod d\), then use orthogonality:
\[
 \sum_a |V_a(z)|^2\le dM_z^2\#\{v,w\text{ in block}:23(P(v)-P(w))\equiv0\bmod d\}.
\]
The pair count is at most \(200L\tau(2d)\). To see this put \(m=2d/\gcd(23,2d)\). The constraint implies \(m\mid(v-w)(3(v+w)-1)\). For some factorization \(m=ef\), \(e\mid v-w\) and \(f\mid3(v+w)-1\). The pair \((v-w,v+w)\) determines \((v,w)\), each coordinate ranging in an interval of length \(<2L\). There are at most \((1+2L/e)(1+2L/f)\) possibilities since \(3\mid f\) gives no solutions. This is at most \(97L\) as \(1\le L\le2d\le23m\), so even 97 works.

Summing \(b_a e_d(a)G_a(z)V_a(z)\) by Cauchy in \(a\) and then by the triangle inequality in \(z\), the block contributes
\[
 \ll B_d (2+\log d)d\sqrt{L\tau(2d)}.
\]
There are \(O(\sqrt X)\) possible \(v\) in total. When \(d\le\sqrt X\), the blocks number \(O(\sqrt X/d)\) and \(L\le2d\). When \(d>\sqrt X\), there are \(O(1)\) blocks of length \(O(\sqrt X)\). The two bounds give \(O(B_d(2+\log d)\sqrt{\tau(2d)}(\sqrt{dX}+dX^{1/4}))\). Cauchy over \(d\mid c\), using \(\tau(2d)\le2\tau(c)\), proves (1).

**Scope.** This proof uses the signed ellipse difference. It does not control the mass channel or determine the surviving signed long-factor population. Any use in a coupled bound must retain a separate mass estimate.

