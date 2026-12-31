# A sharp improvement for every nontrivial period

Written proof and independent exact finite computation. The Lean theorem in [Finite31](Finite31.lean) supplies the original short range only. The stronger result below is separate.

For the coefficients and hypotheses of [Review §1](../../digest31-review/Review.md), if \(c\ge2\) then
\[
 \left|\sum_{1\le n\le X}a(n)h(n)\right|\le c\sqrt{X/2}.
\]
The constant is best possible at \(X=c=2\), \(h(n)=(-1)^{n+1}\), since \(a(1)=1,\ a(2)=-1\).

## A conductor estimate for all row intervals

Use \(e_d(x)=\exp(2\pi i x/d)\), \(b_s=3s+4[2\mid s]\), and \(16n_s(k)=(8k+b_s)^2+23s^2\). The signed row mean is \(\mu_s=(-1)^s c^{-1}\sum_{k\bmod c}h(n_s(k))\). In particular \(\mu_{-s}=\mu_s\) by the change \(k\mapsto-k-[2\mid s]\).

For **any** consecutive finite interval \(I\) of rows,
\[
 \left|\sum_{s\in I}\mu_s\right|\le\sqrt{c\,\tau(c)}. \tag{A}
\]
Expand \(h\) in additive characters, normalizing its Fourier coefficients by \(1/c\). Their squared norm sums to at most one by orthogonality. Group the characters by exact conductor \(d=2^a o\mid c\), \(o\) odd. Write
\[
 F(\psi)=\sum_{s\in I}(-1)^s\,d^{-1}\sum_{k\bmod d}\psi(n_s(k)).
\]
By Cauchy it suffices to bound \(\sum_\psi |F(\psi)|^2\) by \(c\tau(c)\).

Put \(v=o/\gcd(o,23)\), and \(T(v)=\#\{(x,y)\bmod v:x^2=y^2\bmod v\}\). The CRT writes \(\psi=e_{2^a}(u\,\cdot)e_o(w\,\cdot)\) with primitive indices \(u,w\), the modulus-one part understood as trivial. The complete \(k\) average factors as well. The odd component equals
\[
 G_o(w)e_o(23w s^2/16),\qquad |G_o(w)|=o^{-1/2}
\]
where division is modular. Indeed \(8k+b_s\) runs bijectively and on squaring the Gauss sum magnitude the invertible substitution \((x,y)\mapsto(x-y,x+y)\) gives the result by additive orthogonality.

**When \(0\le a\le3\)**, the nonzero rows are exactly \(s=2^a j\). At \(a=0\) the sign is \((-1)^j\). For \(1\le a\le3\), the even part of the character contributes \(e_{2^a}(u)(-1)^j\) and the row sign is positive. To see this, \(n_s(k)=4k^2+b_s k+n_s(0)\). For moduli \(2,4\) the linear coefficient must vanish modulo the modulus. For modulus \(8\), \(4k^2=4k\bmod 8\), so \(b_s+4\) must vanish modulo \(8\). In each case on the indicated support the constant term is \(1+2^{a-1}j\bmod 2^a\).

Apart from constant phase and Gauss magnitude the consecutive \(j\) sum has terms
\[
 (-1)^j e_o(23w\, 2^{2a}j^2/16).
\]
Translation by \(v\) negates them. Thus their sum is up to sign a sum on some interval of at most \(v\) consecutive indices independent of \(w,u\). Remove whole periods \(2v\) then use the complement when shorter. In the squared magnitude sum replace the primitive \(w\)'s by all \(w\bmod o\), after extracting the common factor \(1/o\). Orthogonality forces \(j^2=l^2\bmod v\). The interval injects into these residues. Dropping signs now costs at most \(T(v)\) per \(u\). Total cost is at most \(\varphi(2^a) T(v)\).

**When \(a\ge4\)**, translation of \(k\) by \(2^{a-3}\) forces \(8\mid b_s\), so exactly the rows \(s=4+8j\) contribute. On them
\[
 n_s(k)=4(k+b_s/8)^2+23(2j+1)^2.
\]
The even part of the quadratic average has squared magnitude \(1/r\), \(r=2^{a-3}\). Indeed the normalized sum reduces to modulus \(m=2^{a-2}\) with odd coefficient \(u\). In the squared sum fix the difference \(t\). Orthogonality forces \(m\mid 2t\), and both \(t=0,m/2\) give phase one since \(4\mid m\). Thus the squared magnitude is \(2/m=1/r\).

The phase in the \(j\) sum is \(\psi(23(2j+1)^2)\), with positive sign. Translation by \(rv\) negates it since the square difference is \(4rv(2j+1+rv)\), of valuation \(a-1\), and the odd part is unchanged. Reduce to an interval of length at most \(rv\) as before. After extracting \(1/(ro)\) extend \(w\) to all indices, retaining odd \(u\). The odd orthogonality condition leaves \((2j+1)^2=(2l+1)^2\bmod v\). The sum over odd \(u\) is \(2^{a-1}\) for equality of squares modulo \(2^a\), its negative for difference exactly \(2^{a-1}\bmod 2^a\), zero otherwise. Discarding the negative contribution, the even condition is \(2^{a-2}\mid(j-l)(j+l+1)\). Exactly one factor is even, so \(l=j\) or \(l=-j-1\bmod r\) is necessary.

The shortened interval injects into \(\mathbb Z/r\times\mathbb Z/v\). Hence the surviving pairs are at most \(2rT(v)\), with \(2j+1\) bijective modulo \(v\). The contribution of this conductor is at most
\[
 \frac{o\,2^{a-1}}{ro}\, 2rT(v)=2^a T(v).
\]

**Summation.** For odd \(o\), \(T(v)\le T(o)\) by CRT and the prime power formula \(T(p^i)=(i+1)p^i-i p^{i-1}\) for \(i\ge1\), with \(T(1)=1\). Indeed substitute \((x-y,x+y)\) and count products divisible by \(p^i\) by the valuation of the first factor. Thus \(\sum_{o\mid b}T(o)=b\tau(b)\) for odd \(b\) by telescoping and multiplication. For \(c=2^A b\) our squared Fourier cost is at most \(\sum_{a=0}^A 2^a b\tau(b)\le c\tau(c)\). This proves (A).


## Passage to the sharp bound

Set \(A_j=\sum_{s=-j}^j\mu_s\). For \(c\ge64\), \(\tau(c)\le2\sqrt c\) in (A) gives \(\|A_j\|\le c/2\). For \(2\le c<64,\ c\ne3\), direct complete histograms in [Sharper.py](Sharper.py) give \(\|A_j\|\le13c/25\). Indeed \(A_j\) is periodic of period \(2c\) because the row means have that period and zero sum (also immediate from the conductor proof). For \(0\le j<2c\) take the sum of absolute values of the signed histogram divided by \(c\). The maximum after further division by \(c\) is \(13/25\) at \(c=5\). There are 4,024 such checks.

Write \(N=\lfloor4\sqrt{X/23}\rfloor\), \(L_j=\sqrt{X-23j^2/16}\) for \(0\le j\le N\), and \(L_{N+1}=0\). By symmetric summation the continuous sum equals \(\sum_{j=0}^N A_j (L_j-L_{j+1})\), hence its magnitude is at most \(13c\sqrt X/25\) for these \(c\ne3\). The per-row rounding bound in Review §1.3 is at most \(13c/25\) for even \(c\) and for odd \(c\ge5\). Dividing the combined bound by \(2c\sqrt X\), for \(X\ge1024\) we obtain at most
\[
 \frac{13}{50}+\frac{13}{25}\left(\frac4{\sqrt{23}}+\frac1{64}\right)<\frac1{\sqrt2}.
\]
Use \(4/\sqrt{23}<167/200\) to check it rationally.

**Period three.** The symmetric sums \(A_j\) have period 6, norm at most 3, and \(A_{5-j}=-A_j\) for \(0\le j<6\) by evenness of \(\mu\) and the zero total. Hence every consecutive sum of \(A_j\) has norm at most 9. The differences \(L_j-L_{j+1}\) for \(0\le j<N\) are nonnegative increasing by concavity. Summation by parts against suffix sums costs at most \(9(L_{N-1}-L_N)\) on this segment. The final term costs at most \(3 L_N\). As in Review §1.4 both differences in question are bounded by \(\sqrt{23(2N+1)}/4\). Since \(\sqrt X\ge \sqrt{23}N/4\), after including the \(5c/9\) row rounding the normalized bound for \(N\ge200\) is
\[
 \frac{2\sqrt{2N+1}}{N}+
 \frac59\left(\frac4{\sqrt{23}}+\frac1{2\sqrt X}\right)
 \le\frac{42}{200}+\frac59\left(\frac{167}{200}+\frac1{400}\right)
 <\frac1{\sqrt2}.
\]
This covers \(X\ge57500\).

**Finite completion.** For \(X<1024\) and, for \(c=3\), up to \(57500\), [Sharper.py](Sharper.py) enumerates each coefficient directly. It counts discriminant roots \(4n-23y^2,\ 8n-23y^2\), keeping the integrality tests for \(x\), both signs of \(y\), and each repeated root only once. The exact squared comparison is \(2(\sum_r|\sum_{n\le D,\, n\equiv r} a(n)|)^2\le c^2 D\) at integer cutoffs \(D\). Use all \(2\le c<64\) and for \(c\ge64\) the unrestricted majorant \(\sum_{n\le D}|a(n)|\) with \(c=64\). All 120,988 comparisons pass, see [Sharper.json](Sharper.json). Monotonicity between integers completes the result.

## Consequence for periodic deletion and squarefree-ideal bounds

For any positive multiplier \(d\), write \(c'=c/\gcd(c,d)\). In the inner sum with weight \(h(dn)\), use \(c'/\sqrt2\) instead of \(c'\) whenever \(c'>1\). Consequently, if \(V=\sum_d v_d\) is the nonnegative majorant with period savings in (4) or (6) of Review, and \(V_0\) denotes the subtotal over fully collapsed periods, the new majorant is
\[
   V/\sqrt2 + (1-1/\sqrt2)V_0.
\]
For deletion, \(V_0\) retains only terms \(c\mid d\), so it vanishes when \(c\) has a prime outside the deletion set, a prime of exponent at least three, or \(23^2\mid c\). For squarefree coefficients the multiplier is \(d^2\) and the subtotal requires \(c\mid d^2\). No improvement at \(c=1\) or new estimate for the signed long population is asserted.

