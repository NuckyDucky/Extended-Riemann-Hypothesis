# The two ellipses and OpenAI’s six embeddings

**The two calculations give the same arithmetic weights because they count the same three possibilities in the splitting field of \(x^3-x-1\).** We can derive those weights from the ellipse counts, recover them from a quaternion integral at each product, and use one fixed Dottie parameter to distinguish all three classes by reading \(p,p^2,p^3\).

## 1. Why the discriminant is \(-23\) on both sides

Our forms are
\[
Q_0(x,y)=x^2+xy+6y^2,\qquad
Q_1(x,y)=2x^2+xy+3y^2.
\]
Both have discriminant \(-23\). The discriminant of \(f(t)=t^3-t-1\) is also
\[
-4(-1)^3-27(-1)^2=4-27=-23.
\]

The cubic is irreducible over \(\mathbb Q\). Its splitting field \(K\) has Galois group \(S_3\), of order six. The three even permutations fix \(F=\mathbb Q(\sqrt{-23})\). That puts the two counts we care about in the same tower
\[
\mathbb Q\ \xrightarrow{\ 2\ }\ F\ \xrightarrow{\ 3\ }\ K.
\]

The quadratic step asks whether a rational prime splits into two ideals. The cubic step asks which ideal classes they occupy.

Write \(\omega=(1+\sqrt{-23})/2\). Then
\[
N(x+y\omega)=Q_0(x,y),\qquad
\frac{N(2x+y\omega)}2=Q_1(x,y).
\]
The ideal \(P=(2,\omega)\) has norm two. The three ideal classes are \(1,[P],[P]^{-1}\). The extension \(K/F\) is their Hilbert class field. This is why the ideal class measured by an ellipse determines the permutation of the three cubic roots. [Ideal calculation](C:/Users/nucky/ERH-Local/work/ellipse-research31/mass/ideals/Ideals.md) · [Field identification](C:/Users/nucky/ERH-Local/work/ellipse-research31/openai/Cyclic.md)

## 2. Where four representations and two representations come from

Let \(A(n),B(n)\) count all ordered signed integer representations by \(Q_0,Q_1\).

For a completely split prime \(p\), both prime ideals of \(F\) above \(p\) are principal. Each has two generators differing by sign. The first ellipse sees \(2\times2=4\) points.

At a turn prime, the two ideals belong to the two different nonprincipal classes. The second ellipse uses one fixed class. It sees one of those ideals with its two choices of sign. Hence \(B(p)=2\). Conjugating the class gives the same count.

At a prime inert in \(F\), there is no ideal of norm \(p\). Both ellipses are empty.

Now compare this with [OpenAI’s equation (3.3), page 20](C:/Users/nucky/ERH-Local/work/ellipse-research31/openai/Paper.pdf#page=20). They fix a particular group element and count the fraction of the six embeddings giving that element as Frobenius.

| Class at \(p>23\) | Roots of \(f\) modulo \(p\) | \(A(p)\) | \(B(p)\) | OpenAI’s count for one specified element of that class |
|---|---:|---:|---:|---:|
| Identity | 3 | 4 | 0 | \(6/6=1\) |
| Transposition | 1 | 0 | 0 | \(2/6=1/3\) |
| Three-cycle | 0 | 0 | 2 | \(3/6=1/2\) |

A three-cycle has two possible orientations. At a turn prime, one degree-three place supplies the requested orientation. On our side, one nonprincipal ideal class supplies the two signed points. **Both constructions make the same selection.**

Writing \(I,T,S\) for their identity, turn and transposition weights at the first power, we get all three directly from the two ellipses:
\[
\boxed{
 I=\frac A4,\qquad
 T=\frac B4,\qquad
 S=\frac{1-A/4-B/2}{3}.
}
\]
The relation \(I+2T+3S=1\) accounts for all six elements, including both turns and all three swaps.

For \(31\), \(Q_1(-4,1)=31\). We get the two points \((-4,1),(4,-1)\), so \(T=1/2\). For \(59\), \(Q_0(5,2)=59\). The four points are \((5,2),(-7,2),(-5,-2),(7,-2)\), so \(I=1\).

Multiplying by their exact factor \((p-1)\log p/p^2\) gives \(15\log31/961\) and \(58\log59/3481\), respectively. These equalities hold inside any common prime band, with the original prime and its original weight.

## 3. What changes when we join \(d\) and \(r\) first

Put
\[
a_0=m=\frac{A+2B}{2},\quad a_1=a=\frac{A-B}{2},
\quad \mu_i*a_i=\delta_1.
\]
For each fixed product \(n\), retain every factorization \(dr=n\). Our quaternion triangle uses the moments
\[
 M_k(\theta,n)=\sum_{dr=n}
 [\mu_0(d)m(r)-\theta\mu_1(d)a(r)](\log r)^k.
\]

The inverse identities give \(M_0=(1-\theta)\delta_1(n)\). For \(n>1\), this vanishes. The first moment is the difference of two logarithmic derivatives,
\[
M_1=\Lambda_0(n)-\theta\Lambda_1(n),
\qquad \Lambda_i=\mu_i*(a_i\log).
\]

Here is the cancellation you wanted to target. For \(n=pq\) with distinct primes, the four factorizations in either row contribute
\[
a_i(p)a_i(q)
\big[\log(pq)-\log q-\log p+0\big]=0.
\]
For arbitrary \(n\), expand \(\log r\) into its prime contributions. At every other prime dividing \(n\), the local inverse convolution is zero. As soon as \(n\) contains two distinct primes, **every term has a zero factor**.

The old population count separated terms that belong to this same zero. At \(n=29\cdot31\cdot59=53041\), grouping by the number of large primes on \(d\) gives \(6,-12,6\) in units of \(\log n\). Their total is exactly zero. Taking the positive even part first keeps the last \(6\).

That identifies the precise operation we can skip. We can evaluate the complete product before asking for any estimate on its separate populations. [Full factorization proof](C:/Users/nucky/ERH-Local/work/ellipse-research31/obstruction/Fold.md)

## 4. What the quaternion integral contributes

Take the triangle with vertices
\[
(0,0),\quad(M_0,M_1),\quad(M_1,M_2).
\]
Its signed determinant is
\[
D_\theta=M_0M_2-M_1^2
=-(\Lambda_0-\theta\Lambda_1)^2.
\]
In the convention of your actual quaternion loop, the mixed \(\mathbf i\) component is \(2D_\theta\). Put \(E_\theta=-D_\theta\).

For \(-2\le\theta\le1\), the local prime-power table makes the first moment nonnegative. So taking the square root loses no sign. At a prime,
\[
\frac{\sqrt{E_\theta(p)}}{6\log p}
=\frac{m(p)-\theta a(p)}6.
\]
Now put in the two endpoints:
\[
\begin{aligned}
\theta=1&\quad \frac{m-a}{6}=\frac B4=T,\\
\theta=-2&\quad \frac{m+2a}{6}=\frac A4=I.
\end{aligned}
\]

There is a stronger identity. At **every product** \(n\),
\[
 E_{-2}(n)E_1(n)=0,\qquad
 E_\theta(n)=
 \frac{(1-\theta)^2}{9}E_{-2}(n)
 +\frac{(2+\theta)^2}{9}E_1(n).
\]
The two endpoint areas have disjoint support. That is why the square of the combined reading has no mixed term. Lean checked both identities and the actual quaternion normalization. [PairedArea31](C:/Users/nucky/ERH-Local/work/ellipse-research31/tools/area-lean/PairedArea31.lean) · [DivisorPair31](C:/Users/nucky/ERH-Local/work/ellipse-research31/tools/area-lean/DivisorPair31.lean) · [TiltRead31](C:/Users/nucky/ERH-Local/work/ellipse-research31/tools/area-lean/TiltRead31.lean)

## 5. Put Dottie directly into the area

Set \(\delta=\cos\delta=0.7390851332\ldots\). There are two different readings of the same triangle. The square root above is linear in the two rows. The **area itself**, normalized at an unramified prime, gives
\[
\frac{E_\delta(p)}{6(2+\delta^2)(\log p)^2}
=(1-r)T+rI,\qquad
r=\frac{2(1-\delta)^2}{3(2+\delta^2)}.
\]
Numerically this is
\[
\boxed{0.9821759706\,T+0.0178240294\,I.}
\]

The identity class has frequency \(1/6\) and weight \(1\). The turn class has frequency \(2/6\) and weight \(1/2\). Each has mean \(1/6\), so the mixture has exactly that same mean.

Let \(u\) be the zero order of the quadratic-field zeta function \(F_0\), and \(v\) that of the cubic class series \(F_1\). The sextic zeta function is \(F_0F_1^2\). The three residues are
\[
\begin{aligned}
T &: (v-u)/6,\\
I &: -(u+2v)/6,\\
(1-r)T+rI &: \big[-u+(1-3r)v\big]/6.
\end{aligned}
\]
When \(u=v>0\), the original turn residue vanishes. The Dottie mixture gives \(-ru/2\), about \(-0.0089120147u\).

The stronger point is that **no nonzero pair of integer orders can cancel the Dottie reading**. Cancellation would require
\[
(u+v)\delta^2-4v\delta+2u=0.
\]
The Dottie number is transcendental. If it were algebraic, \(e^{i\delta}\) would be algebraic by \(X^2-2\delta X+1=0\), contradicting Lindemann’s theorem. Thus the displayed polynomial can vanish only when \(u=v=0\).

## 6. One Dottie setting recovers all three classes

Keep \(\theta=\delta\) fixed and write
\[
R_j=\frac{\sqrt{E_\delta(p^j)}}{\log p}.
\]
Keep **\(\log p\)** in the denominator at every power. Then
\[
\boxed{
T=\frac{R_1-R_3}{6\delta},\qquad
S=\frac{R_2-R_1}{6(1-\delta)},\qquad
I=1-2T-3S.
}
\]

A turn becomes the identity on its third application. A swap becomes the identity on its second. The differences isolate exactly those changes. At the sixth power every permutation returns to the identity, giving \(R_6=2(1-\delta)\). Lean has checked these power identities. [PowerRead31](C:/Users/nucky/ERH-Local/work/ellipse-research31/tools/area-powers/PowerRead31.lean)

This is also where \(23\) is exceptional. Its two logarithmic coefficients both equal \(\log23\) at every positive power. The triangle stays constant across the powers. OpenAI omits the ramified prime in the unramified sum. In the completed logarithmic derivatives its identity and turn entries are \(1/2\) and \(0\), respectively.

## 7. What this does to our actual window

At \(\theta=1\), the original complete centered reading becomes exactly
\[
\sum_n \sqrt{E_1(n)}\,W(n/Z)-Z.
\]
The full positive-even long expression differs from this by \(O_W(Z^{1/2+o(1)})\) at the original cutoff. That comparison restores the complete inner rows, including the mass correction, before using the product cancellation.

For fixed \(J\), the shell is \(b^{2J+98}\le Z\le b^{2J+102}\). A uniform one-sided upper estimate of size \(\sqrt Z\,b^{49}\) there gives the exponent
\[
\alpha=\frac12+\frac{49}{2J+102}
\]
by choosing the smallest admissible power of \(q\) covering \(Z\). The actual positive-part window permits any exponent below \(1/2+49/(2J+98)\). The margin at the limiting exponent is
\[
(2J+98)(1-\alpha)-J=\frac{98}{J+51}.
\]
Taking a strictly interior exponent gives the conditional conclusion
\[
\operatorname{excess}(b^{2J+100},b,c)
\ll_{J,c} b^{-J-98/(2J+100)}\log^2 b.
\]
The written argument uses arbitrarily narrow fixed smooth tests, or a fixed test whose Mellin transform misses no relevant pole. It works at the same \(J\). An equal-order common zero cancels in the very logarithmic derivative the turn window uses, so that particular window can afford to miss it. The Dottie area sees it when we ask about the full sextic field. [Transfer proof](C:/Users/nucky/ERH-Local/work/ellipse-research31/tools/Transfer.md)

I independently checked the forms against the cubic’s roots modulo **all 17,975 primes between 23 and 200,000**. The counts were 2,959 identities, 9,014 swaps and 6,002 turns. I also computed the inverse convolutions directly and checked all 181,879 integers through 200,000 having at least two distinct prime divisors. Every one canceled in both logarithmic rows. [Exact calculation](C:/Users/nucky/ERH-Local/work/ellipse-research31/obstruction/Match.py) · [Results](C:/Users/nucky/ERH-Local/work/ellipse-research31/obstruction/Match.json)
