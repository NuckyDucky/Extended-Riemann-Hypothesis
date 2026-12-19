# A fixed schedule for the Dottie boxes

*Research note · 19 December 2026 · Nick Scott*

I can specify the box, degree, strength and a rational mesh in advance. This gives two versions of the field criterion. The negative-slope test only asks for signs of real numbers. With certified dyadic coefficient approximations those signs become integer comparisons. Obtaining the correct coefficients and proving their signs at unbounded heights remain separate problems.

## The two tests

Fix a number field $K$. Let $F$ be its [entire mixed-theta reading](../../../../validation/dottie-score/dedekind-mixed-theta/DedekindFiniteStripCounts.lean), $P_j$ the [even Taylor truncation](../LiuAreaEven.lean) about $1/2$ of degree at most $2j-2$, and take

$$
 b_j=\lfloor\sqrt j\rfloor,\qquad C_j=j,\qquad
 B_j=\{z:\tfrac12+\tfrac1{b_j+5}\le\Re z\le1-\tfrac1{b_j+5},
                       \ |\Im z|\le b_j\},\qquad j\ge1.
$$

For any polynomial $P$ write $D_P(z)=\Re(P'(z)\overline{P(z)})$. The arithmetic of this expression is the mixed coefficient in the [square-zero probe](RecoveryJet.lean), up to a factor two. The area test asks for

$$
 |\{z\in B_j:P_j(z)\ne0,\ -2C_j<\Re(P'_j/P_j)(z)<-C_j\}|
 \le\frac{\pi}{16 C_j^2} .
$$

The mesh test asks for

$$
 D_{P_j}(z)>0\qquad
 \left(z\in B_j\cap \tfrac1j(\mathbb Z+i\mathbb Z)\right).
$$

**For either test, passing at arbitrarily large indices is equivalent to the critical-line condition for $K$. In that case both tests pass at every sufficiently large index.** In fact the derivative sign is then strictly positive on the entire box. For the area test one can use any prescribed positive strengths tending to infinity instead of $C_j=j$.

Both statements remain true when the centered even coefficients at step $j$ are replaced by real dyadics, each with absolute error at most $2^{-4j\lceil\log_2(j+2)\rceil}$. One can divide a sufficiently fine rational enclosure into a dyadic choice and an error bound. Multiplying the resulting polynomial by a positive common denominator preserves the signs and areas. The mesh has $O(j^{5/2})$ points. Clearing the mesh denominators in $D_P$ uses only positive factors.

## The right-hand box under the field condition

Write $w=z-1/2$ and $f(w)=F(1/2+w)$. The [completion identity](../../../../validation/dottie-score/dedekind-mixed-theta/DedekindMixedTheta.lean) and reflection identify $f$ up to a nonzero constant with the centered completed field zeta after removing the poles. I use its unconditional order one and functional equation, as in [Grenié and Molteni, equations (2.2)–(2.4)](https://arxiv.org/pdf/1312.4463#page=4). No estimate for the prime ideal sum under GRH is used.

For this implication only, assume the field condition. By the Hadamard factorization, pairing ordinates and using evenness,

$$
 f(w)=A w^h \prod_{\gamma>0}(1+w^2/\gamma^2).
$$

Here $h$ is the central multiplicity and ordinates repeat with multiplicity. The exponential linear factor is constant by symmetry. The product converges locally uniformly by order one. In particular for $x=\Re w>0$,

$$
 \Re\frac{f'}f(w)=\frac{hx}{|w|^2}
    +\sum_{\gamma>0}\left(\frac{x}{|w-i\gamma|^2}
                    +\frac{x}{|w+i\gamma|^2}\right).
$$

Fix just one zero, which exists since the even function has order one and cannot be a polynomial times a linear exponential with finitely many zeros. Its term gives a lower bound $c_K/(b_j+5)^3$ throughout $B_j$. The constants below may depend on $K$.

I need a lower bound on the function itself because the derivative of a truncation is divided by its value. Put $R=\sqrt j+2$. Order one gives $\log \max_{|w|\le r}|f(w)|=O(r^{7/6})$ for large $r$, and Jensen's formula after removing the central power gives $N(r)=O(r^{7/6})$ for the number of zeros of modulus at most $r$. In $B_j$, $|w|\le R$ and each distance $|w\pm i\gamma|$ is at least $1/(b_j+5)$. Thus for $0<\gamma\le2R$ each factor has modulus at least $1/(4R^2(b_j+5)^2)$. For $\gamma>2R$ use $\log|1+w^2/\gamma^2|\ge-2R^2/\gamma^2$. Dyadic summation gives $\sum_{\gamma>2R}\gamma^{-2}=O(R^{-5/6})$. Including the central power yields

$$
 \inf_{z\in B_j}|F(z)|\ge \exp(-O(R^{7/6}\log R)).
$$

Cauchy's derivative estimate on unit circles gives $|F'|\le\exp(O(R^{7/6}))$ on the box.

For the power series use a larger circle of radius $r=j^{3/4}$. The omitted terms start at degree $2j$. Bound the function tail on $|w|\le R+1$ by

$$
 \exp(O(j^{7/8}))\frac{((R+1)/r)^{2j}}{1-(R+1)/r}.
$$

For all large $j$ this is at most $\exp(-c j\log j)$ for a fixed $c>0$. The same bound for the derivative on $|w|\le R$ follows by Cauchy's estimate. The error of the dyadic replacement on the larger disk is at most $j(R+1)^{2j}2^{-4j\lceil\log_2(j+2)\rceil}$, also negligible, including after differentiating on the smaller disk.

It follows that $P_j$ has no zeros on $B_j$ for large $j$ and $|P'_j/P_j-F'/F|=o((b_j+5)^{-3})$ uniformly there. This follows directly by writing the difference over $P_jF$ and applying the last bounds. The positive term of the paired product therefore persists on the full box. This proves both success statements.

## What a zero does to the two tests

If the field condition fails, there is a zero $s$ strictly inside the right half-strip. By [the uniform area result](MotionArea.md#4-a-moving-dottie-test-for-a-number-field), all sufficiently late boxes, strengths and indices violate the area test simultaneously. The proof requires only local uniform convergence with derivatives, so it applies also to the allowed dyadic replacements.

The mesh uses a different fact. Near $s$ of order $m$ one has $F'/F=m/(z-s)+O(1)$. A small distance directly left of $s$ gives a point with negative real logarithmic derivative, still in the open right half-strip. A closed disk of positive radius around that point can be chosen free of zeros with $D_F$ bounded strictly below zero. For all large $j$ the disk lies inside $B_j$, contains a mesh point, and $D_{P_j}<0$ there by uniform convergence. Thus the mesh test fails eventually. This argument would work for any family of samplings meeting every fixed open disk in the right half-strip at all sufficiently late indices.

The derivative test also has a simple geometric reading. Since $\partial_x|P(x+iy)|^2=2D_P(x+iy)$, it asks which way the squared length changes when the center moves to the right. The mesh is sensitive to one fixed open region of reversed motion. The shrinking recovery crescent needs the separate area argument.
