# The actual discriminant-23 Dedekind reading on the first Dottie disk

I use $F=\mathbb Q(\sqrt{-23})$ and the splitting field $L$ of $X^3-X-1$. The local Euler proof identifies the actual factors of $\zeta_L$ above every prime of $F$. In $\mathrm{Re}\thinspace  w>1$ the two character series group into finite weighted sums of the three partial Dedekind zeta functions. [Euler product](DedekindDiscriminant23EulerProduct.lean) · [Class series](DedekindDiscriminant23ClassSeries.lean)

## The two theta forms

For every nonzero integral ideal $J$ of $F$, the angular integral reduces to a sum over $x\in J$. The exponent is $-(2\pi/\sqrt{23})tN(x)/N(J)$. Lean uses the bases $1,\omega$, $2,\omega$, and $2,1-\omega$ for the three ideal representatives. Both nonprincipal bases give the same normalized form $2m^2+mn+3n^2$. [Norm sum](DedekindDiscriminant23ClassTheta.lean) · [Three bases and theta sums](DedekindDiscriminant23ThetaForms.lean)

At $t=1$, Poisson summation equates the principal theta reading with its trace-dual reading. The principal sum is at least $2q$ and either other sum is at most $3q/4$, where $q=e^{-2\pi/\sqrt{23}}\ge1/4$. The strict gap forces the trace-dual class of the principal ideal to be principal. The two nonprincipal sums agree, so every class uses its own kernel on both halves of the fold. [Poisson and class profiles](DedekindDiscriminant23ThetaProfiles.lean)

## Same-input identity

Lean pairs each class theta function with its trace dual. The regulator is one and the two units are $1$ and $-1$, so the class normalization is $\alpha_F=1$. The sum of the classes gives the total reading and both nontrivial characters give the principal-minus-nonprincipal reading. Clearing the poles at $0$ and $1$ makes the completed product identity entire, so its equality for $\mathrm{Re}\thinspace  w>1$ carries to all $w$. [Class Mellin pair](DedekindIdealClassThetaPair.lean) · [Continued product](DedekindDiscriminant23CompletedProduct.lean)

The change of variable from the positive radial coordinate to the disk integral gives a factor of two for each of the three folds. If $0<\mathrm{Re}\thinspace  w<1$, the actual completed field reading equals $8P(w)$, where $P$ is the [first disk formula](discriminant23-dottie.md). If $|w-3/4|\le31/128$, the existing ceiling $-1/400$ for $\mathrm{Re}\thinspace  P(w)$ gives a ceiling of $-1/50$ for the real part of the completed field reading. The continued $\zeta_L(w)$ is nonzero throughout this closed disk. [Same-input identity and disk theorem](DedekindDiscriminant23DottieReading.lean)

## The full low-height strip

If $1/2\le\mathrm{Re}\thinspace  w<1$ and $|\mathrm{Im}\thinspace  w|\le1/2$, the theta integrals give $|A|\le4/5$, $u=\mathrm{Re}\thinspace  C\ge1/8$, and $|\mathrm{Im}\thinspace  C|\le u/2$. Multiplying by $w(1-w)$ gives the product $(w(1-w)A-3/2)C^2$. The regular term has real part at most $3u^2/4$ and the pole term contributes at most $-9u^2/8$. The folded formula agrees at $w$ and $1-w$, so the same inequality holds on the other half. [Mellin bounds](DottieClassMellinBounds.lean) · [Weighted class product](Discriminant23DottieDisk.lean)

If $0<\mathrm{Re}\thinspace  w<1$ and $|\mathrm{Im}\thinspace  w|\le1/2$, the actual field reading times $w(1-w)$ has real part at most $-3/64$. This proves $\zeta_L(w)\ne0$ across the entire band. [Field theorem](DedekindDiscriminant23DottieReading.lean) · [Lean output and axioms](discriminant23-low-strip-replay-and-axioms.txt)

## The character fold at the same input

Write $M_K(w)$ for the pole-cleared completed reading of $K$ and $C(w)$ for the full principal-minus-nonprincipal fold. If $0<\mathrm{Re}\thinspace w<1$, Lean gives $M_L(w)=M_F(w)C(w)^2$ at that very $w$. So $\zeta_L(w)=0$ if and only if $\zeta_F(w)=0$ or $C(w)=0$. If the zeros of $\zeta_F$ are on the line, Dedekind RH for $L$ is equivalent to $\mathrm{Re}\thinspace w=1/2$ for every strip zero of $C$. [Base-field continuation](DedekindDiscriminant23CompletedProduct.lean) · [Zero and RH equivalences](DedekindDiscriminant23DottieReading.lean)

If $|\mathrm{Im}\thinspace w|\le7/6$ in that strip, the character-fold real part is at least $1/96$ and the real part of $M_F(w)$ is at most $-3/13$. Lean gets the character bound from the height-dependent cosine loss. It gets the base bound by multiplying the total fold's norm allowance $216/143$ by the pole weight's norm allowance $11/6$ and subtracting the pole constant $3$. [Height-dependent Mellin bound](DottieClassMellinBounds.lean) · [Bounds on both factors](DedekindDiscriminant23DottieReading.lean)

If I multiply the completed reading of $L$ by $w(1-w)/C(w)^2$, the result is $M_F(w)$ and has real part at most $-3/13$. Lean proves this weight is analytic at every point of the band. The product identity also gives $|M_L(w)|\ge1/39936$, so the actual Dedekind continuation is nonzero throughout this entire band. The zero-exclusion theorem takes only the strip and height inequalities. [Weighted reading and zero exclusion](DedekindDiscriminant23DottieReading.lean) · [Exact Lean output](discriminant23-factor-reading-replay-and-axioms.txt)

## The Dirichlet input at 23

Take a primitive 23rd root of unity $x$ and set $\eta=\sum_a x^a$, with $a$ running through the eleven nonzero squares modulo $23$. Lean checks $\eta^2+\eta+6=0$. So $(1+2\eta)^2=-23$ and the quadratic base $F$ embeds in $\mathbb Q(x)$. The cyclotomic theorem gives Dedekind RH for $F$ if the Dirichlet strip-zero statement holds for each character modulo $23$. [Quadratic period and embedding](DedekindDiscriminant23DirichletReduction.lean) · [Cyclotomic transfer](DedekindCyclotomicSubfields.lean)

If that modulus-23 input holds, Lean gives the exact equivalence
$$
\mathrm{RH}(L)\quad\Longleftrightarrow\quad
C(w)\ne0\text{ for every }w\text{ with }1/2<\mathrm{Re}\thinspace w<1
\text{ and }|\mathrm{Im}\thinspace w|>7/6.
$$
The certified band covers the smaller heights. The field's reflected zero relation accounts for the left half at the same height. [Higher-right theorem](DedekindDiscriminant23DirichletReduction.lean) · [Exact Lean output](discriminant23-dirichlet-mod23-replay-and-axioms.txt)

## Cumulative counts and multiplicities

If $0<\mathrm{Re}\thinspace  w<1$, the pole polynomial and the Gamma factors are analytic and nonzero at $w$. So the whole-plane Mellin reading preserves the multiplicity of the field's Dedekind continuation at $w$. The entire reading has a nonzero value at zero for every number field in this construction. It extends across both edges of the open strip, so its isolated zeros form a finite set on every bounded height band. [Multiplicity transfer](DedekindMixedThetaSignedRings.lean) · [Finiteness and complete counts](DedekindFiniteStripCounts.lean)

If $0<\mathrm{Re}\thinspace w<1$, write $m_K(w)$ for the multiplicity of the Dedekind continuation of $K$ at $w$, with zero multiplicity when it is nonzero there. Write $m_C(w)$ for the multiplicity in the character fold. Lean gives
$$
m_L(w)=m_F(w)+2m_C(w).
$$
If I sum through $|\mathrm{Im}\thinspace w|\le T$, the same equation holds for the complete count, for the count on the line, and for the count off the line. If $T\le7/6$, Lean gives count zero for $L$ and for $C$. [Local orders and complete counts](DedekindDiscriminant23ZeroCounts.lean)

If the Dirichlet input at $23$ is supplied, the off-line field count is twice the off-line character count. If the total and on-line character counts agree up to arbitrarily high checkpoints, Lean proves Dedekind RH for $L$. If that field has all of its strip zeros on the line, the counts agree at every checkpoint. The general counting theorem gives the same cumulative criterion using a field's own entire Mellin reading. [Character count criterion](DedekindDiscriminant23ZeroCounts.lean) · [General field count criterion](DedekindFiniteStripCounts.lean)

On the line the two Mellin phases of $C$ are conjugate, so $C(1/2+it)$ is real. If its real part is positive at a lower height and negative at a higher height, Lean gives a zero of $C$ and of $\zeta_L$ at the same point between those heights. [Sign-bracket theorem](DedekindDiscriminant23ZeroCounts.lean)

## Certified signs at heights 5 and 11/2

If I keep the nonzero lattice points in $[-5,5]^2$ with norm at most $32$, the error in each theta sum is between zero and $q/100{,}000$ for $0\le q\le3/11$. The retained difference is a polynomial with exact integer coefficients. In the logarithmic radial coordinate, Lean bounds the error between the actual $C$ reading and the integral of this polynomial with its Mellin weight over $[0,3]$ by $1/100{,}000$. [Theta remainder](Discriminant23ThetaEnvelope.lean) · [Finite polynomial](DedekindDiscriminant23CharacterPolynomial.lean) · [Mellin integral bound](DedekindDiscriminant23CharacterIntegral.lean)

If $|t|\le11/2$, Lean bounds the total error of the 1,024-trapezoid reading by $7/12{,}500$. The fixed-point sample sums give a lower bound $3/5{,}000$ at height $5$ and an upper bound $-1/1{,}250$ at height $11/2$. Both signs survive that error budget. Lean then gives a zero of $\zeta_L$ and $C$ at the same critical-line point with $5<t<11/2$, and an actual field vanishing order of at least two for this witness. [Integration error](DedekindDiscriminant23CharacterQuadrature.lean) · [Endpoint signs and field zero](DedekindDiscriminant23CharacterBracket.lean) · [Lean output](discriminant23-character-bracket-replay-and-axioms.txt)

If I replace $w$ by $1-w$, the two Mellin powers exchange and $C$ stays the same. So the zero at $\tfrac12+it$ supplies a second zero at $\tfrac12-it$. For every $T\ge11/2$, Lean counts at least two critical-line zeros with multiplicity for $C$ and at least four for $L$. [Reflection and count theorems](DedekindDiscriminant23CharacterReflectedCounts.lean)

## Complex values and the complete count

If $Q$ is the integral of the same retained polynomial on $0\le u\le3$ with both complex Mellin weights, Lean bounds $|C(w)-Q(w)|$ by $1/100{,}000$ on $-1\le\mathrm{Re}\thinspace w\le2$. A unit circle about any $w$ in $0\le\mathrm{Re}\thinspace w\le1$ then gives $|C^{(n)}(w)-Q^{(n)}(w)|\le n!/100{,}000$. Both bounds apply at every height. [Complex integral and error](DedekindDiscriminant23CharacterComplex.lean)

If I prove these three signs for $Q$ throughout $0\le\mathrm{Re}\thinspace w\le1$, Lean gives complete and on-line character counts of two through $|\mathrm{Im}\thinspace w|\le11/2$. The derivative makes the imaginary reading strictly increasing across the middle band and the real reading strictly decreasing up the line. Reflection preserves the order at the second zero. [Single-zero theorem](ComplexStripSingleZero.lean) · [Exact count premises](DedekindDiscriminant23CountFromSigns.lean)

- If $7/6\le\mathrm{Im}\thinspace w\le9/2$, the input is $\mathrm{Re}\thinspace Q(w)>1/100{,}000$.
- If $9/2\le\mathrm{Im}\thinspace w\le83/16$, the input is $\mathrm{Im}\thinspace Q'(w)>1/100{,}000$.
- If $83/16\le\mathrm{Im}\thinspace w\le11/2$, the input is $\mathrm{Re}\thinspace Q(w)<-1/100{,}000$.

The outward interval replay evaluates a composite Simpson sum and encloses each Taylor polynomial on a whole cell. All three signs pass over the full rectangles at both replay precisions. These three inequalities are the numerical inputs to the count theorem. [Interval script](check_character_bands_interval.py) · [Exact interval output](discriminant23-character-band-interval.txt)

## Replay

Run the [pinned discriminant-23 replay](replay-discriminant23.ps1) with the checkout and Lean version in the [archive README](README.md). [Exact Lean output](discriminant23-dottie-field-replay-and-axioms.txt)

Add `-DirichletMod23` to the same command to replay the cyclotomic dependencies and the modulus-23 theorem. [Modulus-23 replay output](discriminant23-dirichlet-mod23-replay-and-axioms.txt)

The same `-DirichletMod23` replay includes the multiplicity transfer and both count criteria. [Count replay output and axioms](discriminant23-zero-counts-replay-and-axioms.txt)

Add `-ComplexDerivatives` to replay the general field derivative bound, its multiplicity test, and the approximate-reading inputs to the complete character count. [Exact Lean output](discriminant23-complex-derivatives-replay-and-axioms.txt)
