# The Prime Orb weights in OpenAI’s comparison

The match is exact at the prime entering the band. Write \(K\) for the splitting field of \(X^3-X-1\), \(D_p=(p-1)/p^2\), \(W_g(p)=\mathrm{primeWeight}(g,p)\), and \(E_\theta(n)=\mathrm{negArea}(\theta,n)\). Let \(A(n),B(n)\) count **all** integer vectors of norm \(n\) for \(a^2+ab+6b^2\) and \(2a^2+ab+3b^2\), respectively. There is **one fixed** nonidentity \(x\in[\mathrm{Gal}(K/\mathbb Q),\mathrm{Gal}(K/\mathbb Q)]\) such that for every prime \(p>23\),

\[
 W_1(p)=D_p\frac{\sqrt{E_{-2}(p)}}6=D_p\log p\,\frac{A(p)}4,\qquad
 W_x(p)=D_p\frac{\sqrt{E_1(p)}}6=D_p\log p\,\frac{B(p)}4 .
\]

In fact [AreaMatch31, lines 273–292](../tools/area-match/AreaMatch31.lean#L273) gives \(D_p\sqrt{E_\theta(p)}=2|1-\theta|W_1(p)+2|2+\theta|W_x(p)\) for every real \(\theta\). The [raw counts](../tools/area-match/AreaMatch31.lean#L24) hold at every prime. The [fixed turn](../tools/area-match/AreaMatch31.lean#L146) is chosen before the prime, so these substitutions commute with arbitrary common finite prime weights, including a moving band. They do not prove an estimate for that band.

## Which place is counted

The [cyclic calculation](Cyclic.md) and [ideal classes](../mass/ideals/Ideals.md) identify the common tower. The discriminant is \(-23\), the group is \(S_3\), and \(F=\mathbb Q(\sqrt{-23})\) is the fixed field of \(A_3\). At 23 the cubic reduces to \((X-3)(X-10)^2\), with local inertia a transposition. It intersects \(A_3\) trivially. Thus \(K/F\) is unramified cyclic of degree three and exhausts the Hilbert class field since \(h_F=3\).

[Paper §3, (3.2)–(3.4)](Paper.pdf#page=20) counts residue maps. [Frob](pin/Primes/Frob.lean#L24) counts places with a specified **arithmetic** Frobenius \(g=h^{-1}\). At an unramified prime each such place accounts for \(f\) maps and has weight \(f/6\).

| Class of \(p\) | Example | \(f\) | Matching maps | Matching places / all | Mass of one specified element |
|---|---:|---:|---:|---:|---:|
| Identity | 59 | 1 | 6 | 6 / 6 | 1 |
| Swap | 37 | 2 | 2 | 1 / 3 | \(1/3\) |
| Turn | 31 | 3 | 3 | 1 / 2 | \(1/2\) |

Each mass times its class density is \(1/6\). At a turn the residue field has order \(p^3\), yet the selected place satisfies \(h(z)^p\equiv z\bmod v\). The other place has opposite Frobenius. The [orientation check](ClassAttack.md) matters here. For \(\omega=(1+\sqrt{-23})/2\), \(P=(2,\omega)\), the ideal \((2a+b\omega)P^{-1}\) has class \([P]^{-1}\). Conjugation exchanges the classes and keeps the counts. Label the roots consistently with the Artin image to specify the place. Changing both vector signs gives the same ideal.

[Dirichlet, line 47](pin/Primes/Dirichlet.lean#L47) gives \(W_x(31)=15\log(31)/961\) and \(W_1(59)=58\log(59)/3481\). On the same turn support above 23, [PhaseSigned29](../../phase-signed29/PhaseSigned29.lean#L15) uses \(U(p)=\log p/[2(p-1)]\). Exactly
\[
 W_x=(1-1/p)^2 U,\qquad U-W_x=\frac{(2p-1)\log p}{2p^2(p-1)}.
\]
The tail from \(Y\) is \(O(\log Y/Y)\) even over integers. A positive upper bound for \(U\) passes to \(W_x\). A lower bound for \(U\) needs this margin. The logarithmic derivative instead starts with \(\log p/(2p)\) after division by \(p\).

## The signed triangle at a cube

Set \(a_0=(A+2B)/2,\ a_1=(A-B)/2,\ \mu_i*a_i=\mathbf1_{n=1}\). Use every pair \(dr=n\) in
\[
 M_k(\theta,n)=\sum_{dr=n}[\mu_0(d)a_0(r)-\theta\mu_1(d)a_1(r)]\,(\log r)^k.
\]
For \(n>1\), \(M_0=0\), \(M_1=\Lambda_0-\theta\Lambda_1\) with \(\Lambda_i=\mu_i*(a_i\log)\). At two or more distinct primes, each grouped logarithmic contribution vanishes by the inverse at another prime. A separate cutoff on a divisor can destroy this cancellation. In the [triangle](../tools/area-lean/PairedArea31.lean#L126) with vertices \(0,(M_0,M_1),(M_1,M_2)\), the determinant is twice signed Euclidean area. The loop’s mixed coordinate is twice that determinant, so \(E_\theta=-\mathrm{imI}/2=M_1^2\). On \([-2,1]\), \(M_1\ge0\).

At \((\theta,n)=(1,k^3)\) the determinant and first moment vanish. **The last vertex still reads the original turn.** For \(k>1\), [CubeRead31](../tools/area-all/CubeRead31.lean#L10) gives
\[
 C(k)=\frac{M_2(1,k^3)}{2\log k}
 =\begin{cases}3\log p& k=p^j,\ j\ge1,\ p\text{ a turn},\\0&\text{otherwise}.\end{cases}
\]
Thus \(W_x(p)=D_p C(p)/6\) for \(p>23\). Dividing by \(6\log k\) instead yields \(\log p\) on the same support. For finite real weights, \(\sum M_1(1,k)w(k)=\sum C(k)[w(k)-w(k^3)]\). The subtraction removes the terms with exponent divisible by three from the all-powers read. At \(31^3\) the moving vertex has height \(6\log^2 31\) even though the area is zero. At \(23^j\), \(M_1=(1-\theta)\log23\) and \(M_2=(1-\theta)(2j-1)\log^2 23\). The determinant and mixed reading stay constant while the last vertex moves unless \(\theta=1\). The primitive identity, swap and turn entries are \((1/2,1/6,0)\), while the unramified place test omits 23. See the [corrections](../review-session/holistic/Review.md) and [second moment](../tools/area-memory/AreaMemory31.lean#L53).

## From the pole to the comparison

1. **Selection.** [LeanPaths](LeanPaths.md) traces [cyclic restriction](pin/Primes/FrobExpansion.lean#L97) and [selection](pin/Primes/Theorem.lean#L98). For a faithful class character let \(L=L_F(\chi)=L_F(\bar\chi)\) by conjugation of ideals. With \(\zeta_K=\zeta_F L^2\), write \(u=\operatorname{ord}_\rho\zeta_F,\ v=\operatorname{ord}_\rho L\) in the strip. The identity and turn residues are \(-(u+2v)/6\) and \((v-u)/6\). Equal orders can hide a zero from the turn. The signed difference has residue \(v/2\) but loses positivity. [Paper p. 24](Paper.pdf#page=24) chooses identity at a nonreal leading zero, selecting favorable phases. The real-axis argument in [Cyclic §5](Cyclic.md) excludes real strip zeros here. The formal selector permits a suitable nonzero class. Neither forces a turn.

2. **Quantifiers.** [PrimeTarget](pin/Primes/Target.lean#L24) starts from a critical-line failure and supplies some Galois field with Chebotarev. For each prime \(q\) it selects \(h\) and fixed parameters with arbitrarily large [regular scales](pin/Primes/Scale.lean#L51). Specializing the degree to six, \(J\ge100000,\ m=b^J=q^u,\ X=m^2b^{100}\). [Excess](pin/Primes/Excess.lean#L13) requires \(\sum_{sp/X\in L^\circ}W_{h^{-1}}(p)\ge\log q/6+b/m\) at **every** \(s\in H\). The integer \(b\) differs from the paper’s log period. The general theorem does not prescribe this particular sextic.

3. **Digit prime.** [FieldCosts](FieldCosts.md) gives the integral basis \(1,r,r^2,s,rs,r^2s\) for ordered roots \(r,s,t\), of discriminant \(-23^3\). Choose \(2\omega=1+(r-s)(r-t)(s-t)\). In the [worked instance](DigitCase.json), \(\alpha=10+r+\omega\) has relative norm \(805+324\omega\) and absolute prime norm \(q=1538701\). Modulo \(q\), \((r,s,t)=(1078033,310266,150402)\), \(\omega=460658\). Cycling the roots takes the residue of \(\alpha\) from zero to \(770934\) or \(611070\). Thus a turn cannot act on this fixed quotient. [Digits](Digits.md) uses one factor \(\mathcal O_K/(\alpha)^j\simeq\mathbb Z/q^j\), with log alphabet size \(\log q\) per digit and balanced log width \(c=\log q/6\). For the real root \(\rho\), nearest translation by the unit logs of \(r,s\) bounds every log error by \((\log\rho)/2\). Indeed the three shortest directions are permutations of \((1,-1/2,-1/2)\log\rho\), and comparison with both neighboring translates bounds each coordinate of the zero-sum error. Rounding the six coordinates after division by \(\beta_j\) costs a factor below \(4\sqrt\rho<5\). Thus [DigitPrime](pin/Primes/Digit/Defs.lean#L41) admits \(C=\log5\) here. Balanced generators need not be powers of one generator.

4. **Activation and extraction.** [Pressure](Pressure.md) explains why one selected turn place earns \(mD_p\log p/2\) **after** tag transfer. The [seed](pin/Activation/High/Seed.lean#L143) leaves \(b-C\sqrt{\log m}\) above height. [Later boosts](pin/Activation/High/Places.lean#L48) use disjoint identity places in each block. [Chebotarev](pin/Primes/Chebotarev.lean#L24) supplies the fixed-band bound and the auxiliary prime. [ExtractionAttack](ExtractionAttack.md) checks the full integral equality including carries before conjugation, the distinct test prime \(p>m\ge q\), and the auxiliary split prime \(\ell\) with \(m^2\le\log\ell\le2m^2\). The latter separates the bounded catalyst box. [Interpolation](pin/Activation/Extraction/Interpolate.lean#L29) recovers exact output labels in characteristic zero. Its denominators need not survive reduction. Low labels alone use the digit residue.

5. **Closing step.** [CarryBudgetAttack](CarryBudgetAttack.md) separates the paper’s three blocks from the [formal accumulator](pin/DigitSum/Estimates.lean#L34) with \(N=mb^2\), slack \((\log m)^{1/4}\) and summable inverse-square charges. A width-\(h\) box costs at most \(6(h+\log3)\) in log cardinality. The geometric construction needs the full [digit circuit bound](pin/Comparison/UnboundedGain.lean), including the final digits. [Activation](pin/Activation/Theorem.lean#L65) caps normalized gain by 5 under excess. [CriticalLine](pin/Comparison/CriticalLine.lean#L22) chooses the digit prime above \(10^6\), fixes the same prices, and intersects eventual larger gain and eventual cap with frequent excess. These tensor estimates are substantive inputs. The [separate window result](../review-session/holistic/Boundary.md) assumes no unequal orders of \(\zeta_F,L\) to the right of \(1/2\) in the strip to obtain excess of order \(b^{-J-49}\) for every fixed positive width. The local match leaves that assumption open.

**The Dottie normalization.** At \(\delta=\cos\delta\) and \(p>23\), [normalized_area](../tools/area-lean/TiltRead31.lean#L117) gives
\[
 \frac{D_p E_\delta(p)}{6(2+\delta^2)\log p}=(1-r)W_x(p)+rW_1(p),
 \qquad r=\frac{2(1-\delta)^2}{3(2+\delta^2)}.
\]
One log remains in the denominator because the determinant squares the first moment. This mixture differs from the square-root read. At \(23^j\) the dimensionless mixture needs a subtraction of \(r/4\). No choice of tilt proves a positive window bound by itself.

**Evidence.** [AreaMatch](../tools/area-match/Check4.log) and [CubeRead](../tools/area-all/Check2.log) are local Lean 4.37 checks with standard axioms. The two turn proofs were [replayed under local names](../tools/area-match/ReplayChecks.json) to avoid an import collision. [Pin verification](../review-session/holistic/Check.json) covers 171 source files at OpenAI revision 0a7d702ba75db81ba09de7600adeefcd637588c1 and the paper digest. The field, digit and analytic comparisons above are written specializations. No complete upstream replay or independent proof of the required moving-window bound is claimed.

