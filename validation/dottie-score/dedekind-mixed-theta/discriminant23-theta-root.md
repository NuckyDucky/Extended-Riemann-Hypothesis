# The three theta readings of the discriminant −23 cubic

Let $L$ be the splitting field of $f(X)=X^3-X-1$ and $F=\mathbb Q(\sqrt{-23})$. I wanted to know whether the three labels in the positive theta row recover the splitting data used in the prime window. Write its entries as $r_0,r_1,r_2$. If the cubic roots are ordered $(a,b,c)$ in the construction, the row reads

$$
3(r_0,r_1,r_2)=(f'(a),f'(c),f'(b)).
$$

The exchange of $b$ and $c$ comes from the order of the two cubic Fourier phases. Put $N=f'(\alpha)=3\alpha^2-1$. Substituting $\alpha^3=\alpha+1$ gives $\alpha(N-2)=3$ and $N^3-3N^2-23=0$. Away from characteristic 3 the inverse is $\alpha=3/(N-2)$ over the same field. In particular, at a prime $p$ a reading belongs to $\mathbb F_p$ exactly when its root does. At $p=101$ the roots $20,89,93$ give $88,27,90$, respectively. [Row convention, inverse and finite checks](SexticThetaRoot.lean)

Both $101$ and $193$ reduce to $9$ modulo $23$. All three readings occur in $\mathbb F_{101}$. None occurs in $\mathbb F_{193}$, although the three row entries still exist over the splitting field. These two primes have the same quadratic residue label and give different sextic contributions. [The two prime counts](Discriminant23CutoffAudit.lean)

## The exact prime window

Let $k_p$ count the solutions $N\ne2$ of $N^3-3N^2-23=0$ in $\mathbb F_p$. The exclusion of $2$ handles $p=3$, where it is the only solution and the original cubic has no root. For every unramified $p\ne23$, the signed relative contribution is $2(1-k_p)\log p$. Thus three readings in $\mathbb F_p$ contribute $-4\log p$, one contributes zero, and none contributes $2\log p$. At the ramified prime $23$ the unramified score formula does not apply. [Score from the theta readings](SexticThetaRoot.lean) · [Frobenius and the root count](Discriminant23CubicRootTrace.lean)

Use the archived two-cutoff weight on good primes splitting in $F$. Write $C_F(x)$ for their weighted log mass and $A(x)$ for the mass from those with $k_p=3$. At **every** cutoff $x$, $A(x)$ equals the complete-split mass used in the sextic theorem. The arithmetic input still required is that for each $\varepsilon>0$ there are $\delta,C>0$ and arbitrarily large $Y$ such that throughout $Y\le x\le Y^{1+\delta}$,

$$
A(x)\ \ge\ C_F(x)/3-Cx^{1/2+\varepsilon}.
$$

Together with the critical-line statement for Dirichlet characters modulo $23$, this implies Dedekind RH for $L$ and nonvanishing of the painted completed quotient at the original input in the open right half of the critical strip. The formula for $k_p$ identifies exactly which primes contribute. The uniform estimate concerns their total weight. [Two-cutoff mass, hypotheses and conclusions](SexticThetaWindow.lean)

## Quaternion paint and the two local tests

At one reversible chart address, keep the constant Fourier component and pack the two phases as $Q=a+bj$. Liu's determinant character weights act on the left, since $cQ=ca+(cb)j$. Keeping both components lets the inverse recover the three weighted totals at the same input. The complex encoder and the finite-field root calculation use different coefficient fields. The common labels in the positive row are identified by the derivative formula above. [Weighted sums and inverse](WeightedThetaPaint.lean) · [Original spectral chart](OriginalSpectralChartTwoSlot.lean)

For a block matrix $k$ invertible over a commutative ring, write $h=k^{-1}$. The primitive column and covector minors obey $\det k_{11}=(\det k)\det h_{22}$. This gives the determinant-character matching factor in Baiying Liu's equation (69) on these tests. For the three-label positive frame, the determinant is $-1$ and the product of the row entries is $23/27$. Away from $3$ and $23$ every entry is therefore a unit in the residue splitting field. Powers of a single entry remain units there. A determinant proof of the window estimate still needs local derivative divisibility and a size bound for the same global family. [Primitive minor comparison](PrimitiveThetaMinors.lean) · [Liu, §17.2, equation (69)](https://rh-polymath.zulipchat.com/user_uploads/99625/kmjO-xLDty5REw7N6-ZB4Bv3/Hexagon_2611.01371v3_GRH_Totally_Real_CM.pdf#page=139)

The Frobenius pairing of these three derivative labels gives a single integer for each dyadic window. Its logarithm recovers the three-cycle prime sum with an explicit error from the smaller primes. [Frobenius pairing, denominator and error bound](discriminant23-frobenius-gram.md)

## Reproducibility

Use the pinned Lean 4.35.0-rc3 field environment and the imports from the ordered-spectrum and theta-coupling replays. From this directory, run the following in PowerShell 7.4 or later with the Lean bin directory and compiled import directories from those replays. The four modules compile into a fresh output directory and the runner checks 27 axiom reports. [Replay script](replay-discriminant23-prime-areas.ps1) · [Recorded replay](discriminant23-theta-root-replay.txt)

~~~powershell
./replay-discriminant23-prime-areas.ps1 -ThetaRootWindow -LeanBin $LeanBin -ImportPaths $ImportPaths -OutputFolder ./theta-root-replay
~~~
