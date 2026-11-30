# Factorial remainders and the Dedekind prime-window area

Choose an integral generator $\theta$ for a number field $K$ and let $f$ be its monic minimal polynomial over $\mathbb Z$. Write $d$ for its positive conductor exponent, so $d\mathcal O_K\subseteq\mathbb Z[\theta]$. Lean proves that every $K$ admits such a choice by clearing the denominators of an integral basis. [Integral generator and conductor](DedekindIntegralGenerator.lean)

## Reading the primes from one remainder

For an integer cutoff $m$ I use

$$
R_m(X)=\left(\prod_{j=0}^{m-1}(X-j)\right)\bmod f(X).
$$

The next remainder is $(X-m)R_m\bmod f$. If $p\le m$ and $p\nmid d$, Kummer–Dedekind identifies the number $r_K(p)$ of degree-one primes over $p$ with the number of distinct roots of $\bar f$ in $\mathbb F_p$. Every residue class occurs among the factors of the falling factorial. Its reduction therefore vanishes at each root of $\bar f$, as does $\bar R_m$. The gcd of $\bar f$ and $\bar R_m$ has exactly these distinct roots. [Remainder update and root count](DedekindFactorialRootCount.lean) · [Mathlib's Kummer–Dedekind criterion](https://github.com/leanprover-community/mathlib4/blob/0493595ecd5da8ef14742febab99728f98e948e8/Mathlib/NumberTheory/NumberField/Ideal/KummerDedekind.lean)

For example, modulo $23$ the polynomial $X^3-X-1$ factors as $(X-10)^2(X-3)$. At $m=40$ both residue classes occur twice in the falling factorial. The gcd has degree three and two distinct roots. The degree-one count uses the latter.

## The exact finite area

Throughout a cell $m<x\le m+1$ the primes in the window are $m/2<p\le m$. Put

$$
P_m=\prod_{m/2<p\le m}p,\qquad
Q_m=\prod_{m/2<p\le m}p^{r_K(p)},\qquad
B_m=\log P_m-\log Q_m,
$$

where both products run over primes. The prime score $S_K(x)$ is $B_m$ on the cell. Its positive part contributes precisely when $P_m>Q_m$. If $m\ge 2d$, each prime in the cell exceeds $d$, so $Q_m$ can use the gcd root counts of that single remainder. [Integer sign and late-cell equality](DedekindPrimeAreaFinite.lean)

With $V=(1+\delta)U$ and $a_m=\max(U,\min(V,\log m))$, the area for $0\le U\le V$ is

$$
2\sum_{m=\lfloor e^U\rfloor}^{\lceil e^V\rceil-1}
\max(B_m,0)\left(e^{-a_m/2}-e^{-a_{m+1}/2}\right).
$$

The first and last factors of this form use the original log endpoints $U$ and $V$. At arbitrarily large starts, the cells below $2d$ drop out. Lean proves equivalence between the original cofinal integral premise and the bound on these polynomial-based sums for every $K$. Given ordinary RH, the bound implies the critical-line conclusion. The estimate of the sum by $e^{\kappa U}$ for arbitrarily large $U$ remains the arithmetic premise. [Exact integration](DyadicCellArea.lean) · [All-field equivalence and zero implication](DedekindPrimeAreaFinite.lean) · [Earlier prime-window criterion](dedekind-prime-area.md)

## Reproducibility

Use the pinned Lean and compiled import paths from the [prime-window replay](dedekind-prime-area.md#reproducibility). In this directory run

~~~powershell
& ./replay-discriminant23-prime-areas.ps1 -FactorialCells -LeanBin '<pinned-lean-bin>' -ImportPaths $imports -OutputFolder '<fresh-output>'
~~~

The new mode builds the prime-window criterion and the four finite-cell modules. [Build output, axiom reports and theorem signatures](dedekind-factorial-cells-replay-and-axioms.txt)
