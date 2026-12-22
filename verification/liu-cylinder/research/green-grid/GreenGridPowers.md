# The bounded progression from the square to the cube and higher powers

Fix a number field $F$ of Lean type `Type` that is Galois over $\mathbb Q$. Put $d=[F:\mathbb Q]$. Write

$$
f_F(i)=i-\lfloor i/2\rfloor-
d\!\sum_{\substack{i/2<p\le i\\p\text{ prime, completely split in }F}}\!\!\log p,
\qquad h_i=2(i^{-1/2}-(i+1)^{-1/2}).
$$

For integers $n\ge1$ and $r\ge3$ define

$$
T_F(n,r)=\sum_{j=n}^{n^{r-1}-1} h_{nj}\max(f_F(nj),0).
$$

[GreenGrid.progression](GreenGridPowers.lean) identifies this sum exactly with [GreenGrid.tail](GreenGridTail.lean). It includes $n^2$ and excludes $n^r$.

## Results

| Statement | Checked declaration |
| --- | --- |
| $T_F(n,3)\le C_F n^{-3920/3923}$ eventually, hence $T_F(n,3)\to0$ and budget $1$ works cofinally | [cubic_rate, cubic_limit, cubic](GreenGridCubic.lean) |
| For each fixed integer $r\ge3$ and real $0\le p<1$, $T_F(n,r)\le C_{F,r,p}n^{-p}$ eventually | [rate](GreenGridAllPowers.lean) |
| For each $B>0$, every sufficiently large $n$ gives $T_F(n,r)<B$ at the fixed power | [eventual_progression](GreenGridAllPowers.lean) |
| One choice $J=100000$ suffices for all integer powers $3\le r\le3923$ at rate $p=1/10000$ | [fixed_range](GreenGridAllPowers.lean) |
| Applying the earlier all-field implication to the tail result | [via_progression](GreenGridConclusion.lean) |

The constants and the starting thresholds need not be uniform as the field, power or exponent changes. There is no endpoint assertion for $p=1$.

**Provenance.** The arithmetic proofs use [the historical tensor obstruction](GreenGridMatrix.lean) in the project. The proof calls `Recovery.control_of_matrix Recovery.matrix_obstruction`. It uses no RH premise and no previously assembled zero-line theorem. The resulting all-field application shares the tensor argument with the historical proof. Obtaining the arithmetic input without that machinery remains a distinct problem.

## 1. One scale exponent

For $J\ge100000$ put
$$
\beta_J=\tfrac12+\frac{51}{2J+100}.
$$

[GreenGrid.Guard and Pair](GreenGridScale.lean) fix $J$ first. For each admissible scale parameter record $P$ with $P.J=J$, there is a base $q>1$ such that for unboundedly many $k$, every scale with $b=q^k$ has no excess for any of the tested directions. The two tests use the identity over $\mathbb Q$ and all nonidentity directions over $F$, respectively. The bases and sets of good powers can be different. The historical control theorem supplies stronger quantifiers.

If a mean residue is nonzero at $\beta_J<\Re z<1$ and has the required sign at real arguments, the fixed-$J$ selection [vanish](GreenGridScale.lean) uses `AxisMean.select` and `OrbitAny.rounded` to force an excess for every sufficiently late power of the selected base. One common power contradicts the guard.

Apply this first to the rational identity. The real-axis sign follows from nonvanishing of the rational zeta function on $(1/2,1)$. This gives zero rational order at the tested $z$. Apply it next to the mean over nonidentity automorphisms fixing $\mathbb Q$. Its residue is the difference of the normalized orders divided by the size of the layer. If the difference is nonzero, the layer is nonempty. The real-axis sign uses the same rational real nonvanishing and nonnegative field orders. A field zero at this $z$ would now give a forbidden nonzero residue. Together with nonvanishing at and to the right of one, [clear](GreenGridScale.lean) proves that the pole-removed continuation is nonzero on $\Re z>\beta_J$.

## 2. Moving the contour

Fix $\beta_J<t<1$. For an intermediate vertical line $\beta_J<a<t$, the radius
$$
R=\frac{(2-a)+(2-\beta_J)}{2}
$$
of the disk centered at $2+i\,\Im z$ leaves a positive buffer on both sides. The logarithmic derivative estimate now needs nonvanishing only inside that narrower half-plane. Subtracting the split-prime correction keeps the unit pole at one. [GreenGridStrip](GreenGridStrip.lean) and [GreenGridContour](GreenGridContour.lean) adapt the existing FieldGrowth, SplitPrefix and RationalShortPerron estimates. They give
$$
\left|d\sum_{\substack{p\le m\\p\text{ split}}}\log p-m\right|\le C m^t
$$
for $m\ge1$. Subtract the prefixes at $i$ and $\lfloor i/2\rfloor$ to get $|f_F(i)|\le C' i^t$ for all sufficiently large $i$.

## 3. Direct summation on the progression

[GreenGridPower](GreenGridPower.lean) only needs the one-sided estimate $f_F(i)\le C i^{1/2+\varepsilon}$ on the sampled cells. For $0<\varepsilon\le1$ use $i h_i\le i^{-1/2}$ and Bernoulli's inequality at $-n/i$. For $i\ge n$ this gives

$$
\varepsilon n h_i[f_F(i)]_+
\le C\varepsilon n i^{\varepsilon-1}
\le C\big(i^\varepsilon-(i-n)^\varepsilon\big).
$$

The last differences are nonnegative. Even a subset of the multiples between $n$ and $n^r$ is bounded above by the full telescoping sum. The result has no extra logarithm.

$$
T_F(n,r)\le\frac C\varepsilon n^{r\varepsilon-1}.
$$

For the cube choose $J=100000$, $\varepsilon=1/3923$. The strict inequality $51\cdot3923=200073<200100$ puts the required prefix exponent above $\beta_J$. The rate is $1-3/3923=3920/3923$.

For $r\ge3$ and $0\le p<1$, put $\varepsilon=(1-p)/r$. [rate_of_pair](GreenGridPowers.lean) needs precisely the strict margin
$$
51r < (1-p)(2J+100)
$$
for this choice of contour. Taking $J=\max(100000,51r)$ suffices for $p=1/2$. Arbitrarily large successful $J$ therefore suffice for the entire [tail budget](GreenGridPowers.lean). Each power can use one $J$ fixed before $n$.

## Verification scope

Ten new Lean 4.37.0 proof files produced 36 axiom reports. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`. The direct cubic declaration walk reaches 19,726 project declarations in 953 modules. The all-powers budget reaches 19,728 in 954 modules. Both walks reach the matrix obstruction. The final application uses the earlier forward implication separately. The checks reuse the project's pinned dependencies.

A separate local kernel replay started with imports Mathlib and Lean (11,701 foundation modules). The checker selected the project declarations reached by the following seven roots, following their types, bodies and inductive constructors.

- GreenGrid.Historical.cubic and GreenGrid.Historical.cubic_limit
- GreenGrid.Historical.rate and GreenGrid.Historical.fixed_range
- GreenGrid.Historical.eventual_progression and GreenGrid.Historical.all_powers
- GreenGrid.budget_of_unbounded

The checker rejected project axioms, placeholders, unsafe and partial declarations. It required the historical matrix obstruction, fixed-scale selection, restricted contour and power summation. It excluded the project's DedekindZetaRH predicate, the earlier RH-to-price implication, the assembled historical ERH theorems and the later all-field application from this first stage. Lean's kernel accepted 19,745 selected project declarations. Only then did the checker extend this environment by 16,741 declarations for GreenGrid.Historical.via_progression. These counts refer to the selected proof terms, with overlap counted once across the stages. The replay reused compiled objects. A clean source rebuild and an independently implemented kernel were outside this check.
