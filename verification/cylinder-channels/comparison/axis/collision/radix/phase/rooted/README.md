# A matrix obstruction and a proof in the Super Zeta variable

[RootedERH.lean](RootedERH.lean) proves $\mathrm{ERH}$ for all number fields. Read [the two arguments in order](../ARGUMENTS.md) for the common estimates. This page works out the two substitutions in the proof. The first changes what gets priced. The second changes which order detects a zero.

## The crossing as a product of cylinder matrices

Let $M$ be the [twelve-row decoder](../../../../../../source/CylinderTwelve.lean). Its input is an arithmetic class, with a residue slot and one of the three splitting types. Its columns read mass, parity and signed trace against four twists. If $m_i$ is the size of the corresponding conjugacy class, the row calculation gives

$$
\langle M_i,M_j\rangle=\frac{24}{m_i}\mathbf1_{i=j}.
$$

Put the scale factor on the reader only. Set $v_i=M_i$ and $u_i=m_i M_i/24$, considered as column vectors. For a word $x$ take the product of the appropriate coordinates, so $v_x$ and $u_x$ are the tensor products of their letter vectors. Now $u_x^T v_y=\mathbf1_{x=y}$ at **every** word length. [CylinderWire](CylinderWire.lean) forms the outer product $E_{xy}=v_x u_y^T$ and multiplies,

$$
E_{ab}E_{dc}=v_a(u_b^Tv_d)u_c^T=\mathbf1_{b=d}E_{ac},
\qquad
\mathrm{tr}(E_{ab}E_{dc})=\mathbf1_{a=c}\mathbf1_{b=d}.
$$

For example take $a=c$ a turn in residue slot zero and $b=d$ a turn in slot one. Each successful reader gives $2\cdot12/24=1$. Swapping $c$ and $d$ makes the trace zero. The order of the last two letters matters. This realizes the *opposite* pairs of a four-site problem in cyclic order $a,b,c,d$.

The competing products have a different shape. A term of width $w$ chooses nonnegative integers $u,v$ with $u+v\le w$, and four $2^u\times 2^v$ integer matrices $T_j(x)$, one per input. Entries may be $-1,0,1$. [CylinderShop.around](CylinderShop.lean) expands

$$
B(a,b,c,d)=\mathrm{tr}\left((T_2(b)^TT_1(a))(T_4(d)^TT_3(c))\right)
$$

as the sum over the four shared indices in the original local table rule. Each term may choose its own rectangle. There is no approximation at this step.

## What cannot be bought

[RootedPrice.Fit](RootedPrice.lean) first fixes a word length and **any** injection $e$ of the $2^w$ labels into words over the twelve classes. Write $C_e$ for the cylinder trace on the four encoded inputs. The fit asks for one list of terms and integer coefficients, fixed before seeing any input, with

$$
r\le2^{\lfloor w/D\rfloor},\qquad |c_i|\le 2^{(2A+9)w},
$$

and, for every quadruple, some integer $z$ for which

$$
\left| C_e-2^{-(A+9)w}\sum_{i=1}^{r}c_i B_i-2^{Aw}z \right|\le2^{-Aw}.
$$

Only $z$ may depend on the quadruple after the list is chosen. The statement proved as [matrix_obstruction](RootedERH.lean) is

$$
\exists A,D\in\mathbb N,\quad D>0,\quad
\forall W\ \exists w\ge W,\quad \neg\mathrm{Fit}(A,D,w).
$$

Thus one choice of rates defeats every injective coding at once on an unbounded set of widths. $A$ is allowed to be zero. Here is how each implication earns its place.

1. If the obstruction fails, every rate pair admits a fit at every sufficiently large width. Injectivity converts the target trace to the crossing. Move each coefficient onto one face. The signed entry bound and common exponent give the original table height rate $2A+9$, with the same input domain, width, error and modulus.
2. Use OpenAI's patch, compression and host constructions. On a single large scale apply the first cut to a diagonalizing host, then the second cut to its output. The sum of the two errors is at most $1/2$ modulo two. At one input the host exceeds the final small description by exactly one. The distance of an odd integer from zero is at least one. This proves the obstruction. The [upstream argument](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Final.lean) explains the contradiction. This proof calls its constituent results directly.
3. In the other direction, suppose prices could buy the crossing from the two planar pairings. The rational price test specializes to bounded integer annihilators on the mask columns. This is the implication in `rational_test`. [Finite phase selection](../AxisFejer.lean) and [simultaneous residues](../AxisResidue.lean) supply just such a fit on every sufficiently large width for every rate pair. Use the two distinct residue slots of a turn for a binary code. This contradicts step 2.
4. The resulting non-tree price supplies a plane price. Extend it to a compatible field price and reduction, combine the mirror and digit estimates, and use the scheduling argument to preclude excess. The [generated comparison](verify_rooted.py) specializes the earlier comparison to the matrix obstruction and keeps the field, scale and cost estimates. Run `--prepare` to read the resulting `RootedComparison.lean`.

The cylinder supplies the equality tensor and preserves the exact approximation budget in both directions. The lower bound on the cost of approximation comes from the two cuts and the host. Orthogonality alone proves the first trace identity.

## The order that drives the prime bound

[RootedOrders](RootedOrders.lean) sets $D_K(s)=A(s)^{n_K}\zeta_K(2s)$ with $n_K=[K:\mathbb Q]$ and $A(s)=2\pi^{-2s}(2^{2s}-1)$. Over the rationals this agrees with the continued unit root sum minus its entire correction, away from the assigned pole value. On $1/2<\Re s<1$, `root_series` identifies the ordinary sum of the squared-root powers. On the other side we use meromorphic continuation. Orders at the pole are determined on a punctured neighborhood.

For a relative layer of degree $t>1$ let $U=D_K/D_k^t$. The factor $A$ cancels. [RootedChannel](RootedChannel.lean) carries the actual prime series to $G(s)=2P(2s)$, including its convergence domain, weights, pole and principal part. Its rational residue is $-\mathrm{ord}_s D_{\mathbb Q}$. Its residue on the nonidentity mean is

$$
\frac{\mathrm{ord}_s U}{n_K(t-1)}
=\frac1{t-1}\left(\frac{\mathrm{ord}_{2s}\zeta_K}{n_K}
-\frac{\mathrm{ord}_{2s}\zeta_k}{n_k}\right).
$$

For the degree-24 turn this is the order divided by 48. At $s=1/2$ the order of the quotient is $+2$, and the prime series has residue $1/24$. Simultaneous zeros are handled by subtraction of orders.

[RootedTower](RootedTower.lean) proves that a nonzero order would force excess at every late power while the matrix comparison supplies arbitrarily late powers where every scale and direction passes. For the distinguished turn the proof uses the painted determinant and both grid moments. Lifting and descending gives `Quarter`, the quarter-line assertion in the open half-strip for every field. The implication to ERH checks the remaining region separately. `equivalence` proves both directions.

## Evidence

[The recorded trace](evidence/report.json) follows 125 theorem paths through 163,545 declarations. It excludes the earlier ERH assembly, `NoCrossing`, the final diagonal impossibility theorem and the optional `RootedPrice.obstruction` wrapper. The [phase proof](../README.md) and this proof use the same 760 OpenAI modules out of 798 imported. The separate root-series identification, the value of the quotient order at the pole and the reverse implication of the equivalence are companion results. The [build record](evidence/build.json) covers eight modules and 75 axiom reports. The [empty-environment log](evidence/replay.log) records the all-field target at trust zero. The [manifest](evidence/manifest.json) checks the source transformation. The [checker](RootedPaths.lean) also compares the public statement with its fully quantified form by definitional equality.

Use the [pinned build inputs](../../../../README.md) for the last command. The first two read the recorded evidence.

```sh
python -B -X utf8 verify_rooted.py
python -B -X utf8 verify_rooted.py --path CylinderWire.pair
python -B -X utf8 verify_rooted.py --upstream /path/to/math/lean --prepare /path/to/new-directory --build
```

The comparison uses [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) under [Apache 2.0](../../../../../UPSTREAM-LICENSE). The retained analytic, digit, geometry and tensor results remain part of the proof.
