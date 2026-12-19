# How slowly can I increase coefficient height?

I can let the largest coefficient grow as slowly as I like. For each requested integer height $H$, I only need **one** stage $n\ge H$ where every integer polynomial of degree at most $n$ and height at most $H$ has prime gap at least $-1$. There is no upper bound on how long I can wait. For a fixed number field $K$ this condition is equivalent to the critical-line statement for $\zeta_K$. See [sparse_box](SparseSuccess.lean).

I have two ways to measure the gap that remains. The [original cubic-field bound](s3-height/Residual.md) reached $10^{83}$. The [interpolation estimate](s3-height/Variation.md) now covers $H\le\min(n,10^{1200})$ at every stage $n$. A fixed ceiling still leaves the quantifier over every requested height open. The [two-reading criterion](PairGap.md) removes the polynomial search altogether. It asks for a nonincrease of the dyadic prime reading arbitrarily late. The [finite decrement calculation](s3-height/Decrease.md) reaches every step through $2^{66}$. Height here means the maximum absolute coefficient. For $7-12X+3X^{1000}$ it is $12$.

## Where the quaternion sign goes

At stage $n$ I take the [archimedean term minus the sum over prime ideal powers](SquarePrimeMatrix.lean) through log norm $2n$. Write $a_s$ for `entry K n s`. The coefficients in the row $z$ label the vertices. The arithmetic determines each edge weight $a_{i+j}$. The prime gap is

$$
Q_n(z)=\sum_{i,j=0}^n z_i z_j a_{i+j}.
$$

I split $z=u+v$ on disjoint sets of positions and [paint each vertex](OrientedCutoff.lean) with the pure quaternion $P_i=u_i\mathbf i+v_i\mathbf j+z_i\mathbf k$. Its coordinates are exactly those of `Triplet.paint` at $(u_i,z_i,0)$. This use of quaternions acts on coefficients. The Frobenius action on the original three corners determines a different reading at a prime.

The $\mathbf k$ component of $P_iP_j$ is $u_i v_j-v_i u_j$. Reversing the edge changes its sign while preserving its weight. The raw sum is therefore zero. I reverse the sign on **rows** belonging to $v$ before adding. The result is

$$
L=\sum_{i,j}a_{i+j}(u_i v_j+v_i u_j).
$$

This is the coefficient of $\varepsilon$ in $Q_n(u+\varepsilon v)$, with $\varepsilon^2=0$. The negative scalar reading $R$ of the same products is $2D+L$, where $D=Q_n(u)+Q_n(v)$. The [old Dottie axis](../../../dottie-returns/QuaternionPaint.lean) also reads twice the product $z_i z_j$ with the sign in `axis_edge`. The two reflected gaps and the excess are

$$
Q_n(u+v)=\frac{R+L}{2},\qquad Q_n(u-v)=\frac{R-3L}{2},
\qquad E=|L|-\frac{R-L}{2}=-\min\{Q_n(u+v),Q_n(u-v)\}.
$$

The sign choice can depend on the entire row. A reflection stays in the same coefficient box, and the unreflected row always participates in the minimum. Thus **the maximum excess is exactly the negative of the smallest gap on the box** for every rule for choosing masks. [envelope_iff](CylinderIntegration.lean) proves this as equality of all thresholds, at each finite stage.

## The two rates

For $0\le H\le n$ let $E_n(H)$ be the maximum excess just described. The zero polynomial makes it nonnegative. [AdaptiveHeight.lean](AdaptiveHeight.lean) proves both alternatives.

* If the field condition holds, eventually, simultaneously for all heights,
  $$
  E_n(H)\le \frac43(99/100)^n H^2.
  $$
  The factor $4/3$ comes from keeping the geometric sum $\sum 4^{-i}$ in the energy estimate.
* If the field condition fails, there are a fixed integer polynomial $z$ and an integer $D>0$ such that eventually **every** $D\le H\le n$ satisfies
  $$
  E_n(H)>\frac{H^2}{4D^2}.
  $$
  Take the [fixed witness](IntegerCylinder.lean) with $Q_n(z)<-1$ and $D=1+\sum |z_i|$. The row $\lfloor H/D\rfloor z$ fits. Its gap scales by the square of that multiplier, and $\lfloor H/D\rfloor\ge H/(2D)$. This one row works against every mask.

For any $H(n)\to\infty$ with $H(n)\le n$ eventually, it follows that the field condition is equivalent to $\liminf E_n(H(n))/H(n)^2=0$. The Lean statement `slowly_growing` uses every positive tolerance and arbitrarily late successes. Neither the height nor the mask has to be monotone.

At a chosen stage I can also use a positive model with weighted residual $e$ and one-sided prime tail $t$. The exact sufficient budget in [box_of_model](SparseSuccess.lean) is $H^2 e+t\le1$. [OrientedResidual](OrientedResidual.lean) specializes it to the $10^{83}$ calculation. The model and the two bounds remain hypotheses in Lean.

## The same late stages

Suppose the field condition fails. Choose a margin $M\ge1$ and a Newton prefix rule $B$. [joint_failure](CylinderIntegration.lean) gives one fixed polynomial, a minimum box size and a strength threshold. Fix any box at least that large and any strength $C$ above that threshold. After some stage, **all three statements hold at every later index**.

1. The same polynomial has excess greater than $M$ for every mask.
2. At the [Newton centre and radius](CylinderThesis.lean) for that index, some list length defeats every permitted stride and cutoff. The length can depend on the index.
3. The [recovering set](RecoveryJet.lean) in that fixed box has area greater than $\pi/(16C^2)$.

The index is common. The log-norm cutoff, Newton stride, Newton prime cutoff and geometric truncation play different roles. The proof gives no date of first failure or numerical conversion from a prime deficit to an area.

There is a useful converse in [alternating](SparseSuccess.lean). For every requested $R$, first fix a box index $b\ge R$ and strength $C\ge R+1$. At arbitrarily late stages $n$ it suffices that **one** of the following holds. The choice may vary with $n$.

* All rows in a box of some height $R\le H\le n$ have excess at most one.
* The whole Newton list condition holds at $n$.
* The recovery area is at most $\pi/(16C^2)$.

If the field condition fails, choosing $R$ large enough rules out all three options eventually. In the other direction the Newton condition holds at every stage.

## What Dottie and Super Zeta measure

At a point in a right-hand box let $p$ be the finite even truncation and $d$ its complex derivative. The same square-zero rule reads $M=|p|^2$ and $L=2\Re(\overline d p)$. For $C>0$ the following describe exactly the same site, including the strict boundaries.

$$
-4CM<L<-2CM
\quad\Longleftrightarrow\quad
|d+2Cp|^2<|d|^2<|d+4Cp|^2.
$$

A quarter turn $p\mapsto ip$ gives the missing angular component. [RecoveryJet](RecoveryJet.lean) proves this statement pointwise. An area estimate needs the whole set of such sites.

The original Dottie fold has a separate role. Its real root $d_0=\cos d_0$ supplies the squared root $d_0^2$ in the [unit spectrum](../../../../lean-ideal73/SuperZeta/UnitSpectrum.lean). At the fixed pair the return derivative is one and the centerline has strictly negative second derivative. In $0<\Re s<1/2$ the continued unit spectrum meets its entire correction exactly when $\zeta(2s)=0$. So the quarter-line condition for these meetings is equivalent to the **rational** field condition and hence to arbitrarily late quaternion tests for $\mathbb Q$. See [same_root and quarter_iff_field](DottieSpectrumCutoff.lean) and [quarter_iff_oriented](CylinderIntegration.lean). This step uses continuation in that strip. The series of roots by itself does not converge there.

For a different field $K$ the arithmetic test uses its own prime ideal powers and the field's own moments. A fixed Dottie orbit or a rational-field test cannot supply the missing field estimates.

## Verification

The [cylinder-thesis scope](../../../lean437/scopes/cylinder-thesis.json) imports the original rational calibration and the previously checked proofs. Run the [4.37 checker](../../../lean437/README.md) with `cylinder-thesis`. The local kernel replay covered 280 project modules, 5,261 declarations and 2,579 public theorems. It excluded both `OAI` and `OpenAI` imports. The statements above are conditional results and equivalences. The arithmetic bound for unbounded heights remains open.
