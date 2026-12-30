# One input law and the size of a menu of linear maps

The deterministic argument in [Transfer](Transfer.md) has a distributional consequence. It applies to all maps in a fixed menu even if one chooses a map **after** seeing the signed list.

Fix \(w\ge12\), and choose the weights \(c_j\) from the proof of [Transfer](Transfer.md). Unused bins receive zero. A bin at \(b=|2j-w|=W\) receives \(400\), at \(b=W-4\) or exceptional \(b=3\) for \(W\equiv3\pmod4\) receives \(347\), and at \(b=1\) for \(W\equiv1\pmod4\) receives \(199\). Every other used bin receives \(248\). Set
\[
 C=\sum_{j=0}^w c_j\le124w+328,\qquad K=\frac{81}{16}C .
\]

Draw a signed network \(Y\) by choosing \(j\) with probability \(c_j/C\), taking saturated split \((j,w-j)\), then choosing every entry of all four local tables independently and uniformly in \(\{-1,0,1\}\). For every linear map \(\Psi\) from four-tensors over the rationals to finite rectangular matrices,
\[
 \mathbb E\mathop{\mathrm{rank}}\nolimits\Psi(Y)\ \ge\ K^{-1}\mathop{\mathrm{rank}}\nolimits\Psi(X).
\]
In fact, if \(R_j\) is the maximum rank on unrestricted networks at split \((j,w-j)\), the transfer proof gives \(\mathop{\mathrm{rank}}\nolimits\Psi(X)\le\sum c_jR_j\). Each group at bin \(j\) packs into precisely this split, so no maximum over the other splits is needed. The [grid averaging argument](SignedRank.md) at that split gives conditional expected rank at least \(16R_j/81\). Summing yields the claim. Uniform \(j\) over all \(w+1\) choices is also possible with \(K=2025(w+1)\), from \(c_j\le400\). The same uniform bound for \(1\le w<12\) follows by using [SignedRank](SignedRank.md), charging each boundary pair or interior group separately to its own saturated split. A boundary charge pair is already at a saturated split, with at most four such pairs per split. There is at most one interior group per split and each costs at most \(198R_j\). Thus \(4\cdot49+198<400\) suffices at each split.

## Stacked rank

For a fixed map let \(T=\mathop{\mathrm{rank}}\nolimits\Psi(X)>0\). Restrict its columns **once** to \(T\) independent columns of \(\Psi(X)\). Write \(\rho_r\) for the rank of the vertical stack of the resulting matrices on \(r\) independent draws of \(Y\). Its common kernel \(V_r\) has dimension \(T-\rho_r\). The restriction to these columns ensures that this deficit stays nonnegative even if the original map has many redundant columns at the target.

Conditional on the first \(r\) draws, apply the input law to the map restricted to any basis of \(V_r\). The restricted target is injective there. By rank-nullity, the next rank gain on the stack equals the rank on this subspace. Hence
\[
 \mathbb E[T-\rho_{r+1}\mid V_r]\le(1-1/K)(T-\rho_r),\qquad
 \mathbb E[T-\rho_r]\le (1-1/K)^rT .
\]
The full vertical stack \(A_r\) has rank at least \(\rho_r\). Its normalized positive deficit satisfies
\[
 \mathbb E\left(1-\frac{\mathop{\mathrm{rank}}\nolimits A_r}{T}\right)_+
 \le (1-1/K)^r .
\]
For every \(0\le\eta<1\), Markov's inequality proves
\[
 \mathbb P\{\mathop{\mathrm{rank}}\nolimits A_r\le\eta T\}
 \ \le\ \frac{(1-1/K)^r}{1-\eta}.
\]

## Consequence for a list-dependent choice from a menu

For a fixed menu of \(m\) maps with positive target rank, a union bound gives the necessary condition
\[
 \boxed{m\ge (1-\eta)(1-1/K)^{-r}\ \ge\ (1-\eta)\exp(r/K)}
\]
if every signed list of length \(r\) has **some** map in the menu with stack rank at most \(\eta\) times its own target rank. The last inequality uses \(1-x\le e^{-x}\). For unequal requirements \(\eta_i\), the corresponding necessary condition is \(\sum_i(1-\eta_i)^{-1}\ge(1-1/K)^{-r}\). No independence between different maps is assumed.

At fixed \(h,b,E\) the [bounded matrix criterion](Review.md) needs \(\eta=h/(h+b+E+6)<1\). A menu indexed by exactly \(d\) bits then needs \(d\ge r/(K\log 2)+\log_2(1-\eta)\). At \(r=\lfloor2^{w/D}\rfloor\) and fixed positive integer \(D\), this is an exponential lower bound in \(w\) on the number of selection bits. This lower bound concerns selection from a fixed family. A fixed source restriction can be included as part of one map, and a choice among several restrictions after seeing the list must count the corresponding maps separately. The argument imposes no computational lower bound for finding a separator.

There is also a full-rank probability bound on the selected \(T\) columns. The deficit is integer, so the chance it is positive is at most \(T(1-1/K)^r\). For a menu with
\[
 \sum_i T_i<(1-1/K)^{-r}
\]
one signed list attains full rank on **all** of the chosen target bases at once. All these bounds concern the actual list with repeats allowed.

## Target rank excess on the entire source space

For the unreduced source, write \(B=\Psi(X)\), \(V_j=\ker A_j\), and
\[
 e_j=\mathop{\mathrm{rank}}\nolimits(B|_{V_j})
 =\mathop{\mathrm{rank}}\nolimits\begin{bmatrix}A_j\\B\end{bmatrix}-\mathop{\mathrm{rank}}\nolimits A_j .
\]
This excess need not equal the positive deficit in the earlier estimate. For example a target row \((1,0)\) and one reading row \((1,1)\) have excess one and deficit zero. Put \(c_j=\mathop{\mathrm{rank}}\nolimits(A_j|_{\ker B})\), and let \(D\) be an upper bound for \(c_j\) on every list, for example the dimension of the common source minus \(T\). Rank-nullity gives
\[
 \mathop{\mathrm{rank}}\nolimits A_j=T-e_j+c_j .
\]
The excess is nonincreasing and \(c_j\) is nondecreasing. Each step's expected rank gain is at least \(e_{j-1}/K\) by applying the input law on \(V_{j-1}\). Summing the expected gains and using the identity above yields
\[
 \frac{\mathbb E e_r}{T}\le
 \min\left(1,\frac{1+D/T}{1+r/K}\right).
\]
In particular when the normalized extra dimension \(D/T\) is uniformly bounded, the normalized target excess goes to zero as \(r/K\) tends to infinity. If \(D=0\) the earlier exponential estimate applies directly.

A sharper probability estimate allows a union over menus in this version too. Fix \(0<\delta\le1\). Before draw \(j\) choose a subspace \(U\subseteq V_{j-1}\) of dimension \(e_{j-1}\) on which \(B\) is injective. Let \(Z_j\) be the rank of the next reading on \(U\) divided by \(e_{j-1}\), or one if that dimension is zero. It lies in \([0,1]\) and has conditional expectation at least \(1/K\). For \(\lambda>0\) convexity gives
\[
 \mathbb E[\exp(-\lambda Z_j)\mid\text{past}]
 \le 1-(1-e^{-\lambda})/K .
\]
On the event \(e_r\ge\delta T\), each such restricted rank is bounded by the gain in stack rank. Therefore
\[
 \sum_{j=1}^r Z_j
 \le\sum_{j=1}^r\frac{e_{j-1}-e_j+c_j-c_{j-1}}{e_{j-1}}
 \le\log(1/\delta)+\frac{D}{\delta T}.
\]
The last step uses \(1-x\le-\log x\). Iterating the conditional estimate and applying Markov gives
\[
 \mathbb P\{e_r\ge\delta T\}
 \le\exp\left(\lambda\left[\log(1/\delta)+\frac{D}{\delta T}\right]
            -\frac{r(1-e^{-\lambda})}{K}\right).
\]
A union bound over maps with a common bound on \(D/T\) now controls even the choice of a target-injective subspace **after observing the list**. Indeed if the stack has rank at most \(\eta s\) on a chosen \(s\)-dimensional subspace where the target is injective, the intersection with \(V_r\) has dimension at least \((1-\eta)s\), which forces \(e_r\ge(1-\eta)s\). The probability bound has a fixed positive \(\delta\) when \(s/T\) is bounded below and \(\eta\) stays below one by a fixed amount. No such dimension or fraction assumption is implicit in the earlier fixed-menu statements.
