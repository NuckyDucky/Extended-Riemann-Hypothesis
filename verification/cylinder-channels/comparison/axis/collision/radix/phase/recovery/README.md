# Rebuild a field function and test two indices with the same matrix

The [all-field proof](RecoveryERH.lean) uses one matrix identity twice. On the analytic side the identity recovers two different field readings from one array before forming their quotient. On the price side it realizes two simultaneous equality tests as a trace. This is where the Super Zeta series and the twelve-class prime cylinder meet in the calculation.

* [Run the two-cubic example](#try-it-with-two-cubics) using Python's rational arithmetic.
* [Read the original comparison and the field argument](../ARGUMENTS.md) for the steps before and after the matrix calculation.
* [Check the routes inside the proof](#what-lean-checked) to see where both uses enter.

## 1. Start with actual measurements

At stage $n\ge8$ put $x_n=1-1/n$ and $N=4^n$. From the [unit spectrum](../../../../../../../../lean-ideal73/SuperZeta/UnitSpectrum.lean) use the Dottie square and the first $N$ pairs of conjugate squares. Sum their complex powers with exponent $-x_n$ and subtract the entire correction $E(x_n)$ to get $R_n$. For $F=\mathbb Q,K$, form

$$
I_{F,n}=\sum_{1\le m<N} a_F(m)m^{-2x_n},
\qquad
u_K(n)=\left(\frac{R_n}{I_{\mathbb Q,n}}\right)^{[K:\mathbb Q]}(2x_n-1)I_{K,n},
$$

where $a_F(m)$ counts integral ideals of norm $m$. For $\mathbb Q$ this only requires $(2x_n-1)R_n$. In another field the ideal counts carry the additional arithmetic information.

[The two tail estimates](../prefix/README.md) show that for each field there is an entire $H_K$ and a constant $C_K\ge0$ such that

$$
|H_K(x_n)-u_K(n)|\le C_K2^{-n}
$$

for every sufficiently large $n$. The inputs include exact root positions and the given correction. Our reconstruction accepts **any** sequence $u$ with this eventual error bound for an entire $H$. It uses no values of $H$ or its derivatives as inputs.

## 2. Recover one Taylor coefficient

Write $a_j=H^{(j)}(1)/j!$. Fix $k$ and let

$$
r_i=-1/i,\quad V_{ij}=r_i^j,\quad W=V^{-1},
\qquad 1\le i\le k+1,\quad 0\le j\le k.
$$

The nodes are distinct. Use the $k+1$ values $u(n),u(2n),\ldots,u((k+1)n)$. The row formula is

$$
B_{k,n}(u)=n^k\sum_{i=1}^{k+1}W_{ki}u(in).
$$

Since $x_{in}-1=r_i/n$, the evaluation vector of the degree-$k$ Taylor polynomial is $V(a_0,a_1/n,\ldots,a_k/n^k)^T$. The last inverse row discards the first $k$ coordinates exactly. Multiplying by $n^k$ gives $a_k$ for the polynomial at every positive $n$. [RecoveryMatrix](RecoveryMatrix.lean) proves this cancellation and writes the error as a finite sum.

For an entire $H$, $M_H=\sum_{j\ge0}|a_j|$ is finite by absolute convergence at $2$. The Taylor tail at $x_{in}$ has norm at most $M_H/n^{k+1}$. After multiplying by $n^k$, the error in each sampled entry is therefore at most

$$
Cn^k2^{-n}+\frac{M_H}{n}.
$$

For fixed $k$ the sum of the absolute values in the last inverse row is a constant. [RecoveryLimit](RecoveryLimit.lean) takes the limit of that finite linear combination. [RecoverySeries](RecoverySeries.lean) then proves convergence of the outer series and its value everywhere,

$$
\widehat H_u(s)=\sum_{k=0}^{\infty}
       \left(\lim_{n\to\infty} B_{k,n}(u)\right)(s-1)^k=H(s).
$$

The order of the two operations matters. This proof takes $n\to\infty$ separately for each fixed $k$. It asserts no uniform numerical stability as $k$ grows. A separate uniqueness result allows an entire candidate to agree to the prescribed accuracy only on an unbounded subsequence. Computing the row itself uses the indicated multiples of $n$.

## 3. Put two fields into one array

Take a row $v_a$ of the [twelve-class matrix](../../../../../../source/CylinderTwelve.lean) and let $d_a=m_av_a/24$ with class size $m_a=1,3,2$ for identity, swap, turn. The [normalized Gram identity](../rooted/CylinderWire.lean) gives $d_a^Tv_b=\mathbf1_{a=b}$. For a word multiply the entries letter by letter. The identity persists for every word length.

Use two distinct turn slots $p,q$. For upper and base sequences $u,v$ store the array of $12(k+1)$ entries

$$
P_{i,c}=u(in)v_p(c)+v(in)v_q(c).
$$

The addresses specify which series was put where. The formula takes both series as input. It does not infer a prime's Frobenius class from a Taylor coefficient.

The reader for the pair $(j,a)$ is $D_{j,a}(i,c)=W_{ji}d_a(c)$. Against a column $V_{ih}v_b(c)$ its bilinear pairing is

$$
\sum_{i,c} W_{ji}d_a(c)V_{ih}v_b(c)
=(WV)_{jh}\,d_a^T v_b=\mathbf1_{j=h}\mathbf1_{a=b}.
$$

[RecoveryJoint](RecoveryJoint.lean) proves the factorization for any sample vector, before specializing to a monomial column. [RecoveryPacket](RecoveryPacket.lean) applies it to the two field sequences.

$$
n^k D_{k,p}^T P = B_{k,n}(u),\qquad
n^k D_{k,q}^T P = B_{k,n}(v).
$$

The other field cancels at each finite stage. For $k=1$ the last row is $(-2,2)$. One 24-entry array gives $2n(u(2n)-u(n))$ and $2n(v(2n)-v(n))$. The limits are the two first derivatives at one.

## 4. Price the same pairs

Write $C_a$ for a joint column and $D_a$ for its reader, with $a$ now a pair consisting of an order and a cylinder word. Use the nonconjugating transpose. Form the rank-one matrices $E_{ab}=C_aD_b^T$. The pairing above gives

$$
E_{ab}E_{dc}=\mathbf1_{b=d}E_{ac},\qquad
\Re\,\mathrm{tr}(E_{ab}E_{dc})=\mathbf1_{a=c}\mathbf1_{b=d}.
$$

For example when $w=6$, split the 64 labels into eight Taylor indices and eight three-bit turn words. Order $k=7$ supplies the first eight indices, and the second factor uses only two of the twelve letters at each position. In general [RecoveryPrice](RecoveryPrice.lean) uses $2^{\lfloor w/2\rfloor}$ orders and $\lceil w/2\rceil$ letters. The ambient coordinates have size $(k+1)12^\ell$ for a word of length $\ell$.

The cost test bounds the **competing products**. For fixed integers $A\ge0,D>0$, at width $w$ it allows at most $2^{\lfloor w/D\rfloor}$ terms of the form $\mathrm{tr}((T_2^TT_1)(T_4^TT_3))$. The entries are signed integers of magnitude at most one with total internal bit width at most $w$. The coefficients have a common denominator $2^{(A+9)w}$ and integer numerators of magnitude at most $2^{(2A+9)w}$. The approximation must hold on all four-label inputs with error at most $2^{-Aw}$ modulo $2^{Aw}$.

Any injective joint code gives the same target values as the cylinder code. In the other direction the split above gives an injective joint code for every width. Both conversions keep the entire competitor list and every modular witness. This proves equivalence of the two price obstructions. It does not set a cost for constructing the inverse table or computing the samples.

The proof now applies [the compression argument](../ARGUMENTS.md#4-why-the-price-can-see-arithmetic) to the corresponding local rules. Its two cuts on the same host force an odd integer within $1/2$ of zero. Thus some fixed exponents defeat every offered joint code on unboundedly many widths. [The plane price and digit construction](../ARGUMENTS.md#5-supply-the-opposite-inequality) turn this into control on all scales at arbitrarily late powers.

## 5. Use the two series in the prime comparison

For an extension $K/F$ of degree $t$, [RecoveryChannel](RecoveryChannel.lean) takes both sides of the decoded array, divides each by $2s-1$ and forms the quotient of the upper side by the $t$-th power of the base. Identification with the field models gives

$$
\frac{A(s)^{[K:\mathbb Q]}\zeta_K(2s)}
     {(A(s)^{[F:\mathbb Q]}\zeta_F(2s))^t},
\qquad A(s)=2\pi^{-2s}(2^{2s}-1).
$$

The common powers of $A$ cancel. Orders on punctured neighborhoods make this valid for the residue calculation even at simultaneous zeros or the pole. In the degree-24 over degree-eight layer the exponent is three. The quotient has order $2$ at $s=1/2$, hence the turn residue is $2/48=1/24$. A zero upstairs of order $h$ above a nonzero base contributes $h/48$.

[RecoveryTower](RecoveryTower.lean) uses the nonzero residue to force a prime excess at every sufficiently late power. The matrix comparison supplies arbitrarily late powers on which every scale passes the determinant test. Choose one such power after the threshold and use the failing scale supplied there. The strict determinant inequality and its failure concern the same primes. The rational start, the cleared base, one fixed turn, the two-moment grid and the lift through Galois overfields give the conclusion for arbitrary number fields.

For the recovered entire function all zeros with positive real part have real part $1/4$. Since $A$ is nonzero there, changing variables by $z=2s$ gives the all-field statement on the line $\Re z=1/2$. The forward proof invokes no previous all-field endpoint.

## Try it with two cubics

Run `python packet_demo.py` with Python 3.10 or newer. [The example](packet_demo.py) uses exact fractions. Put $h=s-1$ and choose

$$
U(s)=3+2h+5h^2+7h^3,\qquad B(s)=2-3h+11h^2-5h^3.
$$

The order-two row is $(3,-12,9)$. Use the two polynomials at $x_n,x_{2n},x_{3n}$ to fill one array. The outputs after scaling are $5-77/(6n)$ and $11+55/(6n)$. At $n=8$ they are $163/48$ and $583/48$. The cubic terms explain the remaining error. The order-three calculation returns $7$ and $-5$ exactly, and the other ten slots return zero. This illustrates the finite operators in isolation. It is a polynomial exercise with no numerical assumptions about zeta zeros.

## What Lean checked

[RecoveryPaths](RecoveryPaths.lean) checks the displayed all-field statement by definitional equality. It also checks seven chains of direct references in the proof bodies. In particular, both sides of the field packet and both directions of the price transfer reach `Joint.factor`. Both price directions and the analytic reconstruction reach `inverse`. The saved [trace](evidence/report.json) records one shortest path for each of 198 watched theorems and checks 317 exclusions.

[The build record](evidence/build.json) covers nine Lean modules and 62 axiom reports. [The fresh replay](evidence/replay.log) starts with an empty kernel at trust zero and returns `BODY_EQUAL` on `FieldTarget.Recovery.supplied_erh`. Its closure has 164,658 declarations in 5,486 modules. Only `propext`, `Classical.choice` and `Quot.sound` are present as axioms. See [the staging manifest](evidence/manifest.json) and [object hashes](evidence/replay.json) for the 989 staged modules and 937 staged objects reached by the proof.

The proof uses [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) under [Apache 2.0](../../../../../UPSTREAM-LICENSE). The same 760 of 798 imported OpenAI modules contribute as in the prefix proof. The achieved change is a joint construction and a direct reconstruction formula. The analytic continuation, compression and compatible price results retain their sources.

Run in this directory. Use the [pinned suppliers](../../../../README.md) and a new output directory for the final command.

```sh
python -B -X utf8 verify_recovery.py
python -B -X utf8 verify_recovery.py --path FieldTarget.Recovery.Joint.factor
python -B -X utf8 verify_recovery.py --path FieldTarget.Recovery.base_read
python -B -X utf8 verify_recovery.py --path FieldTarget.Recovery.convergence
python -B -X utf8 verify_recovery.py --upstream /path/to/math/lean --prepare /path/to/new-directory --build
```
