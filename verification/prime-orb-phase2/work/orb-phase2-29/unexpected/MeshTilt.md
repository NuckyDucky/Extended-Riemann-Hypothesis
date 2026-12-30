# A polynomial number of original painted rows for the entire Gaussian mesh

**Written theorem.** With one fixed selector on the mesh and access to the individual [paintRow](../../../../liu-cylinder/LiuAverage.lean#L25) readings, \(O(T^2)\) scalar observations in total determine every mass on that mesh to \(o_\delta(\exp((-1/2+3\delta)T))\). Each observation needs \(O_\delta(T)\) bits. Every observation uses a center from the original allowed mesh, its own exact closed support, its original kernel and the original selector. The largest factorial endpoint is at most \(e^{3T/2}\).

Two facts work together. Binary digits of reciprocal primes are central binomial carries. Translation of a Gaussian through one variance multiplies its weight by the prime up to a common factor. The required translated center may be outside the mesh. Local polynomial interpolation supplies its value, including at the extreme mesh positions. This access differs from [one-center sampling with early rows](PrimeBarrier.md).

## Observations

Fix \(0<\delta\le1/16\) and sufficiently large \(T\) depending on \(\delta\). Put
\[
 a=\delta/10^6,\quad v=a^2T,\quad H=aT,\quad h=50H,\quad
 G(y)=e^{-y^2/(2v)}/\sqrt{2\pi v}.
\]
For \(i\in\mathbb N,\ i\le\delta T^2\) write \(c_i=T-i/T\), \(P_i=\{p:|\log p-c_i|\le h\}\) and \(P_*=\bigcup_iP_i\). Let \(z_p\) be arbitrary **fixed across the mesh** real or complex labels of modulus at most two. Denote
\[
 b_j(p)=\lfloor 2^j/p\rfloor\bmod2,\qquad f_p=z_p\log(p)/p .
\]
The data and targets are
\[
 R_{i,j}=\sum_{p\in P_i} f_p G(\log p-c_i)b_j(p),\qquad
 M_i=\frac12\sum_{p\in P_i} f_p G(\log p-c_i)(1-1/p).
\]
In the [existing field notation](../../../../liu-cylinder/LiuAverage.lean#L92), use \(z_p=(1-\theta{\bf1}_{p\mid D})/(1-\theta/d)\), where \(d\) is the degree. On all supports require \(p\mid D\) exactly for the splitting primes. [selector_spec](../../../../liu-cylinder/LiuAverage.lean#L206) gives a single such \(D\). The original mass is then \(M_i\). For \(1\le j\le J=\lfloor 3T/(2\log2)\rfloor\) take \(n=2^{j-1}\). Since \(\log p>0.9T\) on \(P_*\), \(2n=2^j\le e^{3T/2}<p^2\). Thus [paint_eq](../../../../liu-cylinder/LiuAverage.lean#L122), [decode_eq](../../../../liu-cylinder/LiuAveragePhase.lean#L84) and [carry_eq](../../../../liu-cylinder/LiuAveragePhase.lean#L107) identify \(R_{i,j}\) with precisely the requested row. Its index lies within the [existing length](../../../../liu-cylinder/LiuAverage.lean#L16).

## A common sample list

Put \(q=\lfloor H/100\rfloor\) and sample every \(j=1,\dots,J\) at every \(i\) divisible by \(q\) in the allowed mesh. At late scales \(q\ge H/200\), so there are at most \(1+2\cdot10^8T\) selected centers with spacing \(\Delta=q/T\) between \(a/200\) and \(a/100\). This constant is conservative. It establishes the order of growth, without a practical crossover claim.

At each selected center form \(Y_i=\sum_{j=1}^J2^{-j}R_{i,j}\). For a target \(c=c_i\), put \(w=c+v\). Take \(m=\lceil T\rceil\) consecutive selected centers starting from a block containing the selected center nearest \(c\), shifting the block inward at either end. Any such block works. Let \(P_c\) interpolate the values \(Y\) on those nodes with degree at most \(m-1\). Use the single estimate
\[
 \widehat M_i=\tfrac12 e^{c+v/2}P_c(c+v).
\]
The nodes are the same for all prime labels. The result still holds with an arbitrary absolute error up to \(e^{-6T}\) in every individual \(R_{i,j}\).

## Proof

**Binary identity.** The recurrence \(\lfloor2^j/p\rfloor=2\lfloor2^{j-1}/p\rfloor+b_j(p)\) gives
\[
 \beta_p=\sum_{j=1}^J 2^{-j}b_j(p)=2^{-J}\lfloor2^J/p\rfloor,\qquad
 0\le1-p\beta_p<p\,2^{-J}.
\]
Introduce an entire function solely for the proof,
\[
 F(w)=\sum_{p\in P_*}f_p\beta_p G(\log p-w).
\]
The sum is finite. The harmonic sum bound and \(0.9T<\log p<1.1T\) give \(\sum_{P_*}|f_p|/\sqrt{2\pi v}=O_\delta(T^{3/2})\). Since \(0\le\beta_p\le e^{-0.9T}\), at selected centers
\[
 |F(c_i)-Y_i|\le O_\delta(T^{3/2}e^{-0.9T}e^{-1250T})+e^{-6T}.
\]
Indeed all omitted primes have distance greater than \(h\) from that center and \(h^2/(2v)=1250T\). The last term allows noisy observations since the binary weights sum to less than one. No unobserved tail needs to be measured.

**Interpolation.** Every chosen node has distance at most \(m\Delta+v\le H/40\) from \(w\) for late \(T\), including at either end. For any real \(t\), Cauchy's derivative bound on \(|\zeta-t|=H\) gives
\[
 |F^{(m)}(t)|/m!\le O_\delta(T^{3/2})e^{-0.9T+T/2}H^{-m},
\]
since the imaginary part of \(\zeta\) contributes at most \(\exp(H^2/(2v))=e^{T/2}\). The real interpolation remainder, applied separately to both components if necessary, costs at most \(O_\delta(T^{3/2}e^{-0.4T}40^{-m})\). The remainder is valid on the convex hull including the evaluation point, so extrapolation is covered.

For the data errors, the sum of absolute Lagrange weights is at most
\[
 \sum_{r=0}^{m-1}
 \frac{(H/(40\Delta))^{m-1}}{r!(m-1-r)!}
 =\frac{(H/(20\Delta))^{m-1}}{(m-1)!}
 \le \frac{(10T)^{m-1}}{(m-1)!}\le e^{4T}
\]
eventually, using \(n!\ge(n/e)^n\). Thus after multiplication by \(e^{c+v/2}\le e^{1.01T}\), all interpolation, cutoff and data errors together are \(O_\delta(e^{-0.9T})\).

**Tilt and truncation.** Completing the square yields the exact identity
\[
 e^{c+v/2}G(\log p-c-v)=pG(\log p-c).
\]
Consequently \(e^{c+v/2}F(c+v)\) has weight \(p\beta_p\) in place of \(1-1/p\). On \(P_i\), the absolute difference of these two multipliers is at most
\[
 p\,2^{-J}+1/p\le 2e^{-T/2+h}+e^{-0.9T}.
\]
On \(P_*\setminus P_i\), the new multiplier is at most one and the Gaussian supplies another \(e^{-1250T}\). Together,
\[
 \max_i|\widehat M_i-M_i|\le O_\delta\!\left(T^{3/2}e^{(-1/2+\delta/20000)T}+e^{-0.9T}\right)
 =o_\delta(e^{(-1/2+3\delta)T}).
\]
This is uniform over the allowed labels, including the fixed splitting multiplier. The proof uses no estimate on the number of primes in short intervals.

## Consequences and limitations

* In [LiuPrime.Test](../../../../liu-cylinder/LiuPrime.lean#L33) replace the mass by \(\widehat M_i\), using the common selector on the entire mesh. This is equivalent for each number field. In either direction increase the existential constant by one and discard a bounded initial interval of \(T\) for each fixed small \(\delta\). The allowed shifts and the two frequency quantifiers are unchanged. The reduction supplies no upper bound on the arithmetic values of the estimates.
* Raw row magnitudes are \(O_\delta(T^{3/2})\), so \(6T/\log2+O_\delta(\log T)\) fixed-point bits per scalar suffice. The estimates are linear combinations with sum of absolute coefficients at most \(e^{5.01T}\). One can also round each final multiplier to absolute error \(e^{-2T}\) with \(O(T)\) bits, since there are polynomially many terms. The sample transcript therefore takes \(O_\delta(T^3)\) bits for the entire mesh. This is an information bound on row values given the mesh parameters. It excludes the cost of constructing \(D\), resolving exact supports or computing the original rows.
* The [sparse signed inverse](OddInverse.md) remains useful for a single center or very early endpoints. The [prime-only obstruction](PrimeBarrier.md) fixes the center and limits the last endpoint to \(e^{c+\delta T/100}\). The present scheme uses both a wider endpoint range and the common labels across shifts. It does not address arbitrary later label queries from a fixed compressed record.

The [previous interface audit](SparseTest.md#evidence-and-scope) identifies the shared loaded files and source hashes. The polynomial mesh result is written mathematics. No further Lean build was run.

## Reproducible checks

[PrimeRead.py](PrimeRead.py) verifies the reciprocal truncation exactly on 31 distinct prime examples. Its separate decimal calculation checks the Gaussian tilt and both directions of polynomial interpolation at ideal spacing \(a/100\), in units of \(a\). These numerical checks do not simulate a mesh with asymptotically large \(T\) or replace the estimates. See [the alternatives using integrated rotations](Rotation.md) for a single center.
