# One measurement and every high prefix

This note uses the digit prime \(Q\) with \(q=Q.q\ge10^6\) over a number field. Let \(d\) be the degree and \(a=\log q/100\). A measurement at depth \(k\) on \(n>0\) lanes consists of a finite nonempty sample space, a view, low observations and one integral output vector \(y\). Write \(Z_i\) for the actual \(i\)-digit high tuple of \(y\), following the shift \(s.m\). Write \(g_i\) for the normalized joint gain of reporting \(Z_i\).

## The strongest witness order

[ByChain.receiver](PulseChain.lean) fixes a price pair satisfying both product formula and reduction. It also fixes a size exponent, two precision constants, the three permanent losses \(M,V,L\) of the [carry comparison](Pulse.md), and a gain \(T>0\). The corresponding first strictly profitable slot counts are \(m,v,\ell\), in descending order. These are slot counts. The scale has its own shift \(s.m\).

For every sufficiently late regular scale, the longest allowance fits. For every sufficiently large lane count at this scale, **every** fitting choice \(k\ge\ell\) has one sample chosen before the reports. The lane threshold can depend on the scale. The sample can depend on \(k\).

* Choose \(k=\ell\) for the lowest certified width. Then \(g_i\ge T\) for **all** \(i\ge\ell\), including \(i=v,m\). The reports are the actual high digits on the same integral vector. This does not require the longer maps to be onto.
* Choose \(k=m\) for full range. On that sample **every** high tuple occurs at every depth \(i\le m\). In particular a deterministic report \(f\) on any such prefix has gain in
  \[
    \left[\frac{\log|\mathop{\mathrm{range}}\nolimits f|}{100n}-D_s,\
          \frac{\log|\mathop{\mathrm{range}}\nolimits f|}{100n}\right],
    \qquad D_s=L+\mathrm{remainder}(Q,I,I',s).
  \]
  This choice pays the longer height allowance.

The construction is [Channel.from_labels](PulseChain.lean). [Universal.prefix_all](PulseDepth.lean) cuts the full range using surjectivity of the digit truncation. The lower bound holds for arbitrary prices at the construction step. The upper bound uses the compatible reduction. [Half.more](../orb-arithmetic27/WingRange.lean) compares the normalized gains beyond \(k\).

## An exact extra alphabet and one loss budget

[OrbFibre](OrbFibre.lean) separates a finite source into the already known value and a coordinate in a common fibre. A surjective additive map has such fibres by translation. We use a set-theoretic equivalence. It need not be additive.

For \(i\le j\), the full \(j\)-digit tuple has exactly \(q^{n(j-i)}\) possible completions over each prefix of length \(i\). If \(Z_j\) is onto, any supplementary alphabet sufficient to reconstruct \(Z_j\) given \(Z_i\) needs at least that many symbols. [prefix_space and prefix_minimum](PulseDepth.lean) prove both statements, including the zero-length case. This count concerns an exact lossless message. The price can be lower.

For any measurement, regardless of surjectivity,
\[
  0 \le g_j-g_i \le a(j-i).
\]
Indeed an extra copy of the residual coordinate suffices to recover the longer answer. The price of that copy gives the upper bound. Refinement gives the lower bound. On the constructed sample \(D(i)=ai-g_i\) is increasing in the weak sense and \(0\le D(i)\le D_s\) through depth \(k\). Thus for **any** increasing sequence \(i_0,\ldots,i_r\le k\),
\[
  0\le \sum_{b<r}\big(a(i_{b+1}-i_b)-(g_{i_{b+1}}-g_{i_b})\big)
    = D(i_r)-D(i_0)\le D_s.
\]
One loss covers the entire sequence. Charging it at every extension would be wasteful.

## Connection to actual excess

[PulseFamily.test](PulseChain.lean) takes the shortest fitting measurement and reports its longest displayed tuple. [ByChain.no_excess](PulseChain.lean) applies the existing excess upper bound to that very measurement. Its strictly positive lower gain is fixed before the scale. The adverse upper bound tends to zero for fixed regularity parameters. The proofs of control, field recovery and the project ERH statement retain those analytic inputs.

Direct compiler reports cover [the fibre calculation](OrbFibre.log), [the nested readouts](PulseDepth.log) and [the price application](PulseChain.log). They are separate from a cumulative kernel replay. The further [arithmetic and price arguments](LongerRoute.md#L824) identify the physical suffix and suggest where to look for sharper bounds.
