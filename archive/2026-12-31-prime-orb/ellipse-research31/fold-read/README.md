# The joint prime-power test

Use the notation of [Fold31](../fold/README.md). The coefficient \(\Lambda_c(n)\) equals the actual weighted read of the inverse with the corresponding form table. For n away from prime powers, it vanishes. Indeed both zero and the unit are immediate, and every other such n is the product of two coprime integers exceeding one. The existing Scott.EllipseLog.composite_zero then applies with the actual inverse. It is only this **complete** read that vanishes away from prime powers.

For any finite set of whole norms S, any \(w:\mathbb N\to\mathbb R\), and independent exterior functions u,v, write
\[
 L(S,w;u,v)=\sum_{n\in S}w(n)
 \left[(u*(a_0\log))(n)-(v*(a_1\log))(n)\right].
\]
Associativity and the vanishing off prime powers give
\[
 L(S,w;u,v)=\sum_{n\in S}w(n)
 \sum_{\substack{d\mid n\\n/d\text{ prime power}}}
   \left[(u*a_0)(d)\Lambda_0(n/d)-(v*a_1)(d)\Lambda_1(n/d)\right].
\]
The formula accepts the singleton generating functions \(\mu_{0,x},\mu_{1,x}\) or the doubled positive-even masks. The prime-power condition applies to the quotient. The full norm can have many distinct prime factors.

At \(x=1\) both products in the inner sum reduce to the convolution unit. The difference is supported on actual turn prime powers:
\[
 L(S,w;\mu_{0,1},\mu_{1,1})=
       3\sum_{\substack{p^e\in S,\ e\ge1\\ a_1(p)=-1,\ 3\nmid e}}
                     w(p^e)\log p .
\]
Here the same prime power is counted once. The two reads at 23 cancel. Away from 23 the six-element trace table gives zero contrast on principal and inert powers, and three on the turn powers whose exponent is not a multiple of three. No bound on the weighted sum is assumed or proved.

For every fixed population k, put \(u_{c,k}(d)=1_{k_z(d)=k}b_c(d)\). The coefficient extraction rule is
\[
 (u_{c,k}*a_c)(n)=(-1)^k{\omega(n)\choose k}
       1_{\{n>0,\ \forall p\mid n,\ p>z\}} R_c(n).
\]
Indeed the left side is the coefficient of \(x^k\) in \((\mu_{c,x}*a_c)(n)\) and the right side follows by the binomial theorem. Convolution by \(\Lambda_c\) gives the same rule inside the paired reading. The displayed extraction argument is a written proof.

[VerifyRead.py](VerifyRead.py) and [Result.json](Result.json) give exact checks on both original ordered signed representation tables through 6,000. All 6,000 prime-power tests and 209,760 fixed-population coefficients pass, with 281 nonzero coupled log vectors. The earlier [discovery](Discover.json) connected the weighted read to the proof using regular at \(p\ne23\) and at_23 separately. [The earlier audit](BridgeAudit.json) verifies those paths. Polynomial.funext discovery instead found a [characteristic-polynomial evaluation](Dpoly.json) with an [audited Matrix.eval_charpoly application](PolyAudit.json). That supplier does not extract a singleton coefficient.

## Lean status

[FoldRead31](FoldRead31.lean) proves the joint tests, the doubly weighted positive-even fold and the exact x equal to 1 prime formula with eight ordinary axiom reports in [Check1.log](Check1.log). Lean also emits two style warnings at line 98. The shared worker took 7.34 seconds with peak 1,766.58 MiB physical and 8,502.95 MiB commit. The [receipt](Receipts.json) and ordered [library inputs](Libs.json) use the checked Fold31 object matching its source hash while the parent catalogue graph is pending. [Workflow](Workflow.json) records the current publication status. [AuditBoth](../fold/AuditBoth.ps1) checks object and source hashes, library order and exact pin readiness before each full audit. No transitive replay is claimed.

The fixed-population extraction and the sharp nonzero bracket range \([3/4,3/2]\) in [Sign](Sign.md) are written proofs with exact finite checks.

