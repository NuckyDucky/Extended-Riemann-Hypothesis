# Folding the complete singleton count

[E31.Fold](Fold31.lean) is a real arithmetic-function theorem for both of the actual discriminant −23 coefficient tables. Write \(a_c=\mathrm{coeff}\ c,\ b_c=\mathrm{invCoeff}\ c\), with c false for mass and true for signed. The input parameter x is any real number and the cutoff z any natural number, including cutoffs below the ramified prime.

For \(k_z(n)=\#\{p>z:v_p(n)=1\}\) put
\[
 \mu_{c,x}(n)=x^{k_z(n)}b_c(n),\quad
 R_c(d)=\prod_{p^e\Vert d} a_c(p)a_c(p^{e-1}).
\]
The theorem difference proves for **every** real arithmetic function g and every \(e\ge1\)
\[
   ((\mu_{c,x}-b_c)*g)(p^e)=
   1_{p>z}(1-x)a_c(p)g(p^{e-1}).
\]
The reason is exact. In the divisor sum at a prime power the exponent 1 is the sole index whose multiplier can differ from one. Specializing g to \(a_c\), using \(b_c*a_c=1_*\), and applying multiplicative factorization gives formula,
\[
 (\mu_{c,x}*a_c)(d)
 =1_{\substack{d>0\\p\mid d\Rightarrow p>z}}\,(1-x)^{\omega(d)}R_c(d).
\]
In particular the empty product is 1. The two rows require no comparison or sign hypothesis.

Define \(\Lambda_c=b_c*(a_c\log)\) in the positive log convention. The theorem log_fold proves \(u*(a_c\log)=(u*a_c)*\Lambda_c\) for every u, and log_formula gives the divisor-sum application. The theorem weighted_power gives the exact correction to \(\Lambda_c(p^e)\) by applying difference with \(g=a_c\log\). It automatically vanishes for e equal to 1.

The doubled positive-even mask \(\mu_{c,1}+\mu_{c,-1}-2\mu_{c,0}\) is exactly \(2b_c1_{\{k_z>0\ {\rm even}\}}\). Theorems twiceEven_at, block_at, block_prime_power and block_log prove the full fold
\[
 (2b_c1_{\{k_z>0\ {\rm even}\}})*(a_c\log)
  = B_c*\Lambda_c,\qquad
 B_c(d)=1_{\substack{d>1\\p\mid d\Rightarrow p>z}}\,
                   (2^{\omega(d)}-2) R_c(d).
\]
The block vanishes on all prime powers, as well as the unit. A product with two distinct primes survives in general. These are complete rows. A cutoff in the first divisor alone, or a centering term depending on that divisor separately, cannot be inserted after convolution without another argument.

## Evidence and reuse

* [Check2.log](Check2.log) gives a clean Lean 4.37.0 shared check and all 23 explicit axiom reports using only propext, Classical.choice and Quot.sound. The shared worker took 8.13 seconds, with peak 1,774.93 MiB physical and 8,511.45 MiB commit. [Receipts.json](Receipts.json) records the verified source and object hashes. [Pin.json](Pin.json) pins ActualGao31 at revision 5db6a319faf87c99fd4f9bb07da93ebe5c42b891602b7f2d914326ebac7bff66.
* [Verify.py](Verify.py) enumerates both ordered signed form counts through 6,000, computes each inverse recursively and compares 288,000 raw coefficients and 288,000 log vectors at cutoffs 0, 2, 23 and 37. Every log is represented by its prime valuation vector. [Result.json](Result.json) records 682,560 exact integer coordinate comparisons.
* The existing GaoRational31.count, ActualGao31.flipped_at, Product.eval_pow, Product.inv_power, Product.inverse, EllipseInverse30.signed_inverse and EllipseInverse30.weighted_power are used directly. The [first discovery bridge](Dq.json) supplies from_inert to first_regular in E31.Mass.prime_value, [checked on its own pin](BridgeAudit.json). That bridge identifies a local determinant. The argument here only needs the first inverse coefficient and therefore handles both rows without a separate analysis of inert or ramified powers.
* Project fold-19e497dc41. [Workflow](Workflow.json) distinguishes the matched captured object from the loaded graph. The current snapshot does not establish a full audit while publication is deferred. No signed bound, analytic continuation or zero-location result follows from these identities.

The [consumer](../fold-read/README.md) includes the composite_zero support step and the actual jointly weighted prime test. [AuditBoth](AuditBoth.ps1) checks source and object hashes and ordered libraries, then asks Workflow for the exact loaded pin of each module before attempting the separate full declaration audits.

