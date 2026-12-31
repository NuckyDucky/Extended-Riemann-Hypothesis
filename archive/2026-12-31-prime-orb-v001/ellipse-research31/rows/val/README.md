# Representation of Mersenne numbers and forced divisors

31 December 2026. Put $M_n=2^n-1$, $\chi(u)=(u/23)$ and let $R(a)$ mean that one of $x^2+xy+6y^2$, $2x^2+xy+3y^2$ takes the value $a$ on an integer pair. A prime is inert here if $\chi(p)=-1$. Call an exponent blocked if its residue modulo 11 is 3, 4, 6, 9 or 10. By [Orbit31](../orbit/Orbit31.lean) this means $\chi(M_n)=-1$.

## Checked conclusions

All theorem names below are in E31.DirectForcing. The exponents are positive.

* [PrimeRule31](three/PrimeRule31.lean), **full_exclusions**. If $R(M_n)$, then $3,4,10,11$ each fail to divide $n$, and $23\nmid M_n$. The statement includes both quadratic polynomials and quantifies over integer coordinates.
* **prime_rule**. For $q$ prime and $R(M_{dq})$, the exponent $d$ is blocked exactly when $q$ is inert and $q\mid M_d$. No coprimality hypothesis is needed.
* [NarrowFork31](narrow/NarrowFork31.lean), **bad_forces**. For each blocked $d$ there exists an inert $p$ with $v_p(M_d)$ odd. The same $p$ works for every $n$ divisible by $d$ such that $R(M_n)$. Then $v_p(n/d)$ is odd and $pd\mid n$, including when $p\mid d$.
* **class_fork**. Suppose also that $d$ is squarefree and no proper divisor is blocked. An inert witness exists satisfying either (i) $d\mid p-1$, $pd>d^2$, $v_p(M_d)$ odd with the preceding forcing conclusion, or (ii) $d=ep$, $e\mid p-1$, $p\mid M_e$. **exceptional_free** gives (i) when no inert prime divides $d$.

These are necessary conditions. They do not by themselves give a density theorem or certify that a surviving exponent is represented.

## Arguments and checks

[DirectDescent31](direct/DirectDescent31.lean) obtains even inert valuations by geometric shell descent using Ellipse.inert_counts and Ellipse.overlap_count. The reciprocity step adapts Mass31. The numerical lifting identity is Mathlib's Nat.multiplicity_pow_sub_pow applied to $2^d,1$, with $p$ odd, $p\mid M_d$. The negative-character witness is [ValWitness31](../../mass/witness/ValWitness31.lean). For $11\mid n$ consider $n/11$. Every inert prime divisor $\ell\ne89$ of that quotient gives a strictly larger one by taking the geometric sum $M_{11\ell}/M_{11}\equiv \ell\pmod{23}$. Maximality rules this out. But $89$ is forced at $11$, and the [Cunningham Project table 2−, row 979](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt) supplies a candidate divisor $D=7883576248112389199$. The kernel checks division, coprimality to the cofactor, $89\nmid D$, and $D\equiv19\pmod{23}$. This forces a new inert prime other than 89. No primality or completeness assumption on the table is needed. The other exclusions follow from the witnesses $5,11,7$ at $4,10,3$, respectively. In the last case put $n=21t$. By prime_rule, $7t$ must be unblocked and $3t$ blocked, incompatible with an unblocked $21t$ prime to 11. See [the written review](../../review/MersenneAll.md).

For the squarefree argument in [the density note](../../review/Mersenne.md), use the unweighted product $\prod_{e\mid d}M_e$ since signs of Möbius exponents disappear modulo two. For an inert odd-valuation witness to this product, put $f=\operatorname{ord}_p(2)$. Each prime $q\mid d/f$ different from $p$ would pair the divisors $e,qe$ with equal valuation, a contradiction. Thus $d/f=1$ or $p$. Only in the first branch can we infer odd valuation at $d$ from that product alone. [Verify.py](Verify.py) checks the distinction at $d=233\cdot1399$ where the product has 1399-adic valuation 3 and $M_d$ valuation 2. The same [run](Results.json) covers 462848 lift tests, including 1535 repeated-prime forcing cases, and 26416 distinct represented positive integers up to 100000. [VerifyDescent.py](descent/VerifyDescent.py) checks the numerical descent ingredients independently. These finite tests are separate from the proofs.

## Evidence

The shared Lean 4.37.0 checks are direct/Check2.log, three/Check1.log and narrow/Check1.log, with 24 axiom reports in total. [AuditVal.ps1](AuditVal.ps1) records nine complete pinned graph audits for these modules. All report zero missing dependencies, the required supplier paths, allowed axioms and no paths to the listed exclusions. [CheckVal.py](CheckVal.py) checks hashes, manifests, object identity, reports and audit records. [Evidence.json](Evidence.json) lists exact pins and counts. This is working-build evidence. Independent replay remains separate.

The earlier mass route [Forced31](Forced31.lean) and [Primitive31](primitive/Primitive31.lean) has two successful shared checks, Check2.log and primitive/Check1.log. It uses E31.Pair.mass_zero. Only source, capture, object hash and axiom evidence are counted there while the producer group lacks a complete loaded graph. No direct theorem imports that route.

The initial discovery checks are saved in discovery.json, primitive/discovery.json and narrow/discovery.json with history and equivalent searches. ThreeLetters.shift uses ordered comparison but supplies no valuation formula. CylinderBand.TracePrice29.pair_test shares a finset constructor but does not split divisors. The bridge through Ellipse.from_inert into E31.Mass.prime_value supplies an inert counting rule. The direct proof uses the geometric counts themselves. The actual applications are in the checked sources.
