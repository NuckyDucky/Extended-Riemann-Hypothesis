# Prime-cylinder and field proof audit

I use $W$ for the splitting field of $X^3-X-1$. It has the quadratic subfield $\mathbb Q(\sqrt{-23})$. A green prime is an unramified prime whose Frobenius fixes all three cubic roots. The prime-box coefficient is $-2$ at a green prime, $+1$ at a three-cycle, and zero at a transposition or at 23. The score uses exactly the rational primes $x/2\le p<x$, with each coefficient multiplied by $\log p$. This classification matches the actual field at every prime. [Cubic roots, standard trace, and green classification](PrimeCylinderAudit.lean#L31)

## The cylinder at every rank

At $u=\log x$, write $g(u)=S(e^u)e^{-u/2}$, where $S(x)$ is the signed prime-box score. Integrating the slice areas $\max(g(u),0)$ and $\max(-g(u),0)$ gives the two volumes. Cut any finite window at its green primes, keeping the two original endpoints. If $P_j,N_j$ are the two volumes on the resulting pieces and $d_j=P_j-N_j$, then

$$
\min\left(\sum_j P_j,\sum_j N_j\right)
=\sum_j \min(P_j,N_j)
 +\frac{\sum_j |d_j|-\left|\sum_jd_j\right|}{2}.
$$

The cuts hit every occupied positive green rank. Repeated cuts contribute zero length, so the identity also covers a window strictly inside one green gap. Successive painted marks recover the signed $d_j$. The extra join term is positive across $821,829,853$, where both piecewise minima are zero. [All ranks and window endpoints](PrimeHornAllRanks.lean#L66) · [Volume identity](PrimeHornAllRanks.lean#L94) · [Join as variation](../dottie-score/dedekind-mixed-theta/PrimeHornOutsideIn.lean#L25) · [Finite switch at 829](../dottie-score/dedekind-mixed-theta/PrimeHornFlip829.lean#L127)

**Which estimates are still needed.** The sextic uses this exact minimum on arbitrarily late windows $[U,(1+\delta)U]$. For each $0<\kappa<1/2$, one fixed $\delta>0$ must give a minimum at most $e^{\kappa U}$ on those windows. The squared cutoff-gap inequality holds at every pair of integer cuts; applying the raw drift ceiling once across the whole window exceeds the desired budget when $U\ge2$, $\delta U\ge1$, and $\kappa\le1/2$. Sound marks or square-root-plus-$\epsilon$ arrival deadlines can give sharper bounds. The deadlines remain hypotheses at late ranks. The finite prefix through 151 certifies that seven actual greens occur by 307. [Squared-gap inequality](PrimeHornAllRanks.lean#L114) · [Cofinal equivalence and deadline implication](PrimeHornAllRanks.lean#L143) · [Exact first arrivals](PrimeHornRankArrivals.lean) · [Two budgets and raw drift comparison](PrimeCylinderAudit.lean#L103) · [Through-151 proof](../dottie-score/dedekind-mixed-theta/PrimeHornPrefixDeadlines.lean)

The power-of-two form takes windows $[qn\log 2,(q+1)n\log 2]$ with arbitrarily large integer $n$ for some positive integer $q$ chosen for each exponent. The exact joined area is monotone under inclusion in each direction needed for the equivalence. The cofinal estimate also implies a signed boundary at every sextic Dottie depth and height. That conclusion gives existence of a holomorphic weight on each disk. [Power-of-two criterion and its hypotheses](CylinderDyadicWindows.lean#L104) · [Every depth and height](PrimeCylinderAudit.lean#L218) · [Individual depth bounds](PrimeHornDottieDepth.lean)

## Unconditional field results and remaining field estimates

| Lean result | Arithmetic inputs and what follows |
|---|---|
| [Rational Dirichlet on the field pin](DirichletFieldApplications.lean#L27) | The compact formalization of Levent Alpöge's argument supplies the Dirichlet critical-line theorem. The two continuations agree away from $1$ by the identity theorem. [Compact proof](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) · [Transfer receipt](linked-build.txt) · [Independent linked kernel replay](linked-kernel-replay.txt) |
| [Abelian fields and the discriminant $-23$ quadratic field](DirectAbelianScope.lean#L8) | The Dirichlet theorem and the checked cyclotomic transfers give Dedekind RH for every abelian extension of $\mathbb Q$ and for $\mathbb Q(\sqrt{-23})$, with no additional arithmetic hypothesis. [Direct abelian axiom report](direct-abelian-replay.txt) |
| [The sextic $W$](DirichletFieldApplications.lean#L32) | The Dirichlet proof supplies the quadratic base input. Cofinal control of the actual joined prime-cylinder area gives Dedekind RH for $W$. [Application axiom report](dirichlet-applications-replay.txt) |
| [Prime-pair overlap](CylinderPrimePairOverlap.lean#L138) | Any valid finite allocation reduces the gross volume bound by the integrated overlap. The $47,59$ pair gives a strict finite saving. The linked cofinal pair-budget implication takes this improved bound at arbitrarily late windows. [Grouped field theorems](FieldResults.lean#L32) · [Named axiom reports and independent replays](field-results-replay.txt) |
| [Centered all-field criterion](AllFieldGreenRanks.lean#L33) | Cofinal bounds for the centered positive area at the green ranks of each rational Galois overfield containing $W$ and a primitive twelfth root give Dedekind RH for every number field. The rank sum clips both endpoints and equals the whole area. [Field-scope axiom report](field-scope-replay.txt) |
| [Relative all-field criterion](DirichletFieldApplications.lean#L38) | The linked Dirichlet theorem supplies RH for the maximal abelian subfield. The remaining input is the cofinal positive area for the split-weight difference between that subfield and each required overfield. [Application axiom report](dirichlet-applications-replay.txt) |

At $59$, the cubic has all three roots in $\mathbb F_{59}$. A field containing a primitive twelfth root cannot split completely there, since the reduction of its cube would square to $-1$. Each overfield in the all-field criterion uses its own split-prime sequence. [Change of splitting upstairs](SplitAt59.lean) · [Field family and descent](NonCMFieldDescent.lean#L82)

## The corner and normal

One named corner and permutation parity recover the three-slot Frobenius step. The transported normal reads the quadratic splitting. At each unramified quadratic-split step, one moving corner identifies a three-cycle and a stationary corner identifies a green. The regular action gives the corresponding fixed-slot count for larger fields. [Quaternion and parity inverse](CylinderQuaternionCorners.lean#L172) · [Corner shell reading](CylinderCornerReadout.lean#L98) · [Normal and radial bound](CylinderStabilizedAxis.lean) · [Corner axiom report and kernel replay](cylinder-corners-replay.txt)

The standard-character identity gives the same local weight at unramified prime powers. At any finite depth, a power-of-two modulus also separates the signed partners of the marked primes. This separation holds at the $829$ sign switch and leaves the arithmetic area estimate as a separate premise. [Tensor weights](CylinderTensorWeight.lean) · [Finite partner separation](CylinderPartnerMarks.lean) · [Window axiom report and kernel replay](cylinder-windows-replay.txt)

## What the kernel receipts cover

The published sources here contain zero placeholder proofs and no project-declared axioms. The [55-module audit](cylinder-audit-replay.txt) checks the transitive axiom set of all 1,027 theorem declarations in its source inventory, including private helpers. It checks the 33 declarations from the combined module itself. LeanChecker separately replayed the all-ranks module and the combined audit. The named field, corner, window, Dirichlet, and direct abelian reports above cover the later declarations. Across those reports the axiom set is a subset of $\{\texttt{propext},\texttt{Classical.choice},\texttt{Quot.sound}\}$. The linked compact root's [published proof audit](published-root-axioms.txt) records its type, transitive axiom list, and 207,746 visited declarations.

The checked transitive axiom lists exclude the three literature inputs in AxiomMath's separate external-input file for the all-CM theorem. A hypothesis written in the type of a field or cylinder implication remains an input to that implication. [Cylinder audit code](PrimeCylinderAudit.lean#L287) · [Compact root traversal](AuditPublishedRoot.lean) · [Compact proof and independently published checks](https://math.mit.edu/~drew/shortgrh/)

## Reproduction

The runners use Python 3.11 or later, Lean 4.35.0-rc3 at `470d5ce1400764999581fd26d5d72b00d990b0f4`, and Mathlib at `0493595ecd5da8ef14742febab99728f98e948e8`. Use a Git checkout preserving LF file bytes. Both runners check the Lean and Mathlib revisions. The audit runner also checks all 55 source digests, the theorem inventory, the admissible axioms, and the independent LeanChecker output. It keeps compiled objects in the chosen stage, outside source control.

The import manifest is an ordered text file with one compiled Lean library directory per line. Relative entries are resolved from the manifest's directory. Supply the pinned libraries from the [mixed theta replay](../dottie-score/dedekind-mixed-theta/README.md#replay), including AxiomMath's DedekindZetaZeroFree at `09afbb4ce6570c1615d58509dc197fc9f0956b7d` and that checkout's Lake dependencies. Add the three libraries from [Hu's pinned cache](../dottie-score/dedekind-mixed-theta/README.md#replay-the-seven-eighths-proof) and the unchanged Deicyde Landau modules from the [spectral-log replay](../dottie-score/dedekind-mixed-theta/discriminant23-spectral-log.md#replay). When supplying previously built field libraries, put complete compiled modules ahead of earlier abbreviated variants. For example, the complete `Discriminant23DottieDisk` is required by the field reading. The simpler shared sources already in this repository may also be built on demand by passing `--source-deps`. The `audit` scope enables this by default.

From this directory, set `LEAN` to the pinned Lean executable, `MATHLIB` to the pinned Mathlib checkout, and `IMPORTS` to that ordered manifest, then run

~~~sh
python replay.py audit --lean "$LEAN" --mathlib "$MATHLIB" --imports "$IMPORTS" \
  --stage build-audit --receipt build-audit/replay.txt
~~~

Add the resulting `build-audit` library ahead of the prior entries for the later scopes. Use `field` for the centered field theorems and the calculation at 59, `corners` for the quaternion/normal group, and `windows` for the dyadic equivalence and partner marks. Each invocation takes the same arguments and a fresh stage. Put the output of `field` ahead of the earlier entries before running `windows`. The `windows` scope also imports the linked proof application.

For the linked theorem, download and decompress `compact-solution.ndjson` from the [public proof and hashes](https://math.mit.edu/~drew/shortgrh/). Its uncompressed size is 5,172,274,528 bytes and its SHA-256 is `ab7b4223b9bd748a1aa68bdb63afb6d6264121fc834aadba7ba3d3796c32115b`. The field-pin `leanchecker` independently checks that export. The archived combined proof imports seven native compact modules plus `Statements` on the field pin; their names appear in [the linking source](ReplayWithNativePrefix.lean#L1). Supply them through `--native-lib`, or build those prerequisites from a local checkout of [the compact source at the published revision](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) with `--compact-checkout`. The latter is a source bootstrap path. The published verification receipts used the already compiled native prerequisites and the already compiled low-level field imports.

~~~sh
python link-dirichlet.py "$EXPORT" --lean "$LEAN" --mathlib "$MATHLIB" --imports "$IMPORTS" \
  --native-lib "$NATIVE_LIB" --stage build-linked
~~~

The linker needs several gigabytes for the export, intermediate proof terms, and the reconstructed `CompactDirichletLinked.olean`. Add `build-linked` and the compact prerequisite library ahead of the prior manifest entries. Run `replay.py linked` with the resulting manifest to rebuild the field applications and direct abelian theorems. Add those objects to the manifest before running `replay.py windows`. The final `field-results` scope takes the compiled audit, field, corners, linked and windows stages, then checks the prime-pair overlap and the grouped field theorems. The published receipts certify the named source assemblies against their pinned imports. A full rebuild of all external and project dependencies from an empty machine remains unverified. [Audit and application runner](replay.py) · [Compact linker](link-dirichlet.py) · [Published export checker](check-published-export.py)
