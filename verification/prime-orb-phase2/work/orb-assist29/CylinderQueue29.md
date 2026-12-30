# What the cylinder research can recover

This guide covers the 11-ticket queue recorded at 22:05 local time on December 28, 2026 and the subsequent Helix work. Sharing a queue means sharing one machine. A proof dependency requires a path through a definition, statement or proof.

## A concrete experiment with two ellipses

Let \(A(n)\) and \(B(n)\) count integer points on \(x^2+xy+6y^2=n\) and \(2x^2+xy+3y^2=n\). Both have discriminant \(-23\). Fix independent prime axes \(p_i\). A visit chooses exponents \(j_i\) and reads one of the counts at \(n\prod_i p_i^{j_i}\). The chosen ellipse stays fixed. A binary visit allows 0 or 1 in each position. The complete trace gives the answer for every nonnegative integer exponent vector. The height is \(A(n)+2B(n)=2N\).

1. **Which starts made the total?** Even perfect readings can leave this ambiguous. For either count \(F\) and every integer \(m\), the [Lean identity](../../../orb-cylinder/proofs/EllipseShift29.lean) gives
   \[
   F(18m)+F(507m)+F(52m)=F(12m)+F(117m)+F(338m).
   \]
   The two triples give the same function. [Six axiom reports](../../reports/orb-phase2-29/unexpected/EllipseShift29.log) cover the exchange, recurrence and triangle identities.
2. **What will the total be at a different visit?** At height 12 allow arbitrary real combinations of traces. [Binary recovery](../../../orb-cylinder/proofs/LibrarianHelixOverlap29.lean) proves that binary visits determine the entire aggregate precisely when \(d>4\). The general threshold is \(d>K+L\), where \(K\) counts prime factors of \(N\) with multiplicity and \(L\) counts those congruent to 0 or 2 modulo 3. Both counts equal 2 for \(6=2\cdot3\). The [mass term and a period-three term](../orb-phase2-29/unexpected/HelixSums.md) can be confused on a small cube. The triple identity is consistent with recovery of the total.
3. **Can we recover one trace after bad answers?** At height 12 and \(d\ge2\), [the exact adaptive result](../../../orb-cylinder/proofs/LibrarianHelixExact29.lean) needs \(2e+s+2\) visits for \(e\) wrong answers and \(s\) recognized erasures. With one bad answer, four visits work. The starting point can depend on the dimension and visit budget. [The explicit construction](../../../orb-cylinder/proofs/LibrarianHelixDecode29.lean) then stays put or increments each exponent by at most one at every step. A [fixed plan](../../../orb-cylinder/proofs/LibrarianHelixFaults29.lean) is chosen before seeing any answers. Its criterion requires every feasible pattern to be visible on at least \(2e+s+1\) visits with a common choice of phase lifts.

A smaller collision is worth keeping separate. For the four axes \(2,3,13,29\), the sums \(A(12m)+A(4901m)\) and \(A(116m)+A(507m)\) agree at all 16 binary multipliers. At \(m=116=2^2\cdot29\) they give 30 and 34. [The checked example](../../../orb-cylinder/proofs/EllipseTrade29.lean) and [its log](../../reports/orb-phase2-29/unexpected/EllipseTrade29.log) exhibit two positive mixtures, with two starts each.

Add the independent prime 31. Now \(m=186=2\cdot3\cdot31\) is a binary visit. [Lean gives 48 and 44](../../../orb-cylinder/proofs/LibrarianHelixFifth29.lean) for those same two mixtures. [All six reports passed](../../reports/orb-librarian-helix-sums29/LibrarianHelixFifth29.log). The extra axis exposes a difference the smaller set of readings missed.

For one unknown trace at height 12, [the checked twelve-visit table](../../../orb-cylinder/proofs/LibrarianHelixTable29.lean) gives the exact maximum number of independent axes. Each row is for one fixed schedule chosen before the readings arrive.

| Wrong answers | Recognized erasures | Maximum axes |
|---|---|---|
| 0 | 0 | 924 |
| 0 | 1 | 132 |
| 1 | 0 | 22 |

## Where this meets the prime problem

For a prime \(p\ne23\), [first_mark](../../../liu-cylinder/research/hankel/CylinderPairPaint.lean) shows that \(A(p)>B(p)\) identifies a specific label in the ellipse model. The log-weighted reading has a three-depth formula. [The signed window](../../../orb-cylinder/proofs/LibrarianHelixSign29.lean) uses \((B(p)-A(p))/2\), taking the signed mark at 23 to be zero. The raw difference there is 2 and the inertia coefficient is 3. These are different readings of the same prime.

The field formula computes a mark from quadratic and sextic splitting. Applying the signed-window transfer to a field requires matching the two model predicates to those splitting predicates. The [sextic root criterion](../../../stable-sextic-root-window/source/SexticRootWindowAnalyticBridge.lean) also takes a cofinal area hypothesis and strip control. A way to reconstruct a signal does not prove the analytic estimate on that signal.

## The eleven queue positions

| Position | Local source or role | Question and evidence |
|---|---|---|
| 1 | [Periodic](../../drafts/orb-phase2-29/simultaneous/obstruction/PrimeOrbPeriodic29.lean.txt) | Can two numerical strip bounds handle every permitted width pattern? The original attempt had six errors. [The private repair passed](../../reports/orb-librarian-periodic29/PrimeOrbPeriodic29.log) with the same statement and six pinned imports. The scope is those two bounds. |
| 2 | HexWindow | How do two real inequalities differ on the same samples? A captured check covers the algebra. |
| 3 | [OrbFold](../orb-librarian-merge29/OrbFold29.lean) | Can a diagonal be folded into side labels without increasing the face bound? [Local check](../../reports/orb-librarian-merge29/OrbFold29.log). |
| 4 | [Balance](../orb-phase2-29/PrimeOrbBalance29.lean) | When reciprocal degree bounds are tight, must each multiplicity square to the alphabet size? [Local check](../../reports/orb-phase2-29/PrimeOrbBalance29-1.log). |
| 5 | [OrbDegree](../orb-librarian-degree29/OrbDegree29.lean) | How much matrix rank is forced by the nonzero entries alone? [Local check](../../reports/orb-librarian-degree29/OrbDegree29.log). |
| 6 | [FullKnot](../orb-diaconu29/PrimeOrbFullKnot29.lean) | Which points suffice to test an eventual bound on the full prime reading? [Local check](../../reports/orb-diaconu29/PrimeOrbFullKnot29-2.log). |
| 7 | [Fans](../orb-phase2-29/PrimeOrbFans29.lean) | How often can projected pairs overlap under two injections? [Local check](../../reports/orb-phase2-29/PrimeOrbFans29-3.log). |
| 8 | Worker | A machine task. The ticket alone does not identify a theorem. |
| 9 | DotsSingle | Can one joint score bound imply a lower bound for a sextic field window? The implication passed. The score estimate is an input. |
| 10 | Worker | Same limitation as position 8. |
| 11 | GaoCylinder | When must a weighted average have a witness above a threshold? The finite steps passed. Bounds on the averages remain separate. |

## Which part of the price argument changes?

The [joined dependency audit](../orb-librarian-web-audit29/WebIndependent.json) counts paths through both statements and proof bodies, including each root. Of 3,849 designated historical names, the earlier energy proof reaches all 3,849. Given a web obstruction, the proof from that input to the price pair reaches zero. Constructing the obstruction with the current route still reaches 3,833. Each number concerns an exact root and a particular set of declarations. Zero here still permits other Tensor dependencies. A single shared supplier can account for many of the 3,833.

### Where the historical declarations enter

The [offline comparison](../orb-librarian-web-audit29/ExitSummary29.json) finds 2,045 first-entry edges from HardWeb and 2,059 from Barrier. They share 2,027 of these edges. Each first enters 544 distinct suppliers and ultimately reaches the same set of 3,833 names. Each edge has a shortest path to the caller that avoids every listed supplier. The export combines statement and proof dependencies, so it does not classify any edge as proof-only.

[All first entries](../orb-librarian-web-audit29/FirstExits29.tsv) · [50 changed edges](../orb-librarian-web-audit29/ChangedExits29.tsv) · [All supplier paths](../orb-librarian-web-audit29/SlotPaths29.tsv) · [16 names unique to the earlier route](../orb-librarian-web-audit29/OldOnly16.tsv)

## Four other branches to follow

- [Gaussian readings](../orb-phase2-29/unexpected/Gaussian.md) ask when exact measurements distinguish individual labels and how much precision this costs. A jump at the window boundary can reveal a label even when smoothing makes it hard to see.
- [Quaternion readings](../orb-phase2-29/unexpected/Cyclic.md) ask which ordered products preserve individual samples. [Dottie](../orb-phase2-29/unexpected/StripResults.md) asks where the iteration converges and at what rate.
- [Interpolation](../orb-phase2-29/unexpected/Readers.md) asks how much numerical error is amplified when we reconstruct coefficients. [Mellin](../orb-phase2-29/unexpected/Mellin.md) asks how far into the prime data an analytic approximation must read.
- [Rank tests](../orb-phase2-29/unexpected/TraceRank.md) take aim at the crossing problem more directly. They restrict the kinds of observations allowed. Applying a bound to every legal network requires a separate argument that the restriction holds.

See [the lead’s inventory](../orb-phase2-29/unexpected/LeanInventory.md) for the starting split between written arguments and checked endpoints. A verified step does not give the entire linked note that status.

## Reusing the work

The final private handoff records 31 checked modules in import order with 160 axiom reports. It includes the first 17. The verifier checks the local source, receipt, object, hardlink, log and direct upstream source hashes. It records the state of the catalogue separately. Project guidance explains how to select a loaded revision and retrieve its import libraries. Local checks, a full dependency audit and publication on GitHub each require their own evidence.

Read the handoff's order array and take only the matching file entries under modules, relative to the work directory. Keep the handoff itself private. The 15 direct project imports match public ERH commit fe4b594f1b26f1713821b6e79b5ebea09c88bc47. At handoff the catalogue had matching receipts for all 31 and had yet to report loaded graphs. Prime Orb owns the public replay.

Thirteen other drafts are excluded. Hadamard has two unsolved membership goals at line 69. Twelve drafts are unverified, including the optional exponent refinements, the final signed and nonnegative minimum wrappers, and the field identifications. The residue test itself [passed](../../reports/orb-librarian-helix-sign29/LibrarianHelixResidue29.log). The older 4.35 quadratic residue object is incompatible with these 4.37 checks.
