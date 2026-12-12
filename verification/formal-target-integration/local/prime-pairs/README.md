# Section 7 and signed prime pairs

This calculation uses the exact pole-removed target in `ExtendedRiemannHypothesis.Statement`. It works on the rational Galois overfields $L$ containing a primitive twelfth root and the discriminant −23 sextic $W$. Write $B=L^{[G,G]}$ for the maximal abelian subfield, where $G=\mathrm{Gal}(L/\mathbb Q)$.

## The arithmetic estimate

Write $d_F=[F:\mathbb Q]$ and let $1_F(p)$ indicate complete splitting in $F$. For $m/2<p\le m$ let
$$
a_p=(d_B1_B(p)-d_L1_L(p))\log p,\qquad S_m=\sum_{m/2<p\le m}a_p.
$$
The sign is base minus upper. The degree-24 application retains the primes $1\bmod12$ with weights $+8\log p$ on a three-cycle and $-16\log p$ on full splitting. All other marks vanish in cells $m\ge46$.

Take $X=e^U,\;Y=e^V,\;V=(1+\delta)U$. For $m$ from $\lfloor X\rfloor$ to $\lceil Y\rceil-1$ let $l_m=\max(U,\min(V,\log m))$ and $\mu_m=e^{-l_m}-e^{-l_{m+1}}$. Write
$$
F_H(U,V)=\sum_m\mu_m
 \sum_{\substack{m/2<p,q\le m\\|p-q|>H}} a_pa_q .
$$
Each pair is ordered. The sum keeps its signs through the final addition.

For each field in this family and each $0<\varepsilon<1/2$, it suffices to find a fixed $\delta>0$ and arbitrarily large $U$ with
$$
 F_{\lfloor X^\varepsilon\rfloor}(U,(1+\delta)U)\le X^\varepsilon.
$$
This is a sufficient arithmetic hypothesis. The Lean proof of the implication does not establish this estimate.

## What the proof removes

The exact square of a cell score is a sum over ordered pairs. Each prime has at most $2H+1$ integer neighbors within distance $H$, itself included. From $2|a_pa_q|\le a_p^2+a_q^2$ and the cardinality bound for a shell, Lean gives
$$
\left|\sum_m\mu_m S_m^2-F_H(U,V)\right|
\le (2H+1)(d_B+d_L)^2V^2(V-U).
$$
Using a smaller exponent in the hypothesis absorbs this entire contribution into the desired exponential budget. The existing relative-area argument, Dirichlet base, Galois descent, mixed-theta continuation and pole removal then lead to the supplied ERH statement. A failure would require one fixed overfield with a zero satisfying $1/2<\Re w\le7/8$ and positive excess in $F_H$ for every sufficiently late start at every fixed width, for one fixed exponent.

Liu's suffix counts and the finite differences of Tau Ceti's normalized Riesz sums read the same $S_m$. This computation masks higher powers explicitly. It makes no assertion that the full relative ideal series has only prime terms.

## Finite check on the degree-24 labels

The interval program uses the archived scan with SHA-256 `a8594c30c06beb27e29d3bf64fcb073a983572dc5801294589718e30f77c6255`. It integrates the full state between successive prime entries and exits with exact rational weights $1/x-1/y$. Logarithm bounds and all rounding use integers. The calculation relies on the scan's prime classifications.

| $t$ | Window $[t^4,t^5]$ | Distant pair sum at $H=t$, rounded outward | Upper bound on positive area, rounded up |
|---:|---:|---:|---:|
| 32 | 1,048,576 to 33,554,432 | [−355.353, −355.352] | 21.647 |
| 36 | 1,679,616 to 60,466,176 | [−388.013, −388.012] | 21.785 |
| 40 | 2,560,000 to 102,400,000 | [−419.390, −419.389] | 21.381 |
| 48 | 5,308,416 to 254,803,968 | [−427.414, −427.413] | 28.784 |

Here $\delta=\varepsilon=1/4$. For the area upper bound the computation uses $3\log t+(\sum_m\mu_m S_m^2)/6$. This follows by applying the cell inequality to $S_m/6$ and multiplying by six. The windows overlap. These finite interval checks do not provide the required arbitrarily late windows.

## Key files

- `SignedPrimePairCells.lean` gives the degree score, square identity and clipped cell inequality.
- `SignedPrimePairArea.lean` bounds the diagonal and passes to relative area.
- `SignedPrimePairDistance.lean` bounds the entire band of nearby primes.
- `SignedPrimePairReadings.lean` identifies the Liu and Tau Ceti calculations.
- `SignedPrimePairERH.lean` connects the field implication and Dottie alternative.
- `SignedPrimePairEndgame.lean` proves the distant-pair implication and its obstruction.
- `SignedPrimePairTower.lean` specializes the calculation to the 24-over-8 tower and descends to the sextic.
- `check-pair-windows.cjs` and `pair-windows.json` give the integer interval check and exact reported enclosures.

- `SignedPrimePairEnergy.lean` supplies the scaled finite-window inequality.
- `SignedPrimePairStrip.lean` proves the zero obstruction directly in the open right half of the strip.

## Reproduction and scope

The Windows arithmetic and tower jobs both replay the shared Cells, Area and Distance modules. A declaration counted in both jobs is still a single result. The Windows workflow reuses the SHA-256 checked Step 5 suppliers and mathlib pin. It compiles Cells, Area, Distance, Energy, Peaks and Count. It also checks the Liu suffix declarations, the count implication and six compositum dependencies. The hosted packet omits the TenthPass and Tau Ceti environments. The script copies the unmodified shared declarations through `field_of_pairs`, `far_to_pairs` and `tower_and_sextic_of_restricted` into `HostedSharedPairs.lean`. The generated sources are included in the evidence. The Witness and Strip modules use the corresponding checked subsets in place of the larger local imports. A separate strip proof uses the mixed-theta factorization directly. Hosted replay covers precisely the modules listed in its receipt.

For the complete pole-removed target use the full local Lean 4.35 environment. In a checkout directly under ERH-Local, run `RUN-PRIME-PAIRS.cmd`. From another directory, pass `--root` with the absolute ERH-Local path. The launcher uses four Lean threads and a 16384 MiB Lean memory threshold, with one module at a time. It checks the compiler hash, uses fresh output paths, audits all named theorems and runs `ReplayOne.lean` on each new object. It records failures and continues with independent modules. `python replay_local.py --check-plan` is a static inventory check only. The linked entry points are `FieldTarget.PrimePairs.supplied_erh_of_distant_pairs` and `FieldTarget.PrimePairs.failure_forces_distant_pairs`. The arithmetic premise is explicit in the former.

The Ubuntu job builds the repository's C++ scanner up to 254803968, checks its archived SHA-256 after line-ending normalization and compares the complete output of `node check-pair-windows.cjs scan.tsv actual.json` to the checked-in JSON. This tests the arithmetic on the scanner's labels separately from the Lean replay.

## One-sided test

For each shell let $D_m=\sum_p a_p^2$ and $A_m=(2H+1)D_m$. Let $F_{H,m}$ denote the inner ordered sum in the definition of $F_H$. In `SignedPrimePairPeaks.lean` the reduced score is
$$
  R_m=\mathbf 1_{S_m>0}\sqrt{\max(0,F_{H,m}-2A_m)}.
$$
A nonzero contribution requires both $S_m>0$ and $S_m^2>A_m$. The discarded part satisfies $0\le (S_m)_+-R_m$ and $((S_m)_+-R_m)^2\le 3A_m$. Its integrated cost is at most $(1/2+3(2H+1)(d_B+d_L)^2 V^2)(V-U)$.

The one-sided budget integrates $R_m$ against the original positive-area weight $2(e^{-l_m/2}-e^{-l_{m+1}/2})$. With $H=\lfloor e^{\kappa U}\rfloor$ the cofinal budget for the reduced score is equivalent to the original relative area condition. The forward implication uses the reduced score at half the requested exponent. This criterion keeps all high positive terms that survive the cutoff and ignores large negative excursions. The interval check also tests every constant state for a potentially positive $R_m$.

## A count that suffices

Let $N$ count the integer cutoffs in the clipped window for which $R_m>0$. The contribution per such cell is at most $(d_B+d_L)V e^{-U/2}$. Accordingly, for each $0<\kappa<1/2$ it suffices to find a fixed $\delta>0$ and arbitrarily large $U$ such that
$$
   N\left(H=\lfloor X^\kappa\rfloor,\ U,\ (1+\delta)U\right)
   \le X^{1/2+\kappa/2}.
$$
The implication is in `SignedPrimePairCount.lean` and `SignedPrimePairWitness.lean`. The latter also proves the reverse obstruction for an individual Galois field failing its strip statement. A counted cell must have $S_m>0$ and $S_m^2>3D_m$ for every choice of $H$, including zero. Each has a Liu suffix discrepancy above every $E$ satisfying $(E\log m)^2\le A_m$. The linked local module adds the Tau Ceti readout and the exact supplied ERH statement.

The four overlapping windows together cover 253,755,392 integer shell indices. Directed bounds on the archived labels give $(S_m)_+^2 \le 2D_m$ everywhere in this union. This excludes a counted cell at every separation within the tested range. No cofinal extension is inferred.

### Independent finite classification

`check_binary_forms.cpp` builds a separate sieve on numbers congruent to one modulo 12. It enumerates the values of $x^2+xy+6y^2$ and $2x^2+xy+3y^2$ using $4An=(2Ax+y)^2+23y^2$ for $A=1,2$. For each prime in the progression from $2^{18}$ to 254803968 it compares the predicted weights −16, 8 and 0 (first form, second form, neither) with the scanner. This tests both present and omitted labels. The program checks a finite equality, with no claim of an all-prime classification theorem.

The small-shell check in `SignedPrimePairSmallShell.lean` uses a direct trial divisor and cubic root enumeration at $m=673$. The seven contributing primes are 349, 397, 409, 541, 577, 601 and 673, with coefficient 8. Their squared sum exceeds six times the diagonal. The finite upper bound from the larger windows cannot be imposed on all small cutoffs.

## The full progression through 2,147,483,647

The separate program `check-form-shells.cjs` assigns the two quadratic-form coefficients to the primes 1 modulo 12. It uses a two-bit sieve, counts each change at $p$ or $2p$, and bounds the signed score from above and the sum of squares from below. The common factor of 8 cancels. The logarithm grid uses a directed integer series with a geometric tail bound. Every squared integer and running sum is checked for exact representation. Ratio comparisons use big integers. The reported upper bounds for $(S_m)_+^2/D_m$ apply when $D_m>0$. Both quantities vanish when $D_m=0$.

| Integer cutoff range | Constant states tested | Upper bound | First state with this rounded upper bound |
|---:|---:|---:|---:|
| 46–1,048,575 | 15,554 | 6.991 | 673 |
| 1,048,576–254,803,967 | 2,629,194 | 1.947 | 133,804,273 |
| 254,803,968–2,147,483,647 | 17,288,105 | 1.271 | 1,186,326,241 |

In `SignedPrimePairSupport.lean`, any positive peak at any $H\ge1$ on this residue class requires $(S_m)_+^2>7D_m$. For $H<3$, the only nonzero pairs at distance at most $H$ are diagonal, so positivity forces $S_m^2>(4H+3)D_m$. For $H\ge3$ the general bound already suffices. Thus no shell in this finite form calculation contributes for any positive integer separation. The archived degree-24 cubic comparison covers primes from 262,144 through 254,803,968. The other ranges rely on the form calculation alone. These finite programs are separate from Lean's abstract implications.

## Twice-square blocks and the abelian base

Use the **prime-only** signed mask from `SignedPrimePairReadings.lean`. Write $R_f$ for its Tau Ceti Riesz reading. For positive integers $n$ put
$$
C_f(n)=R_f(2n)/(2n)-R_f(n)/(2n),\quad
\Delta_k=C_f(k^2)-C_f((k-1)^2).
$$
The two even and odd shell terms have the same half-cutoff. Pairing them and telescoping gives
$$
\Delta_k=\sum_{m=2(k-1)^2}^{2k^2-1}\frac{S_m}{m(m+1)}.
$$
Thus four Riesz evaluations recover a **signed weighted mean** after division by $1/(2(k-1)^2)-1/(2k^2)$. A high mean forces at least one high shell and hence an actual Liu suffix discrepancy there.

For $k=\lfloor\sqrt{m/2}\rfloor\ge2$, assign the mean of the preceding block to $m$. Retain the original score below 8. With $D=d_B+d_L$, $0\le U\le V$, the error in the positive area at exponent $1/2$ is at most
$$
(1/2+(16DV)^2)(V-U).
$$
The error is polynomial in $U$ at a fixed relative width. The original and block cofinal area conditions are equivalent. Their failure means that one exponent in $(0,1/2)$ exceeds its budget on **every sufficiently late** window for each fixed positive relative width. The start threshold may depend on the width.

### The open estimate

For each required field and each $0<\kappa<1/2$, seek some fixed $\delta>0$ and arbitrarily large $U$ such that, with $V=(1+\delta)U$,
$$
\sum_{k\in I(U,V)}12k[\Delta_k]_+ \le e^{\kappa U}.
$$
Here $I(U,V)$ is the set of distinct block indices of the integer cutoffs in the window. The estimate suffices for the supplied ERH statement. Equivalently, bound the signed sum over **every subset** of $I(U,V)$ with the same budget and the same chosen window. The subset of positive increments attains the maximum. The estimate itself remains open.

The finite script `check-block-cancellation.py` tests the cubic labels $8(1-\#\{x\bmod p:x^3=x+1\})$ on primes $p\equiv1\bmod 12$. The exact rational log enclosures for $k=21,22,23$ give weighted net change between $-4.180$ and $-4.179$ and positive variation between $3.132$ and $3.133$. The script checks the formula by both direct and compressed summation. This calculation is independent of the abstract Lean proofs.

### What remains if a field resists this estimate

Alpöge's Dirichlet theorem supplies Dedekind RH for the maximal abelian subfield $B$. Its mixed-theta continuation is nonzero throughout $1/2<\Re w<1$. Division by that continuation preserves zeros of the upper-field continuation there. The theorem `supplied_erh_iff_remaining_fields` limits the remaining relative nonvanishing test to nonabelian overfields with persistent block excess, many peak cells and no distant-pair budget, on $1/2<\Re w\le7/8$, $\Im w\ge0$. Failure of a sufficient arithmetic test alone gives no zero.

| File suffix | Checked content |
| --- | --- |
| Motion | Shell displacement and area transfer |
| Riesz | Four endpoint readings, block mean and Liu suffix witness |
| Blocks | Twice-square comparison, two-way transfer and negation |
| Variation | Sufficient positive variation estimate |
| BlockERH | Supplied target and same-field failure implications |
| Grounding | Abelian base nonvanishing and residual field equivalence |
| Selection | Exact equivalence to uniform signed subset tests |

### Windows replay

The native plan has 40 modules with 271 named checks. The hosted arithmetic lane checks Motion. The hosted tower lane checks Projection with the audited tower imports. The full link uses the native checkpoint. The launcher copies the separate GRH and Liu parts of the New namespace into a fresh output directory, rejects conflicting files and records hashes. Allow about 1.2 GiB of extra disk for this copy. Run one instance at a time. The optional `--check-plan` and `--check-paths` switches check the source plan and native checkpoint layout respectively. Neither switch performs kernel replay.

## Quotients, the sextic field and quaternion paint

For a finite Galois group $G$ with derived subgroup $D$, let
$$C_G(g)=[G:D]\mathbf1_{g\in D}-|G|\mathbf1_{g=1}.$$
For a surjection $f:G\to H$ and any weights $A(g)$, the theorem `quotient_residual_formula` gives the exact identity
$$
\sum_g C_G(g)A(g)=\sum_g C_H(f(g))A(g)+
 \sum_g(C_G(g)-C_H(f(g)))(A(g)-u(f(g))).
$$
The comparison $u$ can be chosen separately for every fiber. When $H$ is abelian the first term is zero. A nonabelian $G$ has two elements with the same abelian image and opposite signs. In contrast, every required overfield restricts onto the actual nonabelian Galois group of $W$. The arithmetic specialization `transfer_weighted_primes` states the four splitting rules it requires explicitly.

On each selected subset of a square-block window, form the difference of the two signed gains for the overfield and $W$. If the sextic estimate holds on arbitrarily late windows and this difference has the required one-sided bound on every sufficiently late window of some fixed relative width, the budgets synchronize. Use the smaller of the two widths, apply the two estimates at half the desired exponent and absorb the factor two. This is a sufficient test for the remaining fields. Its two arithmetic estimates are open.

### Four conjugate paints

For the minimal compositum define $b$ to be twice the signed sextic coefficient, optionally multiplied by the window weight. For units modulo 12 let $s,t$ be the nontrivial character signs modulo 3 and 4. Represent the four twists by
$$Q=b(1+s i+t j-st k).$$
For $p\equiv1,5,7,11\bmod12$ the respective conjugators of the first paint are $1,j,i,k$. With $Q=w+xi+yj+zk$, the ordered difference is $iQj-jQi=2z+2wk$. The commutators with $(\sqrt3+j)/2$ and $(\sqrt3-i)/2$ supply the other two coordinates. The real-linear reading $w+x+y-z$ is $4b$ on residue 1 and zero on the other three. The theorem `field_window` recovers the actual upper-field shell score for every integer cutoff at least 46 on this compositum.

The finite display uses the project cubic move. The four labels are fixed in each test packet. Equal weights cancel the correction. At logarithmic weights the correction in residue order $1,5,7,11$ is
$$4\log(p_5p_7p_{11}/p_1^3).$$
It is strictly negative for $(829,821,691,719)$ and strictly positive for $(829,1097,883,1151)$. These are selected subsets of two shells. The global estimate requires control over the actual selected gains, including their weights and overlaps.

- `SignedPrimePairProjection.lean` proves the quotient identities and the restriction onto the sextic group.
- `SignedPrimePairLifts.lean` proves the synchronization theorem and the obstruction if the supplied statement fails under the sextic budget.
- `SignedPrimePairTwistPaint.lean` reads the minimal compositum with the three quaternion probes.
- `SignedPrimePairPaintPackets.lean` checks the two finite packets with the cubic classifier.

## Fourth reading, signed turns and the spire clock

The fourth reading is the mixed contrast of the four residue totals in the order $1,5,7,11$. In the $i+j-k$ orientation write
$$
(S,X,Y,-M)=(a+b+c+d,\ a-b+c-d,\ a+b-c-d,\ -a+b+c-d).
$$
Then $M=a-b-c+d$, $S+X+Y+M=4a$ and $SM-XY=4(ad-bc)$. A perturbation $(t,-t,-t,t)$ preserves the first three readings and changes the fourth by $4t$. In the **full cubic display** shell $131/2<p\le131$ only $71,73,101,127,131$ have nonzero weights. The first three total $2\log(73^3\cdot127/(101^2\cdot71\cdot131))<0$. Including $M$ gives $8\log73>0$. This is a display certificate. The separate theorem for the degree-24 field uses its actual signed prime coefficients.

The quaternion lift uses $h=(1+i+j-k)/2$ from the recorded turn and $\ell=(i-j)/\sqrt2$. It has $\ell^2=h^3=-1$ and $\ell h\bar\ell=\bar h$. The mirror interchanging $i$ and $j$ sends $q$ to $\ell\bar q\bar\ell$. It reverses multiplication. Thus the commutator transforms with an extra minus under this reflection. A quaternion commuting with both $i$ and $j$ cannot square to $-1$.

Two rotated axes determine the unit quaternion up to the pair $q,-q$. Retain one additional bit, the sign of $w+2x+4y+8z$. Lean verifies that this functional is nonzero on all twelve words $\pm h^r,\ \pm\ell h^r$ with $r=0,1,2$, and that the signed reading recovers each word's quaternion. This bit is supplied during transport. No choice of sign can reconstruct the order of an arbitrary product after the individual steps have been discarded.

The spire module embeds the four proof bodies from the archived stable Super Zeta prime-cylinder Mellin file with fully qualified audit names. For arbitrary modulus tests the four signed Mellin cells select the intersection exactly, even at a Dottie height. This is a finite linear identity. A residue test modulo an arbitrary integer need not be a multiplicative character.

For log step $d\ne0$ and period $p>0$, use $H=2\pi k/(p d)$ and $T=H/2$ in the project's spectral input $1/2+2iT$. After $j$ phase steps the return condition is $p\mid jk$. Two one-winding clocks return together at multiples of their least common multiple. Setting $T=H$ instead squares the phase. This erases the two-cycle, reverses the three-cycle and makes a 320-step clock return in 160 steps. These are phase calculations at the specified log step. A claim about a nonlinear orbit requires its own period and winding data, and no equality between a prime gap and that step is assumed.

- `SignedPrimePairFourth.lean` checks the missing contrast, reflection law and sign change.
- `SignedPrimePairLiftPaint.lean` proves the signed reconstruction.
- `SignedPrimePairSpire.lean` proves the modular intersection and Mellin clock normalization.

## Recovering signed prime marks on the cylinder

For the unnormalized twist $Q=b(1+s i+t j-st k)$ record the two real numbers
$$u=(Qi\bar Q)_k=-4tb^2,\qquad v=(Qj\bar Q)_i=4stb^2$$
and the bit $[w+2x+4y+8z>0]$ for $Q=w+xi+yj+zk$. This bit is set precisely when $M=-z$ is negative. Read $|M|=\sqrt{|v|}/2$. When $v$ is nonzero, recover $t$ from the sign of $-u$, $d=st$ from the sign of $v$ and then
$$Q=(dM,tM,dtM,-M).$$
At zero the formula returns zero with either sign convention. The data retain the magnitude because the measurements use the original scaled quaternion. Changing the sign of $b$ preserves both measurements and reverses the bit whenever $b\ne0$.

In the cubic display, $71$ and $127$ are turns. Both add to $S$. The former adds to $M$ and the latter subtracts from it. These directions describe the chosen signed sum. They do not distinguish the two orientations of a cubic turn, whose coefficients agree.

In `SignedPrimePairMoon.lean`, `decode_twist` recovers each of the original weighted marks for every real mass. `decode_field_window` sums the decoded readings to obtain the degree-24 field score for every integer $m\ge46$ and the supplied place choices. This theorem requires the observations before aggregation. It provides no cancellation estimate on its own.

## Three normals and two complex readings

Triple the paint frame by conjugating the original normal with the turn. The three normals
$$n=(i-j)/\sqrt2,\qquad m=-(i+k)/\sqrt2,\qquad o=(j+k)/\sqrt2$$
have sum zero and square $-1$ individually. They satisfy $nm=mo=on=h$ and $mn=\bar h$. Thus three projected readings have only two independent real coordinates. There is no requirement for those three signed projections to have different absolute values.

For $Q=w+xi+yj+zk$, use the ordinary complex unit $\mathrm i$ in
$$
A=w+\mathrm i(x+y-z)/\sqrt3,\qquad
C=(x-y)/\sqrt2-\mathrm i(x+y+2z)/\sqrt6 .
$$
These preserve the entire quaternion. The degree-24 upper reading equals $\Re A+\sqrt3\Im A$. For one nonzero twist, residue 1 puts all squared size in $A$, while residues 5, 7 and 11 put one third in $A$ and two thirds in $C$. For total masses $a,b,c,d$ in residue order,
$$
|A|^2=4a^2+\tfrac43(b+c+d)^2,\qquad
|C|^2=\tfrac43((b-c)^2+(c-d)^2+(d-b)^2).
$$
In particular, $C$ is independent of $a$, which is precisely the mass selected by the upper reading $4a$.

For integer quaternion coordinates times any common real factor, equal squared sizes imply zero paint. After clearing denominators the equality takes the form $u^2+3v^2=2(r^2+3s^2)$. Reduction modulo 3 forces both $u,r$ to be divisible by 3. Divide by 3 to obtain the same conclusion for $v,s$, then descend. With arbitrary real masses the totals $(1,\sqrt3,0,0)$ give the nonzero tie $8=8$. The full cubic shell at 131 with log weights satisfies $|A|^2<|C|^2$ by separate logarithm inequalities.

The project convention for the direction of a cubic turn depends on the least discriminant root. Inside the shell at 179, the primes 179 and 151 are turns. The primes 131 and 127 are reverse turns. The mixed reading is positive on 179 and 131 and negative on 151 and 127. Equal weight gives identical paints to the two members of each sign pair. The separate orientation bit and the nonzero coefficient recover the active cubic move. This calculation does not supply an intrinsic orientation on a conjugacy class.

- `CylinderOrientation.lean` checks the cubic labels and loss of orientation.
- `CylinderTriplePaint.lean` checks the frame, complex coordinates, energy split and real tie.
- `CylinderIntegerPlanes.lean` proves the descent.
- `CylinderComplexReadout.lean` connects the descent, three projections, actual field score and log-weighted shell.

## Rebound beyond the original scan

The reported upper bounds 6.991, 1.947 and 1.271 were computed on three disjoint finite ranges. The next experiment isolates a shell at $m=13\,360\,686\,397$ where the ratio $R_m=(S_m)_+^2/D_m$ is enclosed between 1.720203 and 1.720204. The value stays above 1.271 from 13,322,851,466 through 13,420,852,705. The first states outside both ends have directed upper bounds below 1.271. This run contains 98,001,240 integer cutoffs. Adjacent cutoffs reuse most of the same primes.

For this display, only primes congruent to 1 modulo 12 contribute. Remove the common factor 8. The active weights are $+\log p$ for either turn and $-2\log p$ for a fixed mark. A swap contributes zero. The shell contains 24,197,833 turns and 12,093,339 fixed marks, leaving a surplus of 11,155. With the logarithms replaced by one, the ratio is
$$
\frac{11155^2}{24197833+4\cdot12093339}\approx1.714648 .
$$
Already at the preceding cutoff the log-weighted ratio exceeds 1.719891. The change at the reported cutoff is one turn entering. The run above 1.271 begins with the exit of fixed prime 6,661,425,733. It ends at the exit of turn prime 6,710,426,353. Neither boundary event explains the size of the interior surplus.

An interval of closed width 246 has at most 21 candidates in one residue class modulo 12. Even removing any 750 active primes from the witness shell leaves its ratio above 1.271. The Lean implication uses the three numerical inputs $S/8\ge257068$, $D/64\le38416436000$ and $w_p/8\le47$. The external integer calculation checks those inputs. It also yields a direct conservative guarantee for 774 deletions.

### How to reproduce the finite check

Run the Windows launcher in the rebound folder with Node.js and the MSVC 2022 x64 tools. It writes a new mask of about 342 MiB and the reports under results. The search is exploratory. The integer check and separate cubic classifier verify the selected interval.

1. Enumerate the two quadratic forms and sieve the progression. Look for a large value in the state changes through $2^{34}-1$ using floating point. No claim of global maximality is needed.
2. Recompute the witness shell and walk in both directions until crossing 1.271. Use directed integer bounds at scale $2^{34}$ for logarithms and its square for the diagonal. After binary reduction the short final log increment is bounded using $r/(t+r)\le\log(1+r/t)\le r/t$. All sums and comparisons at the threshold use integers. Every entry and exit uses the same endpoints.
3. Independently sieve the progression in segments. Compute $X^p-X$ modulo $X^3-X-1$ over the prime field. A zero remainder identifies complete splitting. For a nonzero remainder the multiplication determinant distinguishes a shared root from a three-cycle. The classifier agrees with every mask entry in the test interval $(2^{32},2^{34}-1]$, including 139,911,120 primes congruent to 1 modulo 12. The witness alone has 72,587,480 such primes. The prime sieve and arithmetic checks run outside the Lean kernel.

The observed run is not a peak in the formal sense for this field. The existing support theorem rules out a positive peak when $R_m\le7$ and the band width is at least one. The new work checks what would follow from an eventual ratio bound for each field. If $R_m\le C$ throughout the cells of $[U,V]$, then
$$
A_+(U,V)\le\sqrt C(d_B+d_L)V(V-U).
$$
At fixed relative width this grows at most quadratically in $U$. That is sufficient for the exponential budgets. It does not assert that the undamped positive area is finite over the entire half-line. A failing Galois field would force some fixed $\kappa>0$ with more than $\exp((1/2+\kappa/2)U)$ cells above ratio $\exp(\kappa U)$ on every sufficiently late window of each fixed positive relative width.

## Fixed windows and ordered paints

Let $x_k,y_k$ be the signed block gains of the overfield and sextic. Pay the common part $\min((x_k)_+,(y_k)_+)$ once. Write $E(f,g)$ for the sum of $[(x_k)_+-(y_k)_+]_+$ over exactly those blocks. Then $V_f-V_g=E(f,g)-E(g,f)$. The identity uniquely fixes the net correction. It permits subtracting genuine losses before imposing a bound. A preselected sextic schedule at exponent $\kappa/2$ can be shared across all fields. Failure of the supplied statement would force one field and one exponent for which the net gain exceeds $\exp(\kappa U/2)$ on **every sufficiently late good sextic window** at each fixed width. Good windows must be established independently for this assertion to be nonvacuous.

The sextic maximal abelian base is the discriminant −23 quadratic field. In the minimal compositum and for $m\ge46$, put $b_p=2c_p\log p$ for the true sextic field weight, where $c_p$ is the raw signed coefficient. The upper field weight is $4b_p$ in class 1 modulo 12 and zero otherwise. Its difference from the sextic weight is $3b_p$ or $-b_p$, giving the absolute estimate $3\sum|b_p|$ for this field pair on the same shell. No universal signed cancellation rate follows just by taking absolute values.

For the three normals the score is $2\Re(nQm)$. The full product recovers the paint via $Q=n(nQm)m$. The mirrored frame has $cQb=mQo$ and $|nQm-mQo|^2=3|C|^2$. Under a full mirror the scalar score stays fixed while the $i$ component of the difference changes sign. Reversing the order alone gives $2\Re(mQn)=2w-\mathrm{upperRead}(Q)$. The products $iQj$ and $jQi$ always have equal length. The squared size of their half-difference minus that of their half-sum is $8(ad+bc)$ on the four residue totals. This vanishes for a single twist and is strictly negative in the full cubic shell at 131.

- `CylinderOrderedPaint.lean` proves the ordered and reflected product identities.
- `SignedPrimePairFixedWindow.lean` proves the schedule implication and fixed-field obstruction.
- `SignedPrimePairSexticCorrection.lean` checks both field normalizations and the same-window bound.
- `SignedPrimePairRatio.lean` proves the ratio area estimate and failure criterion.
- `SignedPrimePairCluster.lean` proves the support and removal implications with explicit numerical premises.
