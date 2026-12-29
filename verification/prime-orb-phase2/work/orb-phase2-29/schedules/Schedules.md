# Choosing the compression scale after the patch widths

**GREAT NEWS.** [Grids.lean](Grids.lean#L68) gives simultaneous intervals of integer tests. For any finite set \(A\) of positive integers and any \(n\ge0\), there are fixed natural numbers \(C,D\) with \(D>0\) and arbitrarily large \(k\) such that

\[
   a\in A,\qquad 2^{ak}\le t\le 2^{ak+n}
   \quad\Longrightarrow\quad \mathrm{Tests}(C,D,t).
\]

The same \(k,C,D\) work for every indicated \(a,t\). At each such \(t\), the quantifiers still allow all lists of at most \(2^{\lfloor t/D\rfloor}\) signed legal columns. The integer witness of height at most \(2^{Ct}\) can depend on the list. For example, set \(A=\{1,2,3\}, n=7\). With \(B=2^k\), all integer widths in the three intervals \([B,128B],[B^2,128B^2],[B^3,128B^3]\) work together.

[The strongest checked version](Grids.lean#L18) chooses \(C,D\) from any positive integer \(d\) first. Then every \(A,n\) satisfying \(2(n+13)\sum_{a\in A}a<d\) works. For every sufficiently large \(R\), there is a common \(k\in[1000dR,1001dR)\). The example above takes \(d=241\). The threshold for \(R\) may depend on \(A,n\). [The price theorem](Grids.lean#L93) specializes the family to \(\{1\}\) and \(n=0\), proves Separation and checks the exact type of OrbArithmetic.price_pair.

This is a different way to use the two compressions. The graph still reaches every one of the 3,849 published slot names and all 55 Epics outside the eight assembly sets. An independent construction of the integer tests remains open.

## The sequence obstruction

[Theorem packing](Packing.lean#L90) takes \(d>0\), \(a=2^{(\mathrm{Two.size}+1)2d}\). The separator scheme at rate \(12a\) chooses \(K>0\) before \(M\). Put \(g=1001+4(K+4)\). For each \(M\) use the fixed parameters \(p\) built from \(a,K,M\). For all sufficiently large \(R\), take **any** sequence with

\[
 2^{1000dR}\le W_0,\qquad
 4096 W_i\le W_{i+1}\ (0\le i<2R+g),\qquad
 W_{2R+g}\le 2^{1001dR}.
\]

At least one \(W_i\) in the union of the two index ranges \([0,R)\) and \([R+g,2R+g)\) fails \(p.\mathrm{CanPatch}\). This means failure of \(\mathrm{CanExpand}(K,M,p.L,p.H,2W_i)\). No success is assumed at the \(g\) intermediate indices or the last endpoint. The sequence assertion alone can be vacuous for a small \(d\). For \(d>24\), the progression \(W_i=2^{1000dR+12i}\) fits eventually. With \(M=12000K+3\) this immediately yields cofinal failures at the fixed admissible \(K,p.L,p.H\). The stronger density argument below avoids the need to fix a progression.

The key choice is [split_scale](Packing.lean#L41). Put \(j=\lfloor\log_2 W_R\rfloor\), \(T=\lfloor(j+g)/1000\rfloor+1\). This puts \(T\) in \([dR,2dR]\). The exponent of \(W_R\) fits below \(1000T\) with \(g\) spare bits. Growth across the intermediate indices gives \(W_{R+g}\ge 2^{1000T+1}\). Thus the first record count fits the phase A budget while the second starting width absorbs the actual slab and ten encoding bits. The bound \(T\le 2dR\) pays for the common stock \(B(\mathrm{Two.size})\le a^R\). This gives two valid Flex.Path records at one Scale. [collide](Packing.lean#L66) calls compression once for the host slab and once for the subsequent family of recut slabs. The host still forces an odd discrepancy, contrary to the two modular errors of at most \(1/4\) each.

**Why the same literal path cannot serve both stages with these budgets.** By monotonicity the first path has every entry at most its last entry, bounded above by \(B(1000)/4\) by final_width. The second path has every entry at least its initial entry. That entry is at least \(B(1000)+10\) by initial and \(B(\mathrm{Two.size})\ge1\). Hence the two paths are disjoint at any common scale. Also SmallA permits cap \(N B(\mathrm{peak}+10^{20})\) whereas the host needs SmallB cap \(N B(\mathrm{peak}-\mathrm{gap}/10)\). These are obstacles for the present interfaces. They leave open different host or capacity arguments.

## Count the exceptional intervals

[Theorem density](Density.lean#L98) fixes \(d>0\) and obtains \(C,D,e,g\), \(D>0\), before all sufficiently large \(R\) and all \(n\in\mathbb N\). In the half-open range

\[
     1000dR-e\ \le k <\ 1001dR-e-n
\]
there are at most \((n+13)(2R+g)\) integers \(k\) for which even one \(t\in[2^k,2^{k+n}]\) fails Tests. Subtractions in Lean are natural subtractions. The candidate count is \(dR-n\) for fixed \(n\) and large \(R\).

1. Write \(J=(4K)^2+1\), \(e=\lfloor\log_2 J\rfloor-1\). From a bad test width \(t\) take \(W=\lfloor(tJ+1)/2\rfloor\). Then \(\lfloor2W/J\rfloor=t\), and [recenter](Density.lean#L76) gives \(2^{k+e}\le W\le2^{k+e+n+1}\). The contrapositive of failed_patch_by_energy supplies a usable patch at \(W\).
2. [count](Density.lean#L30) orders all exceptional exponents and takes every \((n+13)\)-th, including position zero. Consecutive selected intervals leave at least twelve exponent steps between the upper and lower bounds. More than \((n+13)(2R+g)\) bad exponents would therefore give the forbidden sequence.
3. For each \(a\in A\), apply density at \(aR\). Multiplication by \(a\) is injective and takes \(k\in[1000dR,1001dR-e-n)\) into the corresponding candidate range. The union bound charges at most \(2(n+13)R\sum_A a+|A|(n+13)g\) bad choices. Strict budget slack pays the constant and the two endpoint losses.

**Further consequence in ordinary mathematics.** Fix \(d,n\). The upper natural density of exceptional exponents over *all* nonnegative \(k\) is at most \(2(n+13)/d\). To see this, let \(F(X)\) count exceptions below \(X\) and take \(R=\lfloor(X+e+n)/(1001d)\rfloor\), \(L=1000dR-e\), \(U=1001dR-e-n\). Eventually \(0<L<U\le X\) and \(X-U<1001d\). Thus

\[
 F(X)\le F(L)+(n+13)(2R+g)+1001d.
\]

Put \(\alpha=2(n+13)/d\). Since \(X-L\ge dR-n\), this gives \(F(X)-\alpha X\le F(L)-\alpha L+(n+13)g+1001d+\alpha n\). For large \(X\), \(L/X\to1000/1001<1\). Iteration therefore contributes \(O(\log X)\) in total. At \(d=2800,n=1\) the upper exception density is at most one percent. This counts **dyadic intervals by exponent**. It gives no such bound on the proportion of integer widths by magnitude. The finite band estimate and simultaneous powers are Lean checked. This global iteration is a written consequence.

## Two Knit results and a stronger bus bound

Let \(L\) be a Knit. Let \(r_i\) count its records with terminal \(i\), and \(u\) count its nonterminal records. The new [capacity theorem](Records.lean#L131) proves

\[
 \#\{(x,c):c\in L.\mathrm{Cfg}(x)\}
 \ \le\ 2^u\prod_i r_i .
\]

Here the left side counts **all input strings at once**. The balanced socket condition, at most one root, and nonempty multiset imply that every terminal has exactly one row value. This uses the supplied Knit soundness law and the panel's unique vertex at each terminal. The [decoder](Records.lean#L60) reads bit \(i\) by testing whether the rows include a record at \(i\) with bit true. This recovers the input. The row multiset is duplicate-free by Valid.nodup. It can thus be encoded by one row per terminal and an arbitrary subset of the nonterminal rows. Socket constraints can exclude many such codes.

For a fixed bus input and \(P\) processors, [deal_bound](Records.lean#L164) bounds all deals by \((2^u\prod_i r_i)^P\). There is no additional factor for the number of calls. The tuple of configurations with their terminal values recovers the processor queries, which determine the call by query_inj. In fact [erased](Records.lean#L173) only needs the tuple of row multisets, without the headers. Applying records_rows yields [recorded](Records.lean#L193), checked at the exact type of Bus.records_inj. Both Knit statements were checked at their exact types too. They are available here as local replacements. The schedule price proof has not been rebuilt with these replacements installed.

This count measures the *number of configurations* across inputs. The SmallB cap is a bound on the *number of rows in a configuration*. Converting one measure to the other is a separate mathematical task. For example, increasing the number of nonterminal rows can make the product estimate much too large.

## What the 55 Epics tell us

The [short list](outside.tsv) comes from CheckRetained.py --outside with UTF-8 output. `CheckSchedules.log` gives every direct caller in the loaded packing walk. The earlier ranking measures connections across the original proof. The following split follows actual uses.

* **Knit.Cfg.ext**, rank 10, has eight direct callers in this walk. They are Bus.records_inj, Catalog.back_expand, Catalog.surj, Grammar.Init.value, Grammar.Ready.count, Knit.Proj.equiv_fiber, the Fintype proof for Cfg, and Recut.Stage.faithful. The shortest path here goes through Flex.Path.start and Init.value. The path through advance and the counting proof also matters. Equality of the rows suffices by proof irrelevance. Supplying only the bus theorem leaves seven callers.
* **Knit.existsUnique_valid**, rank 11, has four direct callers. Catalog.sound and Recut.Stage.decode consume existence. Bus.records_inj and Recut.Stage.faithful consume uniqueness. The first two can use the explicit read operation. The latter two can compare two readings of the same multiset. The price proof still uses the historical callers.
* **Catalog.surj**, rank 54, feeds both the equivalence of the expansion choices and Correct.size. Its underlying requirement is that every configuration in a fiber expands from a tuple of choices. An upper count can use an injection, but exact signed sums also need the missing direction or an independent weighted identity. A promising replacement target is an equality of signed sums over each fiber with an explicit bound on the support. This is stronger than a one-sided count.
* **Codec.Emits.sumElim**, rank 24, has five callers crossing the two phases. Replacing a single phase leaves the other. Likewise the new record count does not provide the time bounds for packet_fast and public_fast.

The first two rows above use GrammarKnit, GrammarReplace, PhaseABus and PhaseBRows.

## Signed area cross-check

Here is a written conversion between the two conventions. For rational increments \(q_0,\ldots,q_{m-1}\), put \(z_0=0\) and \(z_{i+1}=z_i+q_i\). Expansion of the recurrence in `Disk.lean` gives

\[
 \mathrm{area}(q)=\sum_{i<j}\det(q_i,q_j)
 =\sum_{i<m}\det(z_i,z_{i+1}).
\]

After casting to real coordinates, the final closing chord back to zero has zero determinant. Thus the disk reading equals twice closedArea on the **prefix vertices**, and the sum of the upper right commutator entries on successive vertices equals twice the disk reading. Prepending an increment \(x\) changes the disk reading by \(\det(x,\sum q_i)\), zero for any collinear pair. Closure is one sufficient case. This gives the elementary mathematical identity behind Map.area_cons_closed. The graph still needs its routing and network applications.

## Checks and dependency boundary

The active public control was fe4b594f1b26f1713821b6e79b5ebea09c88bc47. These checks preceded the Phase II archive. [Packing](../../../reports/orb-phase2-29/schedules/Packing.log), [Density](../../../reports/orb-phase2-29/schedules/Density.log), [Grids](../../../reports/orb-phase2-29/schedules/Grids.log) and [Records](../../../reports/orb-phase2-29/schedules/Records.log) passed Check-SharedLean.ps1 at Lean 4.37.0. Packing and Records use the ordered project libraries from the matching energy receipt list. Density imports Packing with `Inputs.json`, and Grids imports Density with `DensityInputs.json`.

The following full walks had safe workflow checks at the matching revisions, no missing declarations or truncation and exactly propext, Classical.choice and Quot.sound. The reached field in the engine excludes the root. The table adds it back. These are direct loaded environments. No fresh independent kernel replay was run.

| Root | Count including root | Check |
|---|---:|---|
| Schedules.packing | 29,416 | [walk](PackingAudit.json) and workflow |
| Schedules.density | 40,015 | [walk](DensityAudit.json) and workflow |
| Schedules.pair | 93,641 | [walk](GridsAudit.json) and workflow |
| Records.decoder | 6,899 | [walk](DecoderAudit.json) and workflow |
| Records.deal_bound | 9,509 | [walk](DealAudit.json) and workflow |
| Records.recorded | 9,097 | [walk](RecordsAudit.json) and workflow |

The three Records walks exclude Knit.Cfg.ext, Knit.existsUnique_valid, Bus.records_inj and Map.Panel.eq_root. All reach Knit.sound. The price walk excludes Slots.windows, Slots.contradiction, Slots.route, Schedule.windows, Dense.fixed_by_energy, Dense.intervals_by_energy, Direct.separation_by_energy, Direct.pair_by_energy and OrbArithmetic.price_pair. It requires the two Knit names, Slots.pointwise, Flex.Path.compress and advance, Descent.failed_patch_by_energy, Schedules.simultaneous_powers, Direct.cannot_buy and Four.pair.

[CheckSchedules.py](CheckSchedules.py) cross-references the exact public joined slot set with local names. All 3,849 appear, including all 55 marked Epics. The loaded packing walk attributes 3,864 names to Tensor owners. Its 15 additional names include the local ownership of Graded.Numeric.assemblyStep and its private support. The local price walk has 5,130 Tensor owners' declarations. Different environments can assign different owners or proofs. These counts do not replace the published joined comparison of 5,115. The schedule improvement is in the mathematical output, with the historical compression and host still required.
