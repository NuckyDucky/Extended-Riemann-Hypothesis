# From the two tilted areas to Frobenius weights

Let $K$ be the discriminant $-23$ sextic, $A(a,b)=a^2+ab+6b^2$, $B(a,b)=2a^2+ab+3b^2$ and $r_Q(p)$ the number of integral vectors with $Q(a,b)=p$. Put $D(p)=(p-1)/p^2$. The actual quaternion read $E_θ(n)$ is `E31.PairedArea.negArea θ n`.

For **every prime**, including 2 and 23, the raw area identities are

$$\sqrt{E_{-2}(p)}/6=(\log p)r_A(p)/4,\qquad \sqrt{E_1(p)}/6=(\log p)r_B(p)/4.$$

There exists **one fixed** $x$ in the nonidentity part of the commutator subgroup such that for every prime $p>23$

$$W_1(p)=D(p)\sqrt{E_{-2}(p)}/6,\qquad W_x(p)=D(p)\sqrt{E_1(p)}/6,$$

$$D(p)\sqrt{E_θ(p)}=2|1-θ|W_1(p)+2|2+θ|W_x(p)\quad(θ\in\mathbb R).$$

Here $W$ is OpenAI's `primeWeight`, whose normalization is $\mathrm{mass}(g,p) D(p)\log p$. A represented $B$ prime has two integral witnesses, hence half weight. To identify the principal weight, the residue polynomial $r^2-r+6$ detects degree one in the quadratic subfield. Completing the square identifies the same test with noninertness of the ellipse, so the principal weight plus twice the turn weight equals $\mathrm{dLog}(p)\,\mathrm{coeff}(\mathrm{false},p)/2$. Subtracting twice the turn gives the claimed $A$ normalization. These are local equalities. No prime-sum cancellation estimate follows here.

## Verification

[AreaMatch31.lean](AreaMatch31.lean) contains the raw counts at lines 24 and 29, fixed turn at 146, quadratic split criterion at 213, combined weight at 255, principal identities at 273 and 280, and all tilts at 286. [Check4.log](Check4.log) is the clean shared Lean 4.37.0 run. All sixteen declarations printed only `propext`, `Classical.choice`, `Quot.sound`. [Gate.jsonl](Gate.jsonl) records 2168.43 MiB resident and 10170.63 MiB commit at peak. [Verified.json](Verified.json) and [Receipts.json](Receipts.json) bind the source, ordered inputs, receipt, log and object. [AreaMatch31-Libs.json](AreaMatch31-Libs.json) is for downstream checks, [Libs.json](Libs.json) for the source itself. At 16:40 UTC the engine matched the checked receipt and the [graph](Workflow.json) was pending. This evidence establishes a shared check against pinned inputs. Full transitive audit and an independent rebuild are separate.

The direct import of both TurnClass and WindingPrice failed on a duplicate declaration of `OrbArithmetic.Windows.ask` in TurnClass and OrbStrip. The overlapping object hashes matched, but distinct modules can redeclare the same constant. I kept WindingPrice and FrobeniusConjugacy and replayed only `PrimeOrb.Sextic.pair` and `PrimeOrb.Paper.one_turn` from [TurnClass](../../../orb-turn-free29/TurnClass.lean), lines 17–67 and 194–213, as local declarations. The residue proof is from [Discriminant23QuadraticResidue](../../../../L37/revision-work/verification/cylinder-channels/source/Discriminant23QuadraticResidue.lean), lines 21–70. [ReplayChecks.json](ReplayChecks.json) verifies those source slices after name substitutions. [TiltInputPin.json](TiltInputPin.json) checks all three area source, receipt and object hashes against the neighboring evidence. The earlier failed checks remain as diagnostics.

The engine's first cross-project lead was the divisor-to-point step in `OrbCrofton.Probe18.geometric_band`. It propagates a known Turns predicate through divisibility and uses it to select points with the prescribed norm. The [audit](Bridge.json) checks those paths. That implication still requires an initial Turns witness and the cutoff assumptions. The present proof instead uses `OrbWinding.Price.form_iff_shell` and `OrbWinding.Price.derived_shell` on a single prime before choosing any finite window.

