# Exact Hu compatibility proof attempt

This isolated work follows the successful declaration diagnostic in
[run 47691136584](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47691136584),
job `146213769379`, source `fe938d658a87f51d399ac89f9ffbc1fb47930818`.
It recorded nine completed comparisons: six matches and three mismatches.
Both actual root topology terms and all four derivative declaration types
matched. The bodies of `DifferentiableOn`, `DifferentiableWithinAt` and
`HasFDerivWithinAt` mismatched. Both actual `HasFDerivAtFilter` declarations
were inductives, with 13 parameters and no indices. Separate checked witnesses
for comparison indices 0, 1 and 8 establish the two topology matches and the
last declaration's **type** match, not equality of the inductive predicates.

The diagnostic artifact `16005750388` has ZIP SHA256
`98921e9e3dd903fc0b4631ccdc7b55de25096282875ab1acfb8b95b3a0fe02d1`.
Its plan SHA256 is
`a734d4cad1f17385b8e62008c0c5f39471bdc906c4b762c89ade95f769eb5375`.
The original authenticated 139353-name selection also contains the actual
`hasFDerivAtFilter_iff_isLittleO` theorem and associated APIs; that selection's
SHA256 is `fe5d4d0c48fe0b70aa28c81a3f9bc07c8a1bfd56b5c7c9751ea1b2ca2a5c28c6`.
These observations justify checking a small explicit compatibility proof.
They do not establish that proof before its own hosted gates succeed.

## Actual Hu theorem prerequisite checked first

The native and archived iff theorem types have not been inferred from the
separate AxiomMath candidate. The hosted preflight imports the exact Hu
candidate and retains both actual theorem types, with all universe parameters
and hypotheses. It preserves the complete `forall` prefix and extracts only
the final `Iff` right side. Both resulting closed propositions must pass
`Kernel.check`, have sort `Prop`, and complete `Kernel.isDefEq` with a true
result after positional universe alignment. Ephemeral safe Prop-valued definitions
also check the exact declared universe-parameter scopes; they supply no proof
or axiom and are never exported. Raw input types, derived
propositions and exact comparison/error status are retained.

The preflight creates no theorem. A mismatch or kernel error stops the proof
attempt before compilation and identifies the unsatisfied obligation. No
extra hypothesis, equality axiom or replacement predicate is supplied.

Before downloading the candidate, a cheap source-bound GitHub smoke compiles
the complete auditor and runs a semantic fixture. The fixture checks that
bound-variable hypotheses survive extraction, identical right sides match,
different right sides fail, and a non-`Iff` terminal is rejected. A second fixture
retains an arbitrary universe `u` in `∀ (α : Type u) (x : α), x = x`; it passes
with `u` declared and rejects the same expression when `u` is undeclared. No
universe is instantiated to zero. Both the
proof and auditor source hashes are passed to the main job.

## Exact proof scope

`HuDifferentiabilityCompatibility.lean` proposes five term proofs:

1. For every `f : ℂ → ℂ`, continuous linear derivative `f' : ℂ →L[ℂ] ℂ` and
   filter `L : Filter (ℂ × ℂ)`, equivalence of the two actual
   `HasFDerivAtFilter` predicates, by their existing `iff_isLittleO` theorems.
2. The corresponding equivalence of `HasFDerivWithinAt` for every set and point.
3. Equivalence of `DifferentiableWithinAt` by mapping the derivative witness.
4. Equivalence of `DifferentiableOn` pointwise over every set.
5. `nativeHecke : HeckeSevenEighths.heckeL_zeroFreeStatement`, obtained by applying
   the unchanged original `HuArchived.HeckeSevenEighths.heckeL_zeroFree` and
   replacing only the differentiability conjunction.

The final type is the existing native statement constant. It retains every
number-field and unitary Hecke-character quantifier; the same existential
function and pole set; the subsingleton, simple-pole and `Re(p)=1` clauses;
the exact coefficient `HasSum` identity on `Re(s)>1`; and nonvanishing for
`Re(s)>7/8` away from the pole set. No ERH or critical-line statement is added.

The filter product uses the actual `SProd.sprod` API and `Filter.instSProd`
seen in both Hu `HasFDerivWithinAt` bodies. It does not use the `Filter.prod`
spelling rejected by the separate Axiom compatibility compiler attempt
[47692679118](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47692679118),
job `146218657992`. This is an API elaboration correction; no derivative
hypothesis or filter is changed.

## Hosted gates and evidence

The unchanged original Hu candidate authenticator verifies artifact identity,
ZIP bytes/digest, sealed manifest, candidate object, original source/gate
hashes and configurations. The saved candidate was created under
`HeckeStableChallenge` plus the `Mathlib` umbrella, so the workflow restores
the full exact pinned Mathlib cache. The original candidate and its source
identity, public helper, auxiliary and anchor evidence remain unchanged.

The sequence is bounded: actual iff preflight (180 seconds), proof compilation
(10 minutes), exact-type and axiom audit (5 minutes), then a fresh independent
replay of **only the new adapter module** (15 minutes), all at `-M12000`.
The pinned `LeanChecker.replayFromImports` imports dependencies and replays
the target module's own constants. The already completed 139392-declaration
candidate replay is not repeated or newly claimed.

The auditor retains all five exact theorem types and proof expressions. It
requires the final wrapper's direct dependency on the exact original Hu root,
the first equivalence's dependency on both actual iff theorems, a completed
match to the unchanged full native target, and only `propext`,
`Classical.choice`, `Quot.sound` in the axiom boundary. It rechecks original
root-expression pins and actual prerequisite types. The original root proof
expression is retained, and its SHA256 must agree before compilation and
after the adapter audit. The same adapter object
family is hash-bound across audit and fresh replay; the unchanged candidate
bundle is authenticated again afterward.

`compatibilityVerified` becomes true only after every gate completes. The
receipt always retains `accepted=false`, `providerIssued=false` and
`originalProviderGatesRun=false`. A partial object is retained only as failure
evidence. A successful compatibility result would still require explicit
compatibility-provider integration retaining every original identity, public
helper, auxiliary, anchor, native-target, axiom and replay obligation, including
native provider/entry object replay. The original issuer remains unchanged
and unissued; its archived-root definitional mismatch is still recorded. The old
original-root definitional mismatch is not erased. The Hu → outer-strip
supplier → complete census dependency remains explicit for height-31 Dottie.

All new source, actual premise/type observations, compiler diagnostics,
resource records, object hashes and replay evidence are retained for 30 days.
The candidate was already authenticated and reuploaded by the completed
run `47691136584` as artifact `16004797063`,
`hu-declaration-checkpoint-fe938d658a87f51d399ac89f9ffbc1fb47930818-1`.
GitHub reports that retained outer ZIP as 760266668 bytes, SHA256
`6154d2ace42eaa95d71be9329dbe05cde20991c3fb1b8b6b5c850518a6cb9a16`,
expiring `2027-01-05T19:24:32Z`. It contains the exact authenticated original
candidate archive (SHA256
`47938d7d180b10380bf3f583d9e20c7aba7db33b4ce52da834849ef4535761e2`)
and download receipt. The compatibility workflow deliberately avoids another
760 MB retained copy. It fetches the pinned original input once and retains
its manifest and download receipt alongside all new small adapter objects,
raw hypotheses, diagnostics and replay evidence.
Every Lean operation runs on GitHub; no Lean work is performed locally.
