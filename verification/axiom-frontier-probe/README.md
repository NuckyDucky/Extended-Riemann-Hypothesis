# Actual AxiomMath derivative frontier

This bounded diagnostic inspects `HasFDerivAtFilter`, the prerequisite omitted
by the completed component probe. It preserves that probe's eight outcomes and
three checked witnesses; it does not repeat its already completed comparisons.

## Exact starting point

- Component source: `fc7ce377f654eac6d903624aac3d062375a41a4f` on PR 183.
- Component run: [47648330927](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47648330927),
  job `146078517273`.
- Both native root interfaces still have completed mismatches. The separate
  candidate replay in run `47644316753`, job `146065724119`, passed.
- The earlier component probe checked the two actual topology terms equal and
  all three derivative declaration types equal. `DifferentiableOn`,
  `DifferentiableWithinAt`, and `HasFDerivWithinAt` definition values mismatch.
  Witness index 6 concerns a declaration type, not its body.

The omitted-frontier reason did not establish a declaration kind or sole cause.
The pinned [Mathlib source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Defs.lean)
declares native `HasFDerivAtFilter` as a proposition-valued structure. The hosted
probe must still record the actual imported native and archived `ConstantInfo`
records before selecting a compatibility proof. Source spelling alone does not
establish the archive's kind or the equality of constructor fields.

## Inspection and bounds

`FrontierProbe.lean` imports the same exact candidate, stable native challenge,
and complex-instance module as the completed component probe. It checks actual
object resolution, root names, identical main/quantitative root types, module
ownership, and the standard three-axiom reports. The unchanged original Python
checker validates both root-expression SHA-256 pins and the complete 5,211-module
private import environment.

The new report records each actual declaration's kind, safety, universe
parameters, full type and available value expressions, dependency names, and
kind-specific metadata. For an inductive it records the constructor names from
`InductiveVal.ctors`, each actual constructor declaration, and the named recursor
with all rule right-hand sides. Known `isLittleO`/`isLittleOTVS` APIs and
equivalence theorems are inspected on both sides; an absent name is explicitly
recorded as absent. There are at most 32 declaration records. The report makes
no complete-transitive-graph claim.

Only the new frontier is compared: its declaration types and its actual
constants at aligned positional universe arguments. A third value comparison is
allowed only when both actual declarations are safe total definition/opaque
values. A skipped comparison records the observed kinds or universe-arity
obligation. This is at most three fresh comparison processes, each bounded to
75 seconds and `-M14000`. Genuine mismatches, kernel errors, timeouts, and process
failures remain separate outcomes.

No equivalence theorem or provider is synthesized by this diagnostic. A
declaration type match or a successful inspection does not discharge either
full native interface. Any later compatibility theorem must use the inspected
types and constructor fields, undergo its own kernel check, and retain every
original provider gate.

## Authenticated inputs and hosted smoke

The original `candidate_inputs.py`, hygiene verifier, replay tool, native
statement, provider gates, continuation, and completed component-probe sources
are unchanged and hash checked. The pinned candidate comes from run
`47628758082`, source `fcd88b3c6002cd59b7a299378faf1ec61576ee72`, artifact
`15982458325` (609,026,025 bytes):

- Artifact SHA-256: `17acd0a699a52c48a853a51ead793fbe124ec3385b7f81c2a07b0f9966c69370`.
- Candidate object SHA-256: `5b5e42b2cc61e903a39c1ecc0a8e1d69bf1c51f03c96fa10192968688596021d`.
- Original sealed manifest SHA-256: `0e12c2ab46d905c1c7444786d7b0ebcec7680f179a05179345e339d90dfb539e`.

The isolated `axiom-frontier-probe.yml` push paths do not select either original
transport or completed component workflow. Its cheap job runs the Python
rejection tests, checks protected sources, and compiles/runs the complete new
driver on the pinned GitHub compiler. The smoke exercises declaration-kind,
constructor, and recursor reporting using core declarations before any candidate
or Mathlib download. The expensive job requires that smoke and binds the exact
driver SHA-256 to its output.

The authenticated original candidate ZIP is retained for 30 days before the
probe. Raw root/frontier/comparison expressions, observed kinds, all logs,
resource reports, current source/configuration hashes, and provenance are
retained even on failure. Every diagnostic summary keeps `accepted`,
`providerIssued`, `fullNativeInterfaceProved`, `priorRootObligationDischarged`,
and `independentReplayPerformed` false.

All Lean compilation and execution is delegated to GitHub Actions. Local
validation is limited to text, Python integrity/rejection fixtures, and static
workflow inspection. Hosted frontier results are pending until the new workflow
actually completes.
