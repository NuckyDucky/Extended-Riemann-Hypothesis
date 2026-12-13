# External research library inventory, 2026-12-09

Purpose: identify, authenticate and replay reusable mathematics for the existing Heat–Landau development, without modifying any stable ERH source or the local historical probe. This branch is a research staging area.

## Primary sources and extraction order

- Olga Holtz, [The Riemann Hypothesis for humans](https://arxiv.org/abs/2612.03144v1), 2026-12-02. Lemma 2.1: fourth-power quadrature and holomorphic Mellin error. Lemma 3.1: simultaneous quadratic twist selection. Theorem 1.1: conditional signed sampled bound implying RH. Lemma 4.1: exact two-cutoff reduction and summable auxiliary error. Proposition 5.1: same-subspace height/finite-place comparison. Corollary 5.2: conditional arithmetic criterion. Condition (A) is an arithmetic input, not a proved bound in this note.
- Baiying Liu, [On the Extended Riemann Hypothesis for Totally Real and CM Fields](https://arxiv.org/abs/2612.00545), first submitted 2026-11-30. Record version-specific theorem statements, field restrictions, centered-prime inequality, covolume and local arithmetic estimates. Its totally real/CM hypothesis is not an automatic application to a non-CM S3 splitting field.
- Levent Alpöge with Claude, [announcement](https://alpo.ge/remark.pdf), 2026-11-20. Use the compact Sernau rewriting for initial source extraction; do not import the final GRH conclusion into a purported independent proof.
- Luke Sernau et al., [compact formalization](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact), released 2026-11-25, pinned commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0. [Independent replay report](https://mrubinst.github.io/grh-lean-compact-check/). Upstream toolchain and Mathlib match the current ERH pins. The manifest identifies 16 exact upstream targets and their selected declarations. Upstream source code remains unmodified.
- Michael Rubinstein, [outline](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf), version 1.5.7 dated 2026-11-29 per Holtz. Use as a mathematical dependency guide, not a certificate.
- OpenAI, [math research repository](https://github.com/openai/math), inspected at 231fff3d84657fd4e36282e32c099d048bbe6b68. Initial focus: 2026-09-30 quasi-RH, 2026-10-01 uniform Landau–Siegel exclusion, 2026-10-05 alternate quasi-RH. Inventory the estimates and hypotheses (including the stated finite-order Hecke scope over Q(sqrt(-3))); do not assume a proof applies to discriminant -23. Determine whether a corresponding formalization actually exists before claiming a reusable Lean artifact.
- Classical prerequisites: Heath-Brown quadratic large sieve (Acta Arith. 72 (1995), 235–275, Cor. 2); Montgomery–Vaughan, Multiplicative Number Theory I; Bombieri–Gubler, Heights in Diophantine Geometry, section 1.3. Distinguish cited prerequisites from locally replayed results.

## Current executable targets

The four Holtz seed modules are independently written candidate proofs of finite algebraic consequences of the paper. They establish neither the full quadrature lemma nor its global arithmetic estimate. The upstream workers build each selected module's exact transitive source closure, independently replay the selected target and audit the named declarations including their transitive axiom dependencies. Shared upstream dependencies may be rebuilt across isolated workers; every closure is fresh and uses only the exact pinned source and Mathlib. Objects and evidence are retained for later deduplication and transport.

This is a library acquisition stage, not an ERH proof-completion claim. Subsequent application requires explicit matching of hypotheses, coefficients (including ramification and prime powers), normalizations and cofinal estimates. No final RH/GRH conclusion is imported as a replacement for any unresolved ERH obligation.

## Acceptance

Exact Git and Mathlib pins; compile success; no sorry or sorryAx in compilation logs; selected exports must report only propext, Classical.choice, Quot.sound or no axioms; exact expected-module independent replay; artifact checksums. Errors and warnings are retained. The new seed modules additionally enforce warnings as errors. An individual successful target proves only its recorded declarations under their actual hypotheses; the whole batch succeeds only if all 20 targets succeed. Local probe output is neither consumed nor modified.

## Follow-up batch (2026-12-09)

The first batch remains on its original branch and is not restarted. This follow-up separately repairs the three Holtz seed failures reported by run 48259435189: an absolute-value parser ambiguity and redundant tactics that were rejected by strict linting. The propositions are unchanged. Ten additional compact-library targets are pinned in `manifest.json`, with selected exports covering twist selection, character sums, conditional zero exclusion, global heights, Hecke heights, traces, covolumes, local duality, reciprocity, and holomorphic minors. The new workflow runs only those ten targets and the three repaired seeds; it uses the same source-closure compiler, axiom audit, replay checker, memory cap and artifact policy. The arithmetic hypotheses in the sampled/one-sided criteria remain explicit. Neither batch alone establishes the full Holtz quadrature theorem or an ERH application.
