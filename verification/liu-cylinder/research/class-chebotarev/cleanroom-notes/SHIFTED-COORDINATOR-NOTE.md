# Coordinator note for `cleanroom-shifted-20261224` (not for the implementer)

This note records what the spec writer saw before writing `SPEC.md`, for the later leakage review.

- **Definitions.** Copied verbatim from **[OpenAI]** `Tensor/Layout.lean` (`tmul`, `wire`), `Tensor/Price.lean` (`bits`) and `Tensor/WireGeometry/Crossing.lean` (`W`, `Quad`, `rev`, `Cut`, `Cut.eval`, `Works`, `CutSizes`).
- **Statement.** The statement of `WireGeometry.shifted` (`Crossing.lean:41`).
- **What the writer knew of the method.** The proof's call structure: `exists_scaled_dimensions`, `laurentCrossingIdentity`, `truncatedIdentity_of_laurent`, `coefficientIdentity_of_truncated`, `exists_integral_factors` and `pairing_left_inverse`. The docstrings of the fermion books: Wick expansion, CAR, the Wick kernel's two tails, and fermionic energy states with log-counts growing like √energy. In short, the mechanism: wire energy cutoffs, and bridges counting states at the summed energy.
- **Withheld from SPEC.md.** All of the above method. The "Remarks" (the trivial range |δ| ≥ 2tu, and the squares of the rates summing to 2(t²+u²)) follow from the statement alone.
- **Literature policy.** Work before 1 November 2026 only, and no paper citing OpenAI's tensor geometry or answering Naslund's crossing problem. This keeps the fermion construction from leaking in secondhand (for example via Bulgaru, Hexagon 2612.00814).

## Contamination event and relabeling (24 December, about 09:30)

**What happened.** About an hour in, the original agent (`cleanroom-shifted-20261224`) reported that its background context had come to include one of Nick's chat messages. That message quoted the coordinator's summary of the mechanism: anticommutation splits the crossing, and counting states by energy gives square-root rates. It also mentioned theta functions. The agent opened no forbidden file or page. It flagged the leak in its first status update, before writing any files.

**How the leak arrived.** The message was sent after the agent was launched, so user messages evidently can reach running subagents.

**Decision.**
- The original track continues, **relabeled idea-informed (not clean-room)**. Its namespace becomes `Informed.Shifted`, and NOTES.md opens with a provenance section separating its steps from before and after the leak.
- Its pre-leak steps are its own: the swap and partial-transpose reformulation, the reading of the rates as the two diagonals of a parallelogram, the binor base case, and a tensor-power bound of 1.79.
- A **new strict track**, `cleanroom-shifted-strict-20261224`, was launched with the same spec plus a rule: the only inputs are the prompt and SPEC, and any outside context must be reported and not used.

## The strict subagent was contaminated at spawn; plan for real isolation (about 09:40)

- **Spawn context.** The strict subagent reported that its context, from launch, contained copies of Nick's recent chat messages. These included the quoted mechanism summary (Clifford anticommutation; square-root rates from counting states by energy). So subagents spawned from this conversation inherit recent user messages, quotes included.
- **Action.** The agent was stopped before it wrote anything; its folder holds only SPEC.md.
- **Consequence.** No subagent of this conversation can be a clean room for `shifted` while that summary is in recent context. The project memory also holds the summary.
- **Plan.** Run the strict track as a **fresh Claude Code session started inside `cleanroom-shifted-strict-20261224`**. That gives it its own empty project memory, with no CLAUDE.md in any parent folder (checked). Its brief is only "read SPEC.md and follow it", and it reports through a `STATUS.md` file.
