# Exit interviews for the 112 Tensor declarations

[Summary and causes](Exit.md) · [Full names and incoming edges](Exits.tsv) · [Check the paths](CheckExits.py) · [Original tiers](../../../verification/liu-cylinder/research/prime-orb/Ranking.md)

Each heading links to the earlier source. The text explains the job it did and where that job moved. An analogue can have a different hypothesis, parameter or conclusion. The checker verifies reachability and the membership of the groups. The description of each job comes from reading the proofs.

The 83 entries below include constructors and record fields. I list all 29 numbered proofs under the declarations that used them. A helper number alone gives no separate mathematical interpretation. Names omit the common Diagonal prefix or a private module prefix.

Users belong to the last of the four proofs that still reaches the name. A superscript T marks a reference already present in the user's type. Other references occur outside its type, including constructor links. The table retains the three constructor self-links. For each name, the TSV also records all users in the original proof.

[Schedule](#schedule) · [Integer](#integer) · [Direct](#direct)

## Schedule

54 originals leave when two scheduled runs replace the all-parameter interface.

### [`HasCompression`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarSpec.lean#L113)

*Outside the theorem ranking*

Promised compression for every admissible slab family and every choice of three size parameters with t ≥ 100, eventually in scale. The contradiction asks for two families at one common scale. It never needs the full parameter range.

The Schedule proof uses [`Schedule.simultaneous` (line 46)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWindows.lean#L46). The direct proof uses [`Slots.contradiction` (line 55)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbMissing.lean#L55).

**Last users**  `Recut.Stage.obtain_stage`<sup>T</sup>, `FieldTarget.OrbMatrixInput.matrix_obstruction`, `CompressionImpliesPhaseA`, `CompressionImpliesPhaseB`, `PatchImpliesCompression`, `Recut.assemblyStep`, `PhaseA.final`

### [`PatchImpliesCompression`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarSpec.lean#L122)

*Outside the theorem ranking*

Turned the eventual patch rule into the full compression guarantee. The proof supplies the needed patch calls to each finite run. It can use the resulting compressions immediately.

The Schedule proof uses [`Schedule.simultaneous` (line 46)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWindows.lean#L46). The direct proof uses [`Slots.contradiction` (line 55)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbMissing.lean#L55).

**Last users**  `PatchImpliesCompression.assemblyStep`<sup>T</sup>

### [`PatchImpliesCompression.assemblyStep`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L703)

*Chapter · rank 926*

Chose a separator scheme, invoked the patch rule and built the full compression guarantee. Both routes choose a separator scheme first. Schedule proves one of two lists has a failed call. The final construction forces a whole interval of failures.

The Schedule proof uses [`Schedule.windows` (line 80)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWindows.lean#L80). The direct proof uses [`Slots.windows` (line 135)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbMissing.lean#L135).

**Last users**  `FieldTarget.OrbMatrixInput.matrix_obstruction`

### [`CompressionImpliesPhaseA`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Final.lean#L27)

*Outside the theorem ranking*

Converted universal compression into a first approximation for every sufficiently large host scale. The first approximation accepts a singleton host compression at the chosen scale. The direct route supplies an explicit bound on its records.

The Schedule proof uses [`Two.first` (line 46)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbTwo.lean#L46). The direct proof uses [`Wide.first` (line 240)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L240).

**Last users**  `CompressionImpliesPhaseA.assemblyStep`<sup>T</sup>, `PhaseA.final`<sup>T</sup>

### [`CompressionImpliesPhaseA.assemblyStep`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean#L138)

*Chapter · rank 928*

Exposed the compiled first-phase proof as a single implication. The new code applies the host slab, compression and output construction at the selected scale. It still uses the original host representation.

The Schedule proof uses [`Two.first` (line 46)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbTwo.lean#L46). The direct proof uses [`Wide.first` (line 240)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L240).

**Last users**  `FieldTarget.OrbMatrixInput.matrix_obstruction`

### [`CompressionImpliesPhaseB`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Final.lean#L29)

*Outside the theorem ranking*

Converted universal compression into an eventual second approximation. Given a first output satisfying the size and speed bounds, one compression for the recut family at this scale suffices.

The Schedule proof uses [`Two.second` (line 56)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbTwo.lean#L56). The direct proof uses [`Slots.second` (line 47)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbSlots.lean#L47).

**Last users**  `Recut.assemblyStep`<sup>T</sup>

### [`PhaseA`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Final.lean#L22)

*Outside the theorem ranking*

Required a uniform threshold before selecting any fast host and a quarter-error bound for every input. The threshold is handled by the schedule. The first output still works for every input, so the host may choose the decisive input later.

The Schedule proof uses [`Two.first` (line 46)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbTwo.lean#L46). The direct proof uses [`Wide.first` (line 240)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L240).

**Last users**  `FieldTarget.OrbMatrixInput.matrix_obstruction`, `CompressionImpliesPhaseA`, `PhaseA.final`

* `PhaseA._proof_1` (Poem · rank 2,607) was used by `FieldTarget.OrbMatrixInput.matrix_obstruction`, `PhaseA`, `PhaseA.final`.

### [`PhaseB`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SoupFast.lean#L111)

*Outside the theorem ranking*

Required a uniform threshold for turning any admissible first output into a second one. The second construction uses the same scale as the first and acts on its actual output. Its quarter-error guarantee remains pointwise.

The Schedule proof uses [`Two.second` (line 56)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbTwo.lean#L56). The direct proof uses [`Slots.second` (line 47)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbSlots.lean#L47).

**Last users**  `FieldTarget.OrbMatrixInput.matrix_obstruction`, `CompressionImpliesPhaseB`, `Recut.assemblyStep`

* `PhaseB._proof_1` (Poem · rank 2,526) was used by `FieldTarget.OrbMatrixInput.matrix_obstruction`, `PhaseB`, `Recut.assemblyStep`.

### [`PhaseA.arity_pos`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean#L38)

*Poem · rank 2,929*

Certified that a host slab has at least one terminal. The elementary arity inequality is proved inline from the positive scale parameters in both constructions.

The Schedule proof uses [`Schedule.simultaneous` (line 56)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWindows.lean#L56). The direct proof uses [`Slots.contradiction` (line 87)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbMissing.lean#L87).

**Last users**  `PhaseA.final`

### [`PhaseA.final`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean#L125)

*Chapter · rank 1,240*

Obtained a threshold, compressed a host slab and converted the loom into a small fast output. The scale is already fixed. A supplied compression and the original loom construction suffice.

The Schedule proof uses [`Two.first` (line 46)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbTwo.lean#L46). The direct proof uses [`Wide.first` (line 240)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L240).

**Last users**  `CompressionImpliesPhaseA.assemblyStep`

### [`Recut.Stage.obtain_stage`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBSlabs.lean#L238)

*Chapter · rank 713*

Chose one threshold to build a recut stage for every starter using universal compression. The proof constructs the stage directly from the chosen slabs, their value identity and their compression.

The Schedule proof uses [`Two.second` (line 62)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbTwo.lean#L62). The direct proof uses [`Slots.second` (line 53)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbSlots.lean#L53).

**Last users**  `Recut.assemblyStep`

### [`Recut.assemblyStep`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBOutput.lean#L535)

*Chapter · rank 927*

Provided the eventual second-phase implication and packaged its output guarantees. The new proof calls the existing recut stage’s output, size, speed and value lemmas directly.

The Schedule proof uses [`Two.second` (line 56)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbTwo.lean#L56). The direct proof uses [`Slots.second` (line 47)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbSlots.lean#L47).

**Last users**  `FieldTarget.OrbMatrixInput.matrix_obstruction`

### [`Scale.exists_large`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Scale.lean#L56)

*Poem · rank 2,498*

Found a scale whose parameter was at least the larger of two thresholds. The schedule realizes every sufficiently large prescribed parameter. The final argument chooses T = dR to synchronize the two runs.

The direct proof uses [`Schedule.every_scale` (line 70)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWindows.lean#L70).

**Last users**  `FieldTarget.OrbMatrixInput.matrix_obstruction`

* `Scale.exists_large._proof_1_1` (Poem · rank 3,338) was used by `Scale.exists_large`.

* `Scale.exists_large._proof_1_2` (Poem · rank 3,338) was used by `Scale.exists_large`.

### [`Grammar.Params.plan`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L675)

*Chapter · rank 1,688*

Combined eventual estimates and an all-late patch hypothesis into one plan. Uniform estimates are separated from the finite patch calls. Each path contributes its own widths and round count.

The Schedule proof uses [`Schedule.prepare` (line 220)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L220). The direct proof uses [`Flex.eventual_bounds` (line 46)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L46).

**Last users**  `PatchImpliesCompression.assemblyStep`

* `Grammar.Params.plan._proof_1_1` (Poem · rank 3,028) was used by `Grammar.Params.plan`.

* `Grammar.Params.plan._proof_1_4` (Poem · rank 3,028) was used by `Grammar.Params.plan`.

* `Grammar.Params.plan._proof_1_5` (Poem · rank 3,028) was used by `Grammar.Params.plan`.

* `Grammar.Params.plan._proof_1_6` (Poem · rank 3,028) was used by `Grammar.Params.plan`.

### [`Grammar.Params.Plan`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L284)

*Outside the theorem ranking*

Stored the assumptions for all T rounds at fixed widths. The scheduled record requests only the widths it uses. The final path also allows R ≤ T and variable widths.

The Schedule proof uses [`Schedule.Rounds` (line 26)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L26). The direct proof uses [`Flex.Path` (line 56)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L56).

**Last users**  `Grammar.Params.Plan.advance`<sup>T</sup>, `Grammar.Params.Plan.basic`<sup>T</sup>, `Grammar.Params.Plan.basic_width`<sup>T</sup>, `Grammar.Params.Plan.buffer`<sup>T</sup>, `Grammar.Params.Plan.buffer_le_cap`<sup>T</sup>, `Grammar.Params.Plan.compress`<sup>T</sup>, `Grammar.Params.Plan.depth`<sup>T</sup>, `Grammar.Params.Plan.depth_ok`<sup>T</sup>, `Grammar.Params.Plan.dimensions`<sup>T</sup>, `Grammar.Params.Plan.final_cap`<sup>T</sup>, `Grammar.Params.Plan.final_width`<sup>T</sup>, `Grammar.Params.Plan.finish`<sup>T</sup>, `Grammar.Params.Plan.initial`<sup>T</sup>, `Grammar.Params.Plan.labels`<sup>T</sup>, `Grammar.Params.Plan.labels_ok`<sup>T</sup>, `Grammar.Params.Plan.mk`<sup>T</sup>, `Grammar.Params.Plan.patch`<sup>T</sup>, `Grammar.Params.Plan.quota_drop`<sup>T</sup>, `Grammar.Params.Plan.quota_start`<sup>T</sup>, `Grammar.Params.Plan.reserve`<sup>T</sup>, `Grammar.Params.Plan.shrink`<sup>T</sup>, `Grammar.Params.Plan.start`<sup>T</sup>, `Grammar.Params.Plan.terminals_le_quota`<sup>T</sup>, `Grammar.Params.plan`<sup>T</sup>, `PatchImpliesCompression.assemblyStep`

### [`Grammar.Params.Plan.mk`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L284)

*Outside the theorem ranking*

Constructed the old plan record from its fields. The new records have different fields. Their constructors replace this one when the proof assembles a route.

The Schedule proof uses [`Schedule.Rounds.mk` (line 26)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L26). The direct proof uses [`Flex.Path.mk` (line 56)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L56).

**Last users**  `Grammar.Params.Plan`, `Grammar.Params.Plan.mk`, `Grammar.Params.plan`

### [`Grammar.Params.Plan.shrink`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L285)

*Poem · rank 1,930*

Fixed the shrink factor at a = 2^(m+1). The final induction needs a > 1 and a separate stock inequality B(m) ≤ a^R. The construction makes a concrete choice before running it.

The Schedule proof uses [`Schedule.Rounds.shrink` (line 27)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L27). The direct proof uses [`Flex.Path.shrink` (line 60)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L60).

**Last users**  `Grammar.Params.Plan.quota_drop`, `Grammar.Params.Plan.quota_start`

### [`Grammar.Params.Plan.reserve`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L286)

*Poem · rank 2,618*

Reserved 4aK units per terminal within B(1). The same reserve is proved uniformly for both variable schedules and read from the common estimates.

The Schedule proof uses [`Schedule.Rounds.reserve` (line 28)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L28). The direct proof uses [`Flex.Bounds.reserve` (line 38)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L38).

**Last users**  `Grammar.Params.Plan.terminals_le_quota`

### [`Grammar.Params.Plan.initial`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L287)

*Poem · rank 2,678*

Fitted the original input library inside the first prescribed width. The path compares the actual input width u with the selected initial width W(0).

The Schedule proof uses [`Schedule.Rounds.initial` (line 29)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L29). The direct proof uses [`Flex.Path.initial` (line 62)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L62).

**Last users**  `Grammar.Params.Plan.start`

### [`Grammar.Params.Plan.basic`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L288)

*Poem · rank 2,618*

Guaranteed 12K ≤ B(t+1) at the first width. The uniform estimate uses 12K ≤ B(1) and the path lower bound transfers it to every requested width.

The Schedule proof uses [`Schedule.Rounds.basic` (line 30)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L30). The direct proof uses [`Flex.Bounds.basic` (line 39)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L39).

**Last users**  `Grammar.Params.Plan.basic_width`

### [`Grammar.Params.Plan.buffer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L289)

*Poem · rank 2,618*

Bounded the expansion buffer at the final prescribed width. All selected widths lie below a common upper bound. One buffer estimate there pays for the smaller widths.

The Schedule proof uses [`Schedule.Rounds.buffer` (line 31)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L31). The direct proof uses [`Flex.Bounds.buffer` (line 40)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L40).

**Last users**  `Grammar.Params.Plan.buffer_le_cap`

### [`Grammar.Params.Plan.depth`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L290)

*Poem · rank 2,618*

Controlled the depth at the largest width and first quota. The new proof keeps a worst-case estimate, then bounds the chosen width and remaining quota separately.

The Schedule proof uses [`Schedule.Rounds.depth` (line 32)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L32). The direct proof uses [`Flex.Bounds.depth` (line 41)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L41).

**Last users**  `Grammar.Params.Plan.depth_ok`

### [`Grammar.Params.Plan.labels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L291)

*Poem · rank 2,618*

Bounded certificate overhead at the worst area, cap and dimension. The uniform record compares the same overhead to the smallest available width bound.

The Schedule proof uses [`Schedule.Rounds.labels` (line 33)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L33). The direct proof uses [`Flex.Bounds.labels` (line 42)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L42).

**Last users**  `Grammar.Params.Plan.labels_ok`

### [`Grammar.Params.Plan.patch`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L293)

*Poem · rank 2,678*

Asked for every patch width from B(t+1) onward. Only the R transition widths W(0) through W(R−1) need patches. The terminal width pays for output and needs no patch.

The Schedule proof uses [`Schedule.Rounds.patch` (line 35)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L35). The direct proof uses [`Flex.Path.patch` (line 66)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L66).

**Last users**  `Grammar.Params.Plan.advance`

### [`Grammar.Params.Plan.dimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L294)

*Poem · rank 2,678*

Bounded the final dimension by B(1). The path uses R ≤ T and the old dimension monotonicity to transfer the same bound.

The Schedule proof uses [`Schedule.Rounds.dimensions` (line 36)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L36). The direct proof uses [`Flex.Bounds.dimensions` (line 43)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L43).

**Last users**  `Grammar.Params.Plan.finish`

### [`Grammar.Params.Plan.final_width`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L295)

*Poem · rank 2,678*

Ensured (K+1) times the terminal width plus three fits in B(t+100). The scheduled proof first tightens the allowance to B(t+14). The final path accepts a separate bound h for each output.

The Schedule proof uses [`Schedule.Rounds.final_width` (line 37)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L37). The direct proof uses [`Flex.Path.final_width` (line 67)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L67).

**Last users**  `Grammar.Params.Plan.finish`

### [`Grammar.Params.Plan.final_cap`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L296)

*Poem · rank 2,678*

Controlled the final charge cap by 2^B(1). The new bound covers every admissible path and is transferred using monotonicity.

The Schedule proof uses [`Schedule.Rounds.final_cap` (line 38)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L38). The direct proof uses [`Flex.Bounds.final_cap` (line 44)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L44).

**Last users**  `Grammar.Params.Plan.finish`

### [`Grammar.Params.Plan.quota_drop`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L343)

*Poem · rank 1,974*

Proved strict drop in the allowance from one round to the next. The remaining allowance uses R rounds. Strict decrease follows from a > 1 and positivity.

The Schedule proof uses [`Schedule.Rounds.quota_drop` (line 47)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L47). The direct proof uses [`Flex.Path.drop` (line 74)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L74).

**Last users**  `Grammar.Params.Plan.advance`

* `Grammar.Params.Plan.quota_drop._proof_1_1` (Poem · rank 3,399) was used by `Grammar.Params.Plan.quota_drop`.

### [`Grammar.Params.Plan.quota_start`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L349)

*Poem · rank 2,077*

Paid for the initial library from the quota at round zero. The path uses its stock inequality directly, allowing fewer rounds than T.

The Schedule proof uses [`Schedule.Rounds.quota_start` (line 53)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L53). The direct proof uses [`Flex.Path.start_supply` (line 81)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L81).

**Last users**  `Grammar.Params.Plan.start`

* `Grammar.Params.Plan.quota_start._proof_1_2` (Poem · rank 3,508) was used by `Grammar.Params.Plan.quota_start`.

### [`Grammar.Params.Plan.terminals_le_quota`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L355)

*Poem · rank 2,142*

Kept enough allowance for 4aK times the terminal count at every round. The proof carries the same reserve through the R-round allowance.

The Schedule proof uses [`Schedule.Rounds.terminals_le_quota` (line 59)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L59). The direct proof uses [`Flex.Path.terminals_bound` (line 85)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L85).

**Last users**  `Grammar.Params.Plan.advance`

### [`Grammar.Params.Plan.basic_width`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L360)

*Poem · rank 2,133*

Established 12K ≤ width at the current step. The transition now chains the uniform minimum and the selected width’s lower bound inline.

The Schedule proof uses [`Schedule.Rounds.basic_width` (line 64)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L64). The direct proof uses [`Flex.Path.advance` (line 170)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L170).

**Last users**  `Grammar.Params.Plan.advance`

### [`Grammar.Params.Plan.buffer_le_cap`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L363)

*Poem · rank 2,123*

Covered the current buffer with the current cap. The new argument controls the chosen W(r) by its common upper bound and uses cap monotonicity.

The Schedule proof uses [`Schedule.Rounds.buffer_le_cap` (line 67)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L67). The direct proof uses [`Flex.Path.buffer_le_cap` (line 90)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L90).

**Last users**  `Grammar.Params.Plan.advance`

### [`Grammar.Params.Plan.labels_ok`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L372)

*Poem · rank 1,884*

Checked that certificate labels fit at each round. The common worst-case label estimate is specialized to r ≤ R ≤ T and the selected width.

The Schedule proof uses [`Schedule.Rounds.labels_ok` (line 76)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L76). The direct proof uses [`Flex.Path.labels_ok` (line 99)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L99).

**Last users**  `Grammar.Params.Plan.advance`

### [`Grammar.Params.Plan.depth_ok`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L377)

*Poem · rank 2,029*

Verified the charge gate’s depth bound at each fixed round. The actual remaining allowance and W(r) are compared to the common upper bounds.

The Schedule proof uses [`Schedule.Rounds.depth_ok` (line 81)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L81). The direct proof uses [`Flex.Path.depth_ok` (line 105)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L105).

**Last users**  `Grammar.Params.Plan.advance`

### [`Grammar.Params.Plan.start`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L420)

*Chapter · rank 1,451*

Built the initial compression state, including its first invariant. The original initialization is adapted to a variable first width and R-round reserve.

The Schedule proof uses [`Schedule.Rounds.start` (line 99)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L99). The direct proof uses [`Flex.Path.start` (line 144)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L144).

**Last users**  `Grammar.Params.Plan.compress`

### [`Grammar.Params.Plan.advance`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L440)

*Chapter · rank 1,206*

Advanced a state while preserving approximation and charge bounds. The flexible transition applies the old one-step estimates, then widens to a chosen next width at least 4096 times the current one.

The Schedule proof uses [`Schedule.Rounds.advance` (line 119)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L119). The direct proof uses [`Flex.Path.advance` (line 164)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L164).

**Last users**  `Grammar.Params.Plan.compress`

* `Grammar.Params.Plan.advance._proof_1_1` (Poem · rank 2,923) was used by `Grammar.Params.Plan.advance`.

* `Grammar.Params.Plan.advance._proof_1_2` (Poem · rank 2,923) was used by `Grammar.Params.Plan.advance`.

* `Grammar.Params.Plan.advance._proof_1_3` (Poem · rank 2,923) was used by `Grammar.Params.Plan.advance`.

* `Grammar.Params.Plan.advance._proof_1_4` (Poem · rank 2,894) was used by `Grammar.Params.Plan.advance`.

* `Grammar.Params.Plan.advance._proof_1_5` (Poem · rank 2,894) was used by `Grammar.Params.Plan.advance`.

### [`Grammar.Params.Plan.finish`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L485)

*Chapter · rank 1,462*

Trimmed the last state into a compression at its original output width. The final path trims after R rounds, permits a separate output parameter and retains the record bound.

The Schedule proof uses [`Schedule.Rounds.finish` (line 165)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L165). The direct proof uses [`Flex.Path.finish` (line 210)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L210).

**Last users**  `Grammar.Params.Plan.compress`

### [`Grammar.Params.Plan.compress`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L509)

*Chapter · rank 1,238*

Iterated through all T stages using separators and the plan. The induction is on the requested R transitions. It still produces the library’s compression object.

The Schedule proof uses [`Schedule.Rounds.compressAs` (line 189)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbRounds.lean#L189). The direct proof uses [`Flex.Path.compress` (line 235)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L235).

**Last users**  `PatchImpliesCompression.assemblyStep`

* `Grammar.Params.Plan.compress._proof_1_1` (Poem · rank 3,440) was used by `Grammar.Params.Plan.compress`.

## Integer

18 more leave when a failed expansion yields an integer test at a specified width.

### [`CrossingRule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean#L70)

*Outside the theorem ranking*

Gave one height rate, after precision and count rate, for a crossing fit at every late width. The induction assumes a failed integer test at the single quotient width and derives only the local crossing data it uses.

The direct proof uses [`Descent.descend` (line 36)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDescent.lean#L36).

**Last users**  `NoCrossing.impossible`<sup>T</sup>, `NoCrossing.mk`<sup>T</sup>, `Patch.Polygon.straighten`<sup>T</sup>, `Patch.Polygon.depth_lemma`<sup>T</sup>, `CrossingImpliesPatch`, `CrossingImpliesPatch.assemblyStep`, `Schedule.no_crossing`

* `CrossingRule._proof_1` (Poem · rank 2,466) was used by `Patch.Polygon.depth_lemma._proof_1_2`<sup>T</sup>, `Patch.Polygon.depth_lemma._proof_1_3`<sup>T</sup>, `FieldTarget.RootedPrice.obstruction`, `CrossingRule`, `Patch.Polygon.depth_lemma`.

### [`CrossingImpliesPatch`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchSpec.lean#L81)

*Outside the theorem ranking*

Turned a crossing rule into an eventual expansion theorem. The changed implication starts from a failed expansion and returns an integer test at a specified smaller width.

The direct proof uses [`Descent.failed_patch` (line 125)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDescent.lean#L125).

**Last users**  `CrossingImpliesPatch.assemblyStep`<sup>T</sup>

### [`CrossingImpliesPatch.assemblyStep`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchFinish.lean#L233)

*Chapter · rank 950*

Chose M = 12000K + 3 and assembled exact expansion from straightening and masking. The same M, exact expansion and masking survive. The new proof runs the construction under failure of a test, obtaining a contradiction at the given width.

The direct proof uses [`Descent.failed_patch` (line 125)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDescent.lean#L125).

**Last users**  `Schedule.no_crossing`

* `CrossingImpliesPatch.assemblyStep._proof_1_1` (Poem · rank 3,548) was used by `CrossingImpliesPatch.assemblyStep`.

* `CrossingImpliesPatch.assemblyStep._proof_1_2` (Poem · rank 3,548) was used by `CrossingImpliesPatch.assemblyStep`.

* `CrossingImpliesPatch.assemblyStep._proof_1_3` (Poem · rank 3,548) was used by `CrossingImpliesPatch.assemblyStep`.

* `CrossingImpliesPatch.assemblyStep._proof_1_4` (Poem · rank 3,548) was used by `CrossingImpliesPatch.assemblyStep`.

### [`PatchRule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchSpec.lean#L75)

*Outside the theorem ranking*

For each K chose a positive M before L and H, then required eventual expansion whenever L > 2M and H > 2M. The descent fixes M explicitly and accepts all L and H. Its conclusion produces tests where expansion fails.

The direct proof uses [`Descent.failed_patch` (line 125)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDescent.lean#L125).

**Last users**  `Schedule.exclude`<sup>T</sup>, `Schedule.not_patch`<sup>T</sup>, `CrossingImpliesPatch`

### [`Patch.Polygon.depth_lemma`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchStraighten.lean#L259)

*Chapter · rank 1,013*

Inducted on a depth budget using a uniform crossing rule at each precision. The new induction combines the parent and child test budgets by maxima and keeps the quotient width fixed.

The direct proof uses [`Descent.descend` (line 36)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDescent.lean#L36).

**Last users**  `Patch.Polygon.straighten`

* `Patch.Polygon.depth_lemma._proof_1_1` (Poem · rank 3,479) was used by `Patch.Polygon.depth_lemma`.

* `Patch.Polygon.depth_lemma._proof_1_2` (Poem · rank 2,558) was used by `Patch.Polygon.depth_lemma`.

* `Patch.Polygon.depth_lemma._proof_1_3` (Poem · rank 2,558) was used by `Patch.Polygon.depth_lemma`.

* `Patch.Polygon.depth_lemma._proof_1_5` (Poem · rank 2,651) was used by `Patch.Polygon.depth_lemma`.

* `Patch.Polygon.depth_lemma._proof_1_6` (Poem · rank 2,651) was used by `Patch.Polygon.depth_lemma`.

* `Patch.Polygon.depth_lemma._proof_1_7` (Poem · rank 2,651) was used by `Patch.Polygon.depth_lemma`.

### [`Patch.Polygon.straighten`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchStraighten.lean#L314)

*Chapter · rank 756*

Used the energy bound to straighten every sufficiently late small polygon given the crossing rule. The energy estimate remains. The new version needs failure of the test at the corresponding quotient width.

The direct proof uses [`Descent.straighten` (line 102)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDescent.lean#L102).

**Last users**  `CrossingImpliesPatch.assemblyStep`

### [`Recut.Starter.slabs`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBSlabs.lean#L217)

*Chapter · rank 976*

Compiled the starter’s factors as slabs with input width B(10000). The same codec and factor identity first give width B(1002), then the actual B(1000)+10. The output parameter stays 10000.

The Integer proof uses [`Tight.slabs` (line 29)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbTight.lean#L29). The direct proof uses [`Slots.slabs` (line 31)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbSlots.lean#L31).

**Last users**  `Two.second`

## Direct

The final 40 originals leave when the compression gets flexible widths and a revised row bound.

### [`Grammar.Params.quota_anti`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L321)

*Poem · rank 3,203*

Used monotonicity of the old quota over T rounds to bound the current one. The proof bounds the exponent R−r by T directly. The worst-case original quota at zero remains.

The direct proof uses [`Flex.Path.depth_ok` (line 105)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L105).

**Last users**  `Schedule.Rounds.depth_ok`

### [`Grammar.Params.quota_pos`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L327)

*Poem · rank 3,136*

Certified positivity of the prescribed remaining quota. The new proof checks positivity of the R-round allowance inside the strict-drop argument.

The direct proof uses [`Flex.Path.drop` (line 75)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L75).

**Last users**  `Schedule.Rounds.quota_drop`

### [`Grammar.Params.quota_step`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L331)

*Poem · rank 2,376*

Factored the old allowance into a times the next allowance. The identical recurrence runs to the chosen endpoint R.

The direct proof uses [`Flex.left_step` (line 24)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L24).

**Last users**  `Schedule.Rounds.advance`, `Schedule.Rounds.quota_drop`

* `Grammar.Params.quota_step._proof_1_2` (Poem · rank 3,380) was used by `Grammar.Params.quota_step`.

### [`Grammar.Params.quota_end`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L335)

*Poem · rank 3,237*

Computed the terminal quota N times B(z) times B(1). The same value is reached at R, which can be smaller than T.

The direct proof uses [`Flex.left_end` (line 28)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L28).

**Last users**  `Schedule.Rounds.finish`

### [`Grammar.Params.Stage`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L397)

*Outside the theorem ranking*

Stored a compression state at round r of the fixed-width schedule. A level records the chosen W(r), uses a common cap and measures remaining work out of R.

The direct proof uses [`Flex.Level` (line 120)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L120).

**Last users**  `Grammar.Params.Stage.D`<sup>T</sup>, `Grammar.Params.Stage.G`<sup>T</sup>, `Grammar.Params.Stage.U`<sup>T</sup>, `Grammar.Params.Stage.dim_le`<sup>T</sup>, `Grammar.Params.Stage.finite`<sup>T</sup>, `Grammar.Params.Stage.invariant`<sup>T</sup>, `Grammar.Params.Stage.mk`<sup>T</sup>, `Grammar.Params.Stage.ok`<sup>T</sup>, `Grammar.Params.Stage.well`<sup>T</sup>, `Schedule.Rounds.advance`<sup>T</sup>, `Schedule.Rounds.finish`<sup>T</sup>, `Schedule.Rounds.start`<sup>T</sup>, `Schedule.Rounds.compressAs`

### [`Grammar.Params.Stage.mk`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L397)

*Outside the theorem ranking*

Constructed a state with the original types and invariant. The new constructor creates the corresponding level with the revised width and reserve.

The direct proof uses [`Flex.Level.mk` (line 120)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L120).

**Last users**  `Grammar.Params.Stage`, `Grammar.Params.Stage.mk`, `Schedule.Rounds.advance`, `Schedule.Rounds.start`

### [`Grammar.Params.Stage.D`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L398)

*Outside the theorem ranking*

Named the set of charge coordinates of a state. The new level carries its own coordinate type.

The direct proof uses [`Flex.Level.D` (line 122)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L122).

**Last users**  `Grammar.Params.Stage.G`<sup>T</sup>, `Grammar.Params.Stage.U`<sup>T</sup>, `Grammar.Params.Stage.dim_le`<sup>T</sup>, `Grammar.Params.Stage.finite`<sup>T</sup>, `Grammar.Params.Stage.invariant`<sup>T</sup>, `Grammar.Params.Stage.ok`<sup>T</sup>, `Grammar.Params.Stage.well`<sup>T</sup>, `Schedule.Rounds.advance`, `Schedule.Rounds.finish`

### [`Grammar.Params.Stage.finite`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L399)

*Chapter · rank 1,723*

Certified that the coordinate set is finite. The new level requires the same finiteness evidence.

The direct proof uses [`Flex.Level.finite` (line 123)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L123).

**Last users**  `Schedule.Rounds.advance`, `Schedule.Rounds.finish`

### [`Grammar.Params.Stage.dim_le`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L400)

*Chapter · rank 1,723*

Bounded the number of coordinates by the round dimension. The dimension bound is a field of the revised record.

The direct proof uses [`Flex.Level.dim_le` (line 124)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L124).

**Last users**  `Schedule.Rounds.advance`, `Schedule.Rounds.finish`

### [`Grammar.Params.Stage.G`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L401)

*Outside the theorem ranking*

Stored the cost gate over the state’s coordinates. The new level keeps the same kind of gate at its selected width.

The direct proof uses [`Flex.Level.G` (line 125)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L125).

**Last users**  `Grammar.Params.Stage.invariant`<sup>T</sup>, `Grammar.Params.Stage.ok`<sup>T</sup>, `Schedule.Rounds.advance`, `Schedule.Rounds.finish`

### [`Grammar.Params.Stage.ok`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L402)

*Chapter · rank 1,719*

Bounded the slopes and limits of the charge gate and fixed the distinguished coordinate at slope one and limit zero. The new record keeps this condition, and the transition uses the flexible depth estimate.

The direct proof uses [`Flex.Level.ok` (line 126)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L126).

**Last users**  `Schedule.Rounds.advance`, `Schedule.Rounds.finish`

### [`Grammar.Params.Stage.U`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L403)

*Outside the theorem ranking*

Assigned a kit to each slab index. The new level carries that indexed family for its own schedule.

The direct proof uses [`Flex.Level.U` (line 127)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L127).

**Last users**  `Grammar.Params.Stage.invariant`<sup>T</sup>, `Grammar.Params.Stage.well`<sup>T</sup>, `Schedule.Rounds.advance`, `Schedule.Rounds.finish`

### [`Grammar.Params.Stage.well`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L404)

*Chapter · rank 1,719*

Controlled configuration size, heat, charges and the number of records at each heat level along the prescribed progression. The selected width W(r) replaces the rigid progression. The area and cap checks still apply.

The direct proof uses [`Flex.Level.well` (line 128)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L128).

**Last users**  `Schedule.Rounds.advance`, `Schedule.Rounds.finish`

### [`Grammar.Params.Stage.invariant`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean#L405)

*Chapter · rank 1,710*

Coupled modular approximation and acceptance budgets for all admissible tuples. The new invariant keeps both guarantees and uses the remaining R-round allowance.

The direct proof uses [`Flex.Level.invariant` (line 129)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbFlex.lean#L129).

**Last users**  `Schedule.Rounds.advance`, `Schedule.Rounds.finish`

### [`PhaseA.Comp`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean#L58)

*Outside the theorem ranking*

Specialized compression to one host slab with output parameter 100. The final proof uses output parameter 900 and a separate row bound.

The direct proof uses [`Wide.Comp` (line 204)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L204).

**Last users**  `PhaseA.bounded`<sup>T</sup>, `PhaseA.bus`<sup>T</sup>, `PhaseA.bus._proof_1`<sup>T</sup>, `PhaseA.near`<sup>T</sup>, `PhaseA.small`<sup>T</sup>, `Two.first`

### [`PhaseA.bus`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean#L63)

*Outside the theorem ranking*

Read the coordinate type, single kit and gate out of the host compression. The bus takes the same three components from the revised compression type.

The direct proof uses [`Wide.bus` (line 213)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L213).

**Last users**  `PhaseA.bounded`<sup>T</sup>, `PhaseA.near`<sup>T</sup>, `PhaseA.small`<sup>T</sup>, `Two.first`

* `PhaseA.bus._proof_1` (Poem · rank 2,211) was used by `PhaseA.bus`.

### [`PhaseA.small`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean#L68)

*Poem · rank 2,358*

Turned the old host compression’s size certificate into Bus.Small. An explicit bound on the number of records supplies the new row field. The other bounds still come from compression.

The direct proof uses [`Wide.wide` (line 218)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L218).

**Last users**  `Two.first`

### [`PhaseA.bounded`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean#L75)

*Poem · rank 2,264*

Bounded the accepted terms on the host bus. The revised proof applies the new compression’s bound to the existing total terminal estimate.

The direct proof uses [`Wide.bounded` (line 225)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L225).

**Last users**  `PhaseA.near`

### [`PhaseA.near`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean#L93)

*Chapter · rank 1,284*

Summed call errors to approximate the host within a quarter modulo two. The same sum and call budget are applied to the wider bus.

The direct proof uses [`Wide.near` (line 231)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L231).

**Last users**  `Two.first`

### [`Bus.Small`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L34)

*Outside the theorem ranking*

Bundled the five constraints that make the loom executable within its limits. Only the row allowance changes in the new record. It is calculated from the lookup width.

The direct proof uses [`Bus.Wide` (line 28)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L28).

**Last users**  `Bus.Small.charge`<sup>T</sup>, `Bus.Small.charge_bound`<sup>T</sup>, `Bus.Small.charge_tile`<sup>T</sup>, `Bus.Small.dim`<sup>T</sup>, `Bus.Small.exp_bound`<sup>T</sup>, `Bus.Small.fast`<sup>T</sup>, `Bus.Small.limit`<sup>T</sup>, `Bus.Small.link`<sup>T</sup>, `Bus.Small.mk`<sup>T</sup>, `Bus.Small.narrow`<sup>T</sup>, `Bus.Small.offset_bound`<sup>T</sup>, `Bus.Small.preamble`<sup>T</sup>, `Bus.Small.rows`<sup>T</sup>, `Bus.Small.slope`<sup>T</sup>, `Bus.Small.step_bound`<sup>T</sup>, `Bus.Small.test`<sup>T</sup>, `Bus.Small.tile_len`<sup>T</sup>, `PhaseA.small`<sup>T</sup>

### [`Bus.Small.mk`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L34)

*Outside the theorem ranking*

Constructed the old five-field certificate. The certificate now includes the revised row bound and therefore has a new constructor.

The direct proof uses [`Bus.Wide.mk` (line 28)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L28).

**Last users**  `Bus.Small`, `Bus.Small.mk`, `PhaseA.small`

### [`Bus.Small.dim`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L35)

*Poem · rank 2,449*

Bounded the number of charge coordinates by B(1). The same bound is read from the new record.

The direct proof uses [`Bus.Wide.dim` (line 29)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L29).

**Last users**  `Bus.Small.fast`

### [`Bus.Small.rows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L36)

*Poem · rank 2,097*

Limited the record count to 2^B(200). The allowed number is now 2^floor(B(1000)/4). Two tile identifiers, each with two additional port bits, still fit in one lookup.

The direct proof uses [`Bus.Wide.rows` (line 30)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L30).

**Last users**  `Bus.Small.tile_len`

### [`Bus.Small.charge`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L37)

*Poem · rank 2,239*

Bounded each tile charge in magnitude by 2^B(1). The charge constraint is unchanged in the wider record.

The direct proof uses [`Bus.Wide.charge` (line 31)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L31).

**Last users**  `Bus.Small.charge_tile`

### [`Bus.Small.slope`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L38)

*Poem · rank 2,239*

Bounded each gate slope in magnitude by one. The wider record keeps the same slope bound.

The direct proof uses [`Bus.Wide.slope` (line 32)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L32).

**Last users**  `Bus.Small.step_bound`

### [`Bus.Small.limit`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L39)

*Poem · rank 2,312*

Bounded each gate limit in magnitude by D. The wider record keeps this limit.

The direct proof uses [`Bus.Wide.limit` (line 33)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L33).

**Last users**  `Bus.Small.offset_bound`

### [`Bus.Small.tile_len`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L58)

*Novel · rank 710*

Bounded the bit length of a tile identifier by B(200). The new row count pays for an identifier of at most floor(B(1000)/4) bits.

The direct proof uses [`Bus.Wide.tile_len` (line 49)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L49).

**Last users**  `Bus.Small.fast`, `Bus.Small.link`, `Bus.Small.narrow`

### [`Bus.Small.narrow`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L62)

*Chapter · rank 1,499*

Fitted the tile identifier in the available lookup width. A separate one-record estimate derives the same fit under the enlarged row budget.

The direct proof uses [`Bus.Wide.narrow` (line 63)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L63).

**Last users**  `Bus.Small.fast`, `Bus.Small.preamble`

### [`Bus.Small.preamble`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L67)

*Poem · rank 1,983*

Certified that the preamble predicate can be tested on an encoded record. The predicate survives. The width proof uses the new tile-length bound.

The direct proof uses [`Bus.Wide.preamble` (line 68)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L68).

**Last users**  `Bus.Small.test`

### [`Bus.Small.link`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L77)

*Chapter · rank 1,367*

Certified the link test between two encoded record ends. The proof now budgets two tile identifiers with two extra bits apiece.

The direct proof uses [`Bus.Wide.link` (line 78)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L78).

**Last users**  `Bus.Small.test`

### [`Bus.Small.test`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L99)

*Chapter · rank 1,263*

Combined the predicates into the loom test. The same predicates are supplied by the wider record’s preamble and link estimates.

The direct proof uses [`Bus.Wide.test` (line 100)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L100).

**Last users**  `Bus.Small.fast`

### [`Bus.Small.pin_bound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L106)

*Poem · rank 2,522*

Bounded a pin index by D independently of the row count. The same elementary inequality is proved inside the new namespace. The bound itself never needed a smaller bus.

The direct proof uses [`Bus.Wide.pin_bound` (line 107)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L107).

**Last users**  `Bus.Small.exp_bound`, `Bus.Small.fast`, `Bus.Small.step_bound`

### [`Bus.Small.step_bound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L109)

*Chapter · rank 1,094*

Bounded slope times shift by D. The proof uses the same slope and pin bounds, now read through the new record.

The direct proof uses [`Bus.Wide.step_bound` (line 110)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L110).

**Last users**  `Bus.Small.fast`, `Bus.Small.offset_bound`

### [`Bus.Small.offset_bound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L116)

*Chapter · rank 1,156*

Bounded the offset magnitude by 2D. The wider certificate supplies the same limit and step estimates.

The direct proof uses [`Bus.Wide.offset_bound` (line 117)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L117).

**Last users**  `Bus.Small.charge_bound`, `Bus.Small.fast`

### [`Bus.Small.charge_tile`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L122)

*Chapter · rank 1,118*

Converted the signed tile charge bound to a natural-number magnitude. The same conversion uses the new charge field.

The direct proof uses [`Bus.Wide.charge_tile` (line 123)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L123).

**Last users**  `Bus.Small.charge_bound`, `Bus.Small.exp_bound`

### [`Bus.Small.exp_bound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L128)

*Poem · rank 2,101*

Controlled the exponent attached to a loom record. The exponent calculation is carried over with the new pin and tile bounds.

The direct proof uses [`Bus.Wide.exp_bound` (line 129)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L129).

**Last users**  `Bus.Small.fast`

### [`Bus.Small.charge_bound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L139)

*Poem · rank 2,095*

Controlled the total charge attached to a loom record. The charge calculation uses the revised record’s bounds on the tile and offset.

The direct proof uses [`Bus.Wide.charge_bound` (line 140)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L140).

**Last users**  `Bus.Small.fast`

### [`Bus.Small.fast`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean#L149)

*Chapter · rank 843*

Combined the tests and numerical bounds into a speed certificate for the loom. The wider input certificate still supplies the same speed guarantee used to build the output.

The direct proof uses [`Bus.Wide.fast` (line 150)](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbWide.lean#L150).

**Last users**  `Two.first`
