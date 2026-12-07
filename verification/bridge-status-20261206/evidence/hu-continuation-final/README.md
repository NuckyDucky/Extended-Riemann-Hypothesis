# Final Hu continuation stop: memory limit before replay

[Run 47644302412, job 146065571459](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47644302412/job/146065571459) finished with a **Lean memory-limit failure** at commit `bdf089653059697660553312327173ffc680f8df`. The failing step was “Replay the original proof with all exact provider gates.” The original transport log ends with `excessive memory consumption detected at 'interpreter'`; its command used `-M13000`. The resource log reports **32:10.93 elapsed**, **13,312,452 KiB maximum resident memory**, and **exit status 1**. This run did not reach a new exact native statement comparison.

## What completed

The cheap driver smoke, native challenge replay, helper type/body/proof checks, and instance-anchor checks have success markers. The full export parsed 255,014 declarations. Closure selection converged after 12 passes at **139,353 selected declarations and 139,392 relocated names**. The selected-layout diagnostic and raw original/renamed/native statement output were saved.

The status file still says `phase: closure-selection`, `kernelReplayCompleted: false`, and `postReplayGatesCompleted: false`. That phase label is the last persisted checkpoint, not evidence that selection itself failed. The saved selected-layout and statement files show selection progressed farther. The source excerpt places relocated-map construction after those outputs and before the absent `kernel-replay-started` checkpoint. This localizes the stop to pre-replay preparation; the precise final allocation is not logged.

## What was not produced

The separately authenticated objects archive contains only the five `HeckeStableChallenge` object/IR files and `input/authenticated.json`. There is **no `HuTransportedCandidate` object, no candidate checkpoint, and no accepted Hu provider**. The job log explicitly says no post-kernel candidate was produced. Fresh candidate inspection and independent candidate replay therefore did not run.

The raw statement file is diagnostic text. Its presence under a directory named `quarantine` does not make it a saved proof candidate. This memory failure supplies no new completed mismatch, proof rejection, or theorem acceptance.

## Next concrete issue

A further Hu replay needs a resource repair: reduce or profile peak allocation between closure selection and kernel replay, or use a worker with sufficient memory while keeping all source identity, helper, constructor, replay, exact native statement, and provider gates. The present evidence does not establish that a particular memory-limit increase will suffice. Repeating the unchanged 13,000 MiB run has no new diagnostic justification. No full retry was launched during this evidence review.

`provenance.json` binds every preserved file and explicitly labelled excerpt to the exact original diagnostic and object artifacts. Large helper/layout/raw-expression tables and proof archives are not duplicated here. The original inputs remain available as retained artifact `15985781086`; availability is separate from proof acceptance.
