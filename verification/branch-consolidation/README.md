# ERH branch consolidation

Active development: `research/formal-target-integration-20261207` (PR #204). This consolidation preserves all 22 branch tips recorded in the manifest, incorporates the current main and the latest Gaussian/Frobenius lineage, and brings the missing research directories and 41 formal-target statements into the same tree without overwriting existing files.

Seven existing proof/research workflows are additionally routed to the integration branch. Historical workflows and original commits are retained. No proof is accepted merely because a source or a branch has been merged; the original compilation, axiom and replay checks still determine mathematical acceptance.

`verify.py` checks the immutable consolidation snapshot and all pinned branch ancestry, exact source tree identities, workflow changes, protected configuration, and added-file syntax. It does not run or certify the mathematics itself.

Use this branch for further integration and do not create a fresh branch for each verification packet. Older refs may be deleted only once their histories and any unique artifacts are confirmed preserved. GitHub connector branch deletion is not available here.
