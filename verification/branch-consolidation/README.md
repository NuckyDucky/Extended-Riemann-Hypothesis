# ERH branch consolidation

[PR #204](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/204) brings the development history into `main`. The manifests pin commits so a later reader can recover every recorded tip without depending on the continued existence of a branch name.

## Check the history

Run this from a full checkout of the integrated history. The check needs Git, Python 3 and Bash.

```sh
python3 -B verification/branch-consolidation/verify.py
```

1. The [first manifest](manifest.json) records the original 22 tips, a merge that gathered the research directories and 41 formal targets, the protected configuration, and seven additional workflow routes. The checker examines the immutable merge for exact source tree IDs, edits to workflow triggers and syntax. It follows both parents so the check still works after merging into the default branch.
2. The [December 13 manifest](december-13.json) records all 24 branches existing before the final integration. The checker confirms that the [two-parent merge](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/commit/da4193102d2538d885bac90d2b6ecd2aadf91a86) contains every tip. The six entries from the public comparison pilot match their expanded counterparts. The integrated checker and workflow keep the larger set of inputs. The merge preserves the first parent's tree.
3. The checker inventories paths at those 24 tips. The only paths absent at the merge are 13 retired workflows. All 15 distinct versions have exact Git blob matches in [revision snapshots](../formal-target-integration/revision-snapshots/) or [retired branch snapshots](../formal-target-integration/retired-branch-snapshots/). They remain inactive.

To inspect a historical version, copy its commit ID from the relevant manifest. Use `git show COMMIT:path/to/file` for a file, or `git archive --format=zip --output=checkpoint.zip COMMIT` for the tree. A file still present under its original path can have later changes. The pinned commit gives the exact older version.

These checks establish preservation. For mathematical evidence, see the [proof inventory and replay instructions](../cylinder-channels/comparison/README.md).
