# Independent graph check

31 December 2026 · Eight audits passed, plus a separate check of G_origin.

[Check.py](Check.py) traverses the four frozen, compressed graphs directly. [Checks.log](Checks.log) records the pins and results. The script compares source, receipt and module hashes against the loaded manifests. It verifies all references are in range, recomputes the reachable sets and the strongly connected components, and checks every reported required path as an ordered list of actual edges.

| Target | Dependencies excluding target | Cyclic components |
|---|---:|---:|
| weighted_interval | 59,120 | 1,009 |
| perturbed_interval | 59,127 | 1,009 |
| outside | 47,306 | 935 |
| G_coherent | 59,102 | 1,009 |
| two_circles | 59,189 | 1,010 |
| observed_root | 59,190 | 1,010 |
| exact_blend | 17,273 | 581 |
| relative_error_small | 20,460 | 649 |
| G_origin, additional traversal | 40,787 | 871 |

All eight counts match the engine. All 21 required path checks passed. The 12 forbidden names were absent from each captured graph. The only reachable axioms in all nine traversals are propext, Classical.choice and Quot.sound. Every cyclic component contains exclusively inductives and constructors. No theorem or ordinary definition lies on a cycle. The noise audit's brief output clipped one incoming edge of E31.CircleMean.series. The two reachable parents are mean_G and observed_mean. The full traversal is complete.

**Scope.** The tag circle-origin audits G_coherent, which applies G_step to compare patches. The separate [G_origin](../mean/DiskSeries31.lean) closure reaches data and Reference.entireCorrection. The [two_circles](../mean/Cumulative31.lean) closure reaches G and data and does not depend on G_coherent or G_origin. Taken together, these results supply the mean calculation, agreement on overlaps and the identification of the germ. The weighted criterion includes the lower radius and excludes the upper. The circle means require strict exclusion of boundary poles. The formal observed_root hypothesis is absolute summability weighted at the outer radius. The weighted square-summability criterion is separate. The blend bound retains its smallness hypothesis.

This checks the recorded graph relative to the captured environment. It does not independently regenerate the graph, certify the transitive imports or replay Lean. No build or engine changes were made.

Run from ERH-Local with standard Python and assertions enabled.

~~~powershell
& 'work/orb-integrated30/review/maintest/Scripts/python.exe' -B 'work/ellipse-research31/review-session/growing/graph-check/Check.py'
~~~

Signed · Codex, independent graph reviewer
