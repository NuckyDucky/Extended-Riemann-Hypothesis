# Catalogue cross-check for the original Depth control

The seventh workflow poll supersedes the pending catalogue status in [Depth](../Depth.md). The loaded project depth-4d8bc95490 matched the source hash and returned safe_to_start_audit at revision cd271dce09407a8fc3bfb1fd666258a56090eb11b8c4f4169ea5177a69d5bdf8. Both full audits used that revision and graph 5c6accb061c0ffb06289eb3c77e0c9b5ae9c0bb0746a7661415de0a041250865. Conditional reached 89,039 dependencies and closed reached 93,567. These counts exclude the roots, agreeing exactly with the direct Lean traversal.

Both graphs are complete with zero missing, all requested dependencies present and all requested forbidden paths absent. The axiom lists contain only propext, Classical.choice, Quot.sound. Sample graph back edges concern structures and constructors such as Add and Add.mk. The checks use the working build. No clean rebuild of imports was performed.
