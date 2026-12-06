# Axiom compatibility first attempt: filter-product API elaboration error

[Run 47692679118](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47692679118), source `ded28003f4c20f0d652016562fcd30d0e68729b6`, passed auditor smoke job **146218515800**. Main job **146218657992** authenticated and retained the original candidate, then fetched the pinned challenge/complex-instance cache. The candidate-dependent adapter compile exited **1** after **2.674 seconds**, without timeout.

The compiler rejected `Filter.prod (nhdsWithin x s) (pure x)` at `AxiomDifferentiabilityCompatibility.lean:26:42`: the expression resolved to `Function.prod`, expecting a dependent function where `nhdsWithin x s` has type `Filter ℂ`. This is a concrete API/elaboration error. It does not reject the original candidate proof, repeat the prior whole-root comparisons, or issue any wrapper/provider acceptance. No adapter object was produced; type/axiom audit and independent adapter replay were not reached.

The complete 13-member diagnostic artifact is copied byte for byte here. Source artifact **16004898628** has ZIP SHA-256 `919b87101ee7d33789c723a119f682908e4e09f114e0667c9ca709ab484f83d5`. Exact compiler log SHA-256: `46d1d80262a1277ab32d92028f778e09e76e290992dbb31f0fc81e8bd109507e`.

The original input was re-retained as artifact **16005951567** (609,027,145 bytes; ZIP SHA-256 `b00d5099cbe2a4b91073f6f6bf53c7cb72b6fbab249b163da85e48802141c89c`). The saved candidate and every original authentication/gate source remain unchanged. A retry requires a concrete product-API correction based on the pinned declarations; unchanged deterministic failure will not be rerun. All Lean work ran on GitHub.
