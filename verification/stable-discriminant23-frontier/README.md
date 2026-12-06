# Stable sextic prime-area replay

Fetch the pinned Landau sources before building the sextic area target. The fetch verifies each source against the version Lean checked. You can use a local copy of the same Git commit with the optional checkout argument.

```sh
python3 verification/stable-discriminant23-frontier/fetch_landau.py
lake build +Discriminant23PrimeAreaClosure:olean
```

The manifest records the eleven named frontier replays. The companion input manifest records the Landau and sextic proofs that supply their imports. Both use Lean 4.35.0 and Mathlib at commit 56a005855ea17e0b0958f73ec801ae140b0a1679. [Frontier receipts](manifest.json) · [Input receipts](area-inputs.json) · [Original Landau sources](https://github.com/Deicyde/riemann-hypothesis/tree/ba2a065656ec7c638baa601994de3e0245ff6665/src/Development/AutomorphicArithmetic/DedekindLFunctions)
