# Lean 4.37 objects built for the discharge

These modules had no Lean 4.37 object. Each was compiled once with
`lean -j1 -M4600 --tstack=65536 -DmaxHeartbeats=3600000 -o <module>.olean <module>.lean`
through the shared gate (`gate19.py shared`), into a private folder. The search path was that folder, then
`day19/unified20/lib`, then the pinned shared packages; OpenAI objects from `port-source/work` and `unified20` were copied, not linked, into
the private folder, because Lean resolves `OAI.*` under one root. No Lake, no cache, no shared file written.
The OpenAI sources needed **no edits** for 4.37. `closure.py` computes the missing set; `build.py` builds it.

| Module | Source | Source SHA-256 (16) | Object SHA-256 (16) |
|---|---|---|---|
| `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Spec` | OpenAI upstream 0a7d702 (unmodified) | `89c959ea9b83ceab` | `8394cd726b1e50df` |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Smoothing` | OpenAI upstream 0a7d702 (unmodified) | `983528e5a11a7634` | `c144a5b3dc57aac4` |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Proof` | OpenAI upstream 0a7d702 (unmodified) | `e102295f8cc433f6` | `0592456e6b7a2059` |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.BandLift` | OpenAI upstream 0a7d702 (unmodified) | `bce91744a49f83e4` | `eb2c963a32d1c01c` |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Numerics` | OpenAI upstream 0a7d702 (unmodified) | `cffc72a2ad0f636a` | `d34437cc2ded06d4` |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Proof` | OpenAI upstream 0a7d702 (unmodified) | `4b988755388acd08` | `7ca263c8b0ead408` |
| `OrbitLeader` | revision-work HEAD 2ff8ef7e `verification/cylinder-channels/comparison/source/OrbitLeader.lean` | `8860da60cec0b437` | `34ffe29511e18925` |
| `OrbitSignal` | revision-work HEAD 2ff8ef7e `verification/cylinder-channels/comparison/source/OrbitSignal.lean` | `3d9f3149a6b7e512` | `6763fde2351db6da` |
| `OrbitPositive` | revision-work HEAD 2ff8ef7e `verification/cylinder-channels/comparison/source/OrbitPositive.lean` | `1bb1f304be4e78bb` | `fd8fe6597cf24688` |
| `OrbitPacking` | revision-work HEAD 2ff8ef7e `verification/cylinder-channels/comparison/source/OrbitPacking.lean` | `a43ee124f55408d5` | `58476977d2985dbb` |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Statement` | OpenAI upstream 0a7d702 (unmodified) | `5a9232a1c575502d` | `603111c5a105ba05` |
| `OrbitSpread` | revision-work HEAD 2ff8ef7e `verification/cylinder-channels/comparison/source/OrbitSpread.lean` | `903ae1e0bb08f333` | `6df0d26d2668a377` |
| `AggregateReceiver` | this folder | `3379ef142da1eaf8` | `d7211e18f7bd83d7` |
