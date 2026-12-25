# Lean 4.37 objects built for the discharge

These 62 modules had no Lean 4.37 object. Each was compiled once with
`lean -j1 -M4600 --tstack=65536 -DmaxHeartbeats=3600000 -o <module>.olean <module>.lean`
through the shared gate (`gate19.py shared`), into a private folder. The search path was that folder, then
`day19/unified20/lib`, then the pinned shared packages. OpenAI objects from `port-source/work` and `unified20` were
copied, not linked, into the private folder, because Lean resolves `OAI.*` under one root. No Lake, no cache, and no shared file was written.

`closure.py` computes the missing set, `build.py` builds it, and `compile_local.py` compiles this folder's own files.

**Patches.** 8 OpenAI files needed changes for Lean 4.37 and current Mathlib. Every patch is a local proof repair; no statement changed:
- `AlgEquiv` construction: Mathlib replaced the `commutes'` field with `map_smul'`, so we use `AlgEquiv.ofCommutes` (the idiom of the existing 798-module port). Files: `Relative`, `FrobExpansion`.
- `Ideal.absNorm I` is no longer definitionally `Nat.card (R ⧸ I)`, so we rewrite through `Ideal.absNorm_apply` and `Submodule.cardQuot_apply`. Files: `Place.Unramified`, `Local.FiniteLevel`.
- `Padic.valuation_natCast` now returns `multiplicity`, so we use `Nat.padicValNat_def`. We also replace one deprecated lemma with the replacement Mathlib's warning names, and add the import. Files: `Place.Log`, `CFT.Existence`.
- The definition of `TensorProduct.prodRight` moved, so we add `import Mathlib.LinearAlgebra.TensorProduct.Prod`. File: `SUnitDirichlet`.
- `{x | P x ∧ x ∈ S}` is no longer unified with `{x | P x} ∩ S`. The proofs now use pointwise subsets and `Set.ext`; `Scale.ratio` is unchanged. File: `Frobenius.Density`.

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
| `OAI.NumberTheory.Transcendence.Arith.Arch` | OpenAI upstream 0a7d702 (unmodified) | `4d102db786782fcf` | `e9237be1a7b088b0` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.Spec` | OpenAI upstream 0a7d702 (unmodified) | `194ec87c5b50fa34` | `b0e6f60fee9aa590` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.SpecNorm` | OpenAI upstream 0a7d702 (unmodified) | `de641f398b88892f` | `9d9f6546ec5b85aa` |
| `OAI.NumberTheory.Transcendence.Arith.Relative` | OpenAI upstream 0a7d702, **patched** (`patch-diffs/OAI.NumberTheory.Transcendence.Arith.Relative.diff`) | `58e0b9a7fae3b9e1` | `96a219fc1be87cd1` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.Field` | OpenAI upstream 0a7d702 (unmodified) | `fb87785773001941` | `1e9b152ce7dd3477` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.SpecUpper` | OpenAI upstream 0a7d702 (unmodified) | `6bd0fb7939e9e1ae` | `0eab830c57996a26` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.FrobMatch` | OpenAI upstream 0a7d702 (unmodified) | `cf11a53e299b60cb` | `1b4daff71c86ede7` |
| `OAI.NumberTheory.Transcendence.Arith.Adele.Global` | OpenAI upstream 0a7d702 (unmodified) | `db04ad863f1a15af` | `0dacc7a676e7a1bf` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.HeckeNorm` | OpenAI upstream 0a7d702 (unmodified) | `251f753b425360a2` | `2e9756ecb152d0b3` |
| `OAI.NumberTheory.Transcendence.Arith.GalLift` | OpenAI upstream 0a7d702 (unmodified) | `726f80713af79455` | `9ca389dc6d580aa8` |
| `OAI.NumberTheory.Transcendence.Arith.Local.GalLift` | OpenAI upstream 0a7d702 (unmodified) | `7a5fe6bf55a0ed83` | `21bc48295faa44c6` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.BaseChange` | OpenAI upstream 0a7d702 (unmodified) | `50a860d2998043b7` | `f25924f54fdcfc70` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.NormCharacter` | OpenAI upstream 0a7d702 (unmodified) | `ac2fb7d9917cb5fe` | `8da48c6cdd4744ed` |
| `OAI.NumberTheory.Transcendence.Arith.ArchCyc` | OpenAI upstream 0a7d702 (unmodified) | `5572d5b7182af92b` | `a1b20a278361d335` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.Twisting` | OpenAI upstream 0a7d702 (unmodified) | `7b60e70eb247748c` | `814799bb1f15b56d` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.CharPowers` | OpenAI upstream 0a7d702 (unmodified) | `9eff46a33e6935ab` | `03344a2652a63f60` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.Descent` | OpenAI upstream 0a7d702 (unmodified) | `d0f1f5c3092af6e3` | `4dd8385b4abb9552` |
| `OAI.NumberTheory.Transcendence.Arith.Local.Pointed` | OpenAI upstream 0a7d702 (unmodified) | `d6357ef62caa385c` | `3aebec6f07cdac49` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.GalLocal` | OpenAI upstream 0a7d702 (unmodified) | `0e5c17f41f8dd628` | `defde5050630ffba` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.FieldLocal` | OpenAI upstream 0a7d702 (unmodified) | `20c3de4ce96eb61e` | `737456cb22e7402d` |
| `OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob` | OpenAI upstream 0a7d702 (unmodified) | `de27525981aedb7c` | `d7e050b4e7b43339` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity` | OpenAI upstream 0a7d702 (unmodified) | `7bf2ed5b84222337` | `2d44b95874c70d71` |
| `OAI.NumberTheory.Transcendence.Arith.SUnitDirichlet` | OpenAI upstream 0a7d702, **patched** (`patch-diffs/OAI.NumberTheory.Transcendence.Arith.SUnitDirichlet.diff`) | `d06641529f7e7203` | `f10bb3c7f42a9853` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.Kummer` | OpenAI upstream 0a7d702 (unmodified) | `d902454bbdacb69a` | `2db99bdf9f951666` |
| `OAI.NumberTheory.Transcendence.Arith.Herbrand` | OpenAI upstream 0a7d702 (unmodified) | `9220f05c667e0e01` | `f7e36110a7d6c72c` |
| `OAI.NumberTheory.Transcendence.Arith.Place.Unramified` | OpenAI upstream 0a7d702, **patched** (`patch-diffs/OAI.NumberTheory.Transcendence.Arith.Place.Unramified.diff`) | `ea28a8451f8bf32f` | `9646eace021c9dc8` |
| `OAI.NumberTheory.Transcendence.Arith.Place.Log` | OpenAI upstream 0a7d702, **patched** (`patch-diffs/OAI.NumberTheory.Transcendence.Arith.Place.Log.diff`) | `d13082ff85fef15e` | `d54a4bc6c63db283` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.LocalIndex` | OpenAI upstream 0a7d702 (unmodified) | `004b9c0fa6392fc6` | `8fb3133e9598d299` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.Lower` | OpenAI upstream 0a7d702 (unmodified) | `67808fdba9a134f2` | `3379561d55abbe98` |
| `OAI.NumberTheory.Transcendence.Arith.CFT.Existence` | OpenAI upstream 0a7d702, **patched** (`patch-diffs/OAI.NumberTheory.Transcendence.Arith.CFT.Existence.diff`) | `fa24adc2c06e5ee6` | `0690a9b3e2e57615` |
| `OAI.NumberTheory.Transcendence.Arith.Cyclo.Rat` | OpenAI upstream 0a7d702 (unmodified) | `6af03eef676187d6` | `1fea7b7744e1dc46` |
| `OAI.NumberTheory.Transcendence.Arith.Cyclo.Character` | OpenAI upstream 0a7d702 (unmodified) | `533a2b3d1eb37328` | `20e2e81a191966b7` |
| `OAI.NumberTheory.Transcendence.Arith.Cyclo.Auxiliary` | OpenAI upstream 0a7d702 (unmodified) | `b16e2ce1f15feafa` | `1024db4f4db980ed` |
| `OAI.NumberTheory.Transcendence.Arith.Prime.Chebotarev` | OpenAI upstream 0a7d702 (unmodified) | `d55a2fa40224add7` | `e4e2f5c1bc0af2fe` |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory` | OpenAI upstream 0a7d702 (unmodified) | `b9b90dc0b37ddd31` | `78fab881bc720036` |
| `OAI.NumberTheory.Transcendence.Arith.Local.FiniteLevelSpec` | OpenAI upstream 0a7d702 (unmodified) | `d30cdb7d5233eae2` | `991adc0fbdcc2205` |
| `OAI.NumberTheory.Transcendence.Arith.Local.GlobalPlace` | OpenAI upstream 0a7d702 (unmodified) | `0fc675b3a395d9ba` | `26d34f998a29e460` |
| `OAI.NumberTheory.Transcendence.Arith.Local.CpEmb` | OpenAI upstream 0a7d702 (unmodified) | `df0aef4f6c2be432` | `447e3ac2640e7c78` |
| `OAI.NumberTheory.Transcendence.Arith.Local.Coverage` | OpenAI upstream 0a7d702 (unmodified) | `3cfa51029b4712ac` | `cf9954a0b484556b` |
| `OAI.NumberTheory.Transcendence.Arith.Local.FiniteLevel` | OpenAI upstream 0a7d702, **patched** (`patch-diffs/OAI.NumberTheory.Transcendence.Arith.Local.FiniteLevel.diff`) | `9fcc46f457ce1963` | `ebb10c0f76afe480` |
| `OAI.NumberTheory.Transcendence.Arith.Place.QBot` | OpenAI upstream 0a7d702 (unmodified) | `a230c807b7048798` | `0a84277f5a60163d` |
| `OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Density` | OpenAI upstream 0a7d702, **patched** (`patch-diffs/OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Density.diff`) | `8ce4429b100488d3` | `1808613d09d6edca` |
| `OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev` | OpenAI upstream 0a7d702 (unmodified) | `935aa68d7963dfd1` | `a43f76b050f3faed` |
| `OAI.NumberTheory.Transcendence.Arith.Prime.CyclicTests` | OpenAI upstream 0a7d702 (unmodified) | `e259f4d9f18c8d70` | `909e9a153f59f9f3` |
| `OAI.NumberTheory.Transcendence.Arith.Prime.CyclicDensity` | OpenAI upstream 0a7d702 (unmodified) | `6d5e61b3b42004bf` | `375908ecb05bb66c` |
| `OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev.CyclicPreimages` | OpenAI upstream 0a7d702 (unmodified) | `d8ced9569bef1e9d` | `83e8bc996cbe0f2c` |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobExpansion` | OpenAI upstream 0a7d702, **patched** (`patch-diffs/OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobExpansion.diff`) | `782cced8cd5c66a8` | `c63e5ba07d5fdcde` |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobHecke` | OpenAI upstream 0a7d702 (unmodified) | `340e5118c0d2db6b` | `d731e1aef44bcfa1` |
| `AggregateReceiver` | this folder | `3379ef142da1eaf8` | `d7211e18f7bd83d7` |
| `AggregateDischarge` | this folder | `e7b90af049adfd8c` | `dcfd764c986b0b78` |
