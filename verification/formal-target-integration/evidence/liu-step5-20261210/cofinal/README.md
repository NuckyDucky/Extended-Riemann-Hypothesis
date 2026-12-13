# Local cofinal-area applicability

`MinimalFourTwistApplicability.lean` proves that the cofinal positive-area bound for the four actual twists implies Dedekind RH for the minimal degree-24 field. Its Windows Lean 4.35.0 build, core axiom audit, and independent `ReplayOne` passed. The build also checks the Hilbert class field, class-order, original logarithmic derivative, and untwisted oscillation theorems. [Applicability source](source/MinimalFourTwistApplicability.lean) · [Build log](logs/MinimalFourTwistApplicability.build.log) · [Axiom audit](logs/MinimalFourTwistApplicability.axioms.log) · [Kernel replay](logs/MinimalFourTwistApplicability.replay.log)

`MinimalHuRightEdgeApplicability.lean` instantiates the archived Hu consumer on the same field for $7/8<\Re w<1$. The local strict invocation and axiom audit passed. The original Windows consumer's separate replay and transitive axiom audit are recorded in the supplier receipts. [Right-edge source](source/MinimalHuRightEdgeApplicability.lean) · [Native output](logs/MinimalHuRightEdgeApplicability.log) · [Archived consumer source](suppliers/HuDottieFiniteRightEdgeLegacy.lean.txt) · [Archived consumer receipt](suppliers/HuDottieFiniteRightEdgeLegacy.summary.json) · [Archived consumer audit](suppliers/HuDottieFiniteRightEdgeLegacy.declaration-audit.json)

The concrete CM character source gives the original class weight at each uniformizer and its Euler product. Liu's pinned norm-pullback source gives `coeff_alpogeDirichletBaseChange_of_not_dvd` for the rational character evaluated on the ideal norm. Their direct native imports reported missing local objects. The manifest records the exact source paths and digests, including the anticyclotomic character. [CM import probe](logs/CMHeckeOwnerProbe.log) · [Norm-pullback import probe](logs/NormPullbackOwnerProbe.log) · [Receipt and checksums](receipt.json)

## Replay on the audited Windows machine

Run from the integration checkout. The inputs are the eight-root cylinder replay's objects, its extracted supplier packet, and the pinned standard package libraries. The search path uses those directories in the order shown, after the new output directory. The native executable supplies its own sysroot. The eight-root receipt pins the package revisions and the project supplier packet.

```powershell
$repo = (Get-Location).Path
$erh = Split-Path -Parent $repo
$results = Join-Path $erh 'RESULTS'
$src = Join-Path $repo 'verification/formal-target-integration/evidence/liu-step5-20261210/cofinal/source'
$out = Join-Path $results 'cofinal-applicability-replay'
$lean = Join-Path $env:USERPROFILE '.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean.exe'
$python = Join-Path $env:APPDATA 'uv/python/cpython-3.12.11-windows-x86_64-none/python.exe'
$comp = Join-Path $results 'step5-minimal-compositum-finite-cells-20261210/isolated-windows-replay/objects'
$packet = Join-Path $results 'step5-cylinder-trajectory-20261210/supplier-packet/objects'
$packages = Join-Path $erh 'source-388230f992d2b49255e26b648716bc497be9a781/.lake/packages'
$names = 'aesop','batteries','importGraph','LeanSearchClient','mathlib','plausible','proofwidgets','Qq'
$stock = @($names | ForEach-Object { Join-Path $packages "$_/.lake/build/lib/lean" })
$env:LEAN_PATH = (@($out, $comp, $packet) + $stock) -join ';'
New-Item -ItemType Directory -Path $out -ErrorAction Stop | Out-Null

$name = 'MinimalFourTwistApplicability'
& $lean -j1 -DwarningAsError=true "--root=$src" -o "$out/Discriminant23NormTwist.olean" "$src/Discriminant23NormTwist.lean"
if ($LASTEXITCODE) { throw 'Norm-twist prerequisite failed' }
& $lean -j1 -DwarningAsError=true "--root=$src" -o "$out/$name.olean" "$src/$name.lean" 2>&1 |
  Tee-Object -FilePath "$out/$name.build.log"
if ($LASTEXITCODE) { throw 'Applicability build failed' }
& $python -X utf8 verification/ordered-mass-cylinder/verify_axioms.py "$src/$name.lean" "$out/$name.build.log"
if ($LASTEXITCODE) { throw 'Axiom audit failed' }
$env:ERH_BATCH_MODULE = $name
$env:ERH_BATCH_OLEAN = "$out/$name.olean"
& $lean -j1 -DwarningAsError=true verification/stable-prime-horn-all-ranks/ReplayOne.lean
if ($LASTEXITCODE) { throw 'Kernel replay failed' }
```

The Hu instantiation adds the archived consumer and its exact prerequisite objects. The Hu input directory includes the original large `HuTransportedCandidate.olean`; the compact evidence packet contains its digest and relies on that local copy.

```powershell
$hu = Join-Path $results 'hu-dottie-actual-20261208-111248'
$retry = Join-Path $results 'fourth-pass-retry-20261208-110017/objects'
$previous = Join-Path $results 'fourth-pass-20261208-105209/objects'
$env:LEAN_PATH = (@($comp, "$hu/objects", "$hu/hu-inputs", $retry, $previous, $packet) + $stock) -join ';'
& $lean -j1 -M10000 --tstack=65536 -DwarningAsError=true "$src/MinimalHuRightEdgeApplicability.lean" 2>&1 |
  Tee-Object -FilePath "$out/MinimalHuRightEdgeApplicability.log"
if ($LASTEXITCODE) { throw 'Right-edge check failed' }
& $python -X utf8 verification/ordered-mass-cylinder/verify_axioms.py "$src/MinimalHuRightEdgeApplicability.lean" "$out/MinimalHuRightEdgeApplicability.log"
if ($LASTEXITCODE) { throw 'Right-edge axiom audit failed' }
```

This archive expresses the scope of the local checks. The cofinal arithmetic bound remains the explicit input of the applicability theorem. The receipt lists hashes of the native material and the LF bytes stored in Git.
