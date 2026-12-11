# Painted disk comparison Lean replay

Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` compiled `PaintedDiskComparison.lean` on Windows with warnings treated as errors. A separate `leanchecker -v PaintedDiskComparison` process exited successfully after printing `replaying PaintedDiskComparison`. It replayed the new declarations with the existing cached imports. All five printed axiom reports contain exactly `propext`, `Classical.choice`, and `Quot.sound`. [Lean source](PaintedDiskComparison.lean)

## Checked declarations

- `hasDerivAt_affineWeightedReading` proves that the derivative of \(a(1-q(w-c))F(w)\) at \(c\) is \(a(F'(c)-qF(c))\), given the derivative of \(F\).
- `hasDerivAt_affineWeightedCompletedReading` applies that identity to the actual mixed-theta completion at every center in the open critical strip.
- `ne_zero_on_closedBall_of_centered_weighted_model` uses a bound \(H\) for the center residual, \(B\) for the center model norm, \(V\) for the model variation, \(A\) for the weight variation, \(C\) for the weight norm, and \(E\) for the uniform model error. The sufficient budget is \(H+CV+AB+CE<1\).
- `ne_zero_on_closedBall_of_affine_model` fixes the variation and norm costs of the affine weight at \(A=|a|\,|q|r\) and \(C=|a|(1+|q|r)\).
- `mixedThetaContinuation_ne_zero_of_affine_model` accepts a uniform model for a scaled mixed-theta completion and gives nonvanishing of the actual Dedekind continuation on the disk in the open strip.

The numerical enclosure, center and variation bounds, and strict budget appear as hypotheses. The Arb certificate for the original spire and the field enclosures have their own replay. [Spire replay](spire_predictor.md)

## Reproduce from the repository root

```powershell
$cache = (Resolve-Path -LiteralPath '../source-388230f992d2b49255e26b648716bc497be9a781').Path
$bin = 'C:/Users/nucky/.elan/toolchains/leanprover--lean4---v4.35.0/bin'
$sourceDir = (Resolve-Path -LiteralPath 'verification/painted-disk-203').Path
$outputDir = (New-Item -ItemType Directory -Force -Path '../RESULTS/painted-disk-203-lean-comparison').FullName
$packageLibraries = Get-ChildItem -LiteralPath (Join-Path $cache '.lake/packages') -Directory |
  ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' } |
  Where-Object { Test-Path -LiteralPath $_ }
$env:LEAN_PATH = (@($outputDir, (Join-Path $cache '.lake/build/lib/lean')) + @($packageLibraries)) -join [IO.Path]::PathSeparator
$env:LEAN_NUM_THREADS = '1'
& (Join-Path $bin 'lean.exe') -j1 -M10000 --tstack=65536 -DautoImplicit=false -DwarningAsError=true `
  --root=$sourceDir -o (Join-Path $outputDir 'PaintedDiskComparison.olean') `
  (Join-Path $sourceDir 'PaintedDiskComparison.lean')
if ($LASTEXITCODE -ne 0) { throw 'PaintedDiskComparison compilation failed' }
& (Join-Path $bin 'leanchecker.exe') -v PaintedDiskComparison
if ($LASTEXITCODE -ne 0) { throw 'PaintedDiskComparison replay failed' }
```

| File | SHA-256 |
| --- | --- |
| `PaintedDiskComparison.lean` | `8da93fbdebc493157e2e973a16035f1e4758c304e3ddd48661b2a35e46a49532` |
| `PaintedDiskComparison.olean` | `ac34bd1e683f3d105e30065699f93c4bf1f795e06a5c9aaa5277481e74171b41` |
| `lean.exe` | `ec7a472d1c12a09b0c0c718f7427c2be527b3f5f07810fdbe076c2507c7a91ea` |
| `leanchecker.exe` | `9ef6baeb28d5e28897d5ed6dddd60ff81e511d97374013ece435dff38e9e0137` |
| `GaussianPolynomialDiskWitness.olean` | `7067047f5c3aec7cf9979950c301e224aa0d6621d433a3f84c1269c2eb833ecd` |
| `DedekindMixedThetaCompletedRings.olean` | `2bf66a0975970de04f6b96bcfa81c88eb905cb86191dd3861060ee76a90137b1` |
| `Mathlib/Analysis/Calculus/Deriv/Mul.olean` | `6df815dcfcc5d873310af586028dc9ebe70c4b6ff33f68791577915cf12a0efd` |
