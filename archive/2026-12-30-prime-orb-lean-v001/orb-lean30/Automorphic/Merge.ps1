# Generate a standalone integrated application without writing through an
# archived reference or assuming a compiler receipt is a live import.
$D=$PSScriptRoot
$ErrorActionPreference='Stop'
if(Test-Path "$D/AcceptedFamily.txt"){throw 'Already accepted'}
$c=Get-Content "$D/Cauchy.lean"
$m=Get-Content "$D/Mixing.lean"
$h=@('import Mathlib.MeasureTheory.Function.L2Space')+($c -match '^import ')+($m -match '^import ')|Select-Object -Unique
$body=@($h)+@('','/- First part: Cauchy.lean. -/')+($c -notmatch '^import ')+@('end','end','','/- Second part: Mixing.lean. -/','section')+($m -notmatch '^import ')+@('end','end','','noncomputable section')+(Get-Content "$D/Chain.txt")
$body|Set-Content "$D/Family.lean"
