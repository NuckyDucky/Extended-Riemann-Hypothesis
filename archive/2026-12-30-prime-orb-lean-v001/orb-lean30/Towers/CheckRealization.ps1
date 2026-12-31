param([Parameter(Mandatory)][int]$Run)
$ErrorActionPreference = 'Stop'
$files = @('Joint.lean','Inversion.lean','FoldSeries.lean','Realize.lean.txt','Ode.lean.txt','Unique.lean.txt','Analytic.lean','Taylor.lean.txt','Jets.lean.txt','Clock.lean.txt','AnalyticOrdinary.lean.txt','Pair.lean.txt','Beta.lean.txt','Conclusion.lean.txt','Alignment.lean.txt')
$chunks = foreach ($name in $files) { Get-Content -LiteralPath (Join-Path $PSScriptRoot $name) -Raw }
$lines = $chunks -split '\r?\n'
$imports = $lines | Where-Object { $_ -match '^import ' } | Select-Object -Unique
$out = Join-Path $PSScriptRoot 'Realization.lean'
$log = Join-Path $PSScriptRoot "realization$Run.log"
if (Test-Path $out) { throw "Checked source frozen at $out" }
if (Test-Path $log) { throw "Existing log $log" }
@($imports)+@($lines | Where-Object { $_ -notmatch '^import ' }) | Set-Content -LiteralPath $out -Encoding utf8
$hash = (Get-FileHash $out).Hash
try {
  & "$HOME/ERH-Local/L37/Check-SharedLean.ps1" -Source $out *> $log
} catch { $_ | Out-String | Add-Content $log }
"sha256=$hash" | Add-Content $log
"exit=$LASTEXITCODE" | Add-Content $log
Get-Content $log -Tail 55

