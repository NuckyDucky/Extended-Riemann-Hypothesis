param([Parameter(Mandatory)][int]$Run)
$ErrorActionPreference = 'Stop'
$files = @('Expansion.lean','Formula.lean.txt','Invariant.lean.txt','Cycles.lean.txt','Reparametrize.lean.txt','Parabolic.lean.txt','General.lean.txt','Residue.lean.txt','Reflection.lean.txt','Recover.lean.txt','Further.lean.txt','Special.lean.txt','Slices.lean.txt','Paired.lean.txt','Weights.lean.txt','Ode.lean.txt')
$chunks = foreach ($name in $files) { Get-Content -LiteralPath (Join-Path $PSScriptRoot $name) -Raw }
$lines = $chunks -split '\r?\n'
$imports = $lines | Where-Object { $_ -match '^import ' } | Select-Object -Unique
$out = Join-Path $PSScriptRoot 'More.lean'
$log = Join-Path $PSScriptRoot "more$Run.log"
if (Test-Path $log) { throw "Existing log $log" }
@($imports)+@($lines | Where-Object { $_ -notmatch '^import ' }) | Set-Content -LiteralPath $out -Encoding utf8
$hash = (Get-FileHash $out).Hash
try {
  & "$HOME/ERH-Local/L37/Check-SharedLean.ps1" -Source $out *> $log
} catch { $_ | Out-String | Add-Content $log }
"sha256=$hash" | Add-Content $log
"exit=$LASTEXITCODE" | Add-Content $log
Get-Content $log -Tail 55

