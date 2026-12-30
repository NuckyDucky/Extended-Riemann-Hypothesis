param([Parameter(Mandatory)][int]$Run)
$ErrorActionPreference = 'Stop'
$files = @('Seeds.lean','Reversion.lean','Channel.lean','Direct.lean.txt','Extension.lean.txt')
$chunks = foreach ($name in $files) { Get-Content -LiteralPath (Join-Path $PSScriptRoot $name) -Raw }
$lines = $chunks -split '\r?\n'
$imports = $lines | Where-Object { $_ -match '^import ' } | Select-Object -Unique
$out = Join-Path $PSScriptRoot 'Bridge.lean'
$log = Join-Path $PSScriptRoot "bridge$Run.log"
if (Test-Path $log) { throw "Existing log $log" }
@($imports)+@($lines | Where-Object { $_ -notmatch '^import ' }) | Set-Content -LiteralPath $out -Encoding utf8
$hash = (Get-FileHash $out).Hash
try {
  & "$HOME/ERH-Local/L37/Check-SharedLean.ps1" -Source $out *> $log
} catch { $_ | Out-String | Add-Content $log }
"sha256=$hash" | Add-Content $log
"exit=$LASTEXITCODE" | Add-Content $log
Get-Content $log -Tail 55

