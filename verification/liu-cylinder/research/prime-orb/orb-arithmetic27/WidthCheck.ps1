param([switch]$Kernel, [switch]$Rebuild)
$ErrorActionPreference = 'Stop'
# Use the shared compiler and its one-job guard in Build.ps1. Always visit
# dependencies first. Lean reads private objects only from the .obj folder.
& "$HOME/ERH-Local/L37/Check-SharedLean.ps1"
$py="$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe"
& $py -X utf8 -B "$PSScriptRoot/ClassicBuild.py"
if($LASTEXITCODE -ne 0){throw 'Isolated arithmetic imports failed'}
$nodes = @{}
$done = @{}
$stack = @{}
$ordered = [System.Collections.Generic.List[string]]::new()
$sources = Get-ChildItem -LiteralPath $PSScriptRoot -File -Filter '*.lean' |
    Where-Object { $_.BaseName -match '^(Orb|Arc|Ray|Rate|Multi|Layer|Conj|Width|Sector|Wing|Channel|Horizon|Single|Span|Tower|Envelope|Residual)' }
foreach ($item in $sources) {
    $nodes[$item.BaseName] = @((Get-Content -LiteralPath $item.FullName) |
        ForEach-Object { if ($_ -match '^import ((?:Orb|Arc|Ray|Rate|Multi|Layer|Conj|Width|Sector|Wing|Channel|Horizon|Single|Span|Tower|Envelope|Residual)\w+)\s*$') { $Matches[1] } })
}
function Add-OrbDependency {
    param([string]$Unit)
    if ($done[$Unit]) { return }
    if ($stack[$Unit]) { throw "Cyclic import at $Unit" }
    $stack[$Unit] = $true
    foreach ($dep in $nodes[$Unit]) {
        if ($nodes.ContainsKey($dep)) { Add-OrbDependency $dep }
        elseif (!$dep.StartsWith('Orbit')) { throw "Missing local dependency $dep" }
    }
    $done[$Unit] = $true
    $stack[$Unit] = $false
    $ordered.Add($Unit)
}
foreach ($node in ($nodes.Keys | Sort-Object)) { Add-OrbDependency $node }
foreach ($unit in $ordered) {
    & "$PSScriptRoot/Build.ps1" -Module $unit -Force:$Rebuild
}
Write-Output "Source checks following 45 qualitative imports complete for $($ordered.Count) modules."
if ($Kernel) {
    # The replay reads compiled modules at evaluation time. Always rerun it.
    & "$PSScriptRoot/Build.ps1" -Module ReplayWidth -Force
}
