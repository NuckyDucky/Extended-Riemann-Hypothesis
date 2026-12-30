# Read-only validation for these private checks, no Lean invocation.
param([Parameter(Mandatory)][string[]] $Logs)
$ErrorActionPreference='Stop'
$root=Join-Path $PSScriptRoot '../../lean-research-engine/.data/projects/checked'
$reports=foreach ($log in $Logs) {
    $module=$log.Split('-')[0]
    $source=(Resolve-Path (Join-Path $PSScriptRoot "$module.lean")).Path
    $hash=(Get-FileHash $source).Hash.ToLowerInvariant()
    $key=[Convert]::ToHexString([Security.Cryptography.SHA256]::HashData([Text.Encoding]::UTF8.GetBytes($source.ToLowerInvariant()))).ToLowerInvariant()
    $lib=Join-Path $root "$key/$hash"
    $receipt=(Resolve-Path (Join-Path $lib 'receipt.json')).Path
    $r=Get-Content $receipt -Raw | ConvertFrom-Json
    if ($hash -ne $r.sha256 -or $source -ne $r.source -or $r.module -ne $module) { throw "source $module" }
    foreach ($prop in $r.parts.psobject.Properties) {
        if ((Get-FileHash (Join-Path $lib $prop.Name)).Hash -ne $prop.Value) {throw "part $module"}
    }
    $lines=Get-Content (Join-Path $PSScriptRoot $log)
    if ($lines[-1] -ne 'exit=0' -or ($lines -match 'sorryAx|\berror\b|\bwarning\b')) { throw "failed $log" }
    $declarations=@((Get-Content $source) -match '^theorem ' | ForEach-Object { $_.Split(' ')[1] })
    foreach ($d in $declarations) {
        $pat="^'[^']+\.$d' depends on axioms: \[propext, Classical.choice, Quot.sound\]$"
        if (@($lines -match $pat).Count -ne 1) { throw "missing report $d in $log" }
    }
    [pscustomobject]@{source=$source; sha256=$hash; receipt=$receipt; receipt_hash=(Get-FileHash $receipt).Hash; parts=$r.parts; libraries=$r.libraries; log=$log; declarations=$declarations; count=$declarations.Count }
}
foreach ($report in $reports) {
    foreach ($lib in $report.libraries) {
        if (-not ($reports | Where-Object {(Split-Path $_.receipt) -eq $lib})) { throw "missing pinned dependency $lib" }
    }
}
$reports

