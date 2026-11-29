#Requires -Version 7.4
[CmdletBinding()]
param(
    [Parameter(Mandatory)][string] $LeanBin,
    [Parameter(Mandatory)][string[]] $ImportPaths,
    [Parameter(Mandatory)][string] $OutputFolder
)

$ErrorActionPreference = 'Stop'
[Console]::OutputEncoding = [Text.Encoding]::UTF8
$suffix = if ($IsWindows) { '.exe' } else { '' }
$lean = Join-Path (Resolve-Path -LiteralPath $LeanBin).Path "lean$suffix"
$version = & $lean --version
if ($LASTEXITCODE -ne 0 -or $version -notmatch '470d5ce1400764999581fd26d5d72b00d990b0f4') {
    throw 'Use the pinned Lean 4.35.0-rc3.'
}
$imports = foreach ($path in $ImportPaths) { (Resolve-Path -LiteralPath $path).Path }
foreach ($required in @('DedekindDiscriminant23RightBandCount', 'GaussianFixedPointFast')) {
    if (-not ($imports | Where-Object { Test-Path -LiteralPath (Join-Path $_ "$required.olean") })) {
        throw "ImportPaths must include the pinned replay output for $required."
    }
}
$output = (New-Item -ItemType Directory -Force -Path $OutputFolder).FullName
$modules = [ordered]@{
    Gauss23RightHeightError = 1
    Gauss23PrecisePhase = 2
    Gauss23PreciseHeight28Values = 1
    Gauss23PreciseHeight29Values = 1
    Gauss23PreciseHeight30Values = 1
    Gauss23PreciseHeight31Values = 1
    DedekindDiscriminant23ThirtyOneCount = 7
}
$oldLeanPath = $env:LEAN_PATH
$oldThreads = $env:LEAN_NUM_THREADS
$version
try {
    $env:LEAN_PATH = (@($output) + $imports) -join [IO.Path]::PathSeparator
    $env:LEAN_NUM_THREADS = '1'
    foreach ($module in $modules.Keys) {
        $source = Join-Path $PSScriptRoot "$module.lean"
        $object = Join-Path $output "$module.olean"
        $sourceHash = (Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash
        "$module.lean SHA-256 $sourceHash"
        $result = & $lean -j1 -s32768 -M5000 '-DwarningAsError=true' "--root=$PSScriptRoot" -o $object $source 2>&1
        $status = $LASTEXITCODE
        $result | Tee-Object -FilePath (Join-Path $output "$module.log")
        if ($status -ne 0) { throw "$module failed with exit code $status." }
        $reports = [regex]::Matches(($result -join "`n"), 'depends on axioms: \[([^\]]*)\]')
        if ($reports.Count -ne $modules[$module]) { throw "Missing axiom reports for $module." }
        foreach ($report in $reports) {
            $axioms = $report.Groups[1].Value -split ',' | ForEach-Object { $_.Trim() }
            if ($axioms | Where-Object { $_ -notin @('propext', 'Classical.choice', 'Quot.sound') }) {
                throw "Unexpected axiom in $module."
            }
        }
        "$module exit=$status"
    }
} finally {
    $env:LEAN_PATH = $oldLeanPath
    $env:LEAN_NUM_THREADS = $oldThreads
}
