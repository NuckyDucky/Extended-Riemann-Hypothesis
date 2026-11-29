#Requires -Version 7.4
[CmdletBinding()]
param(
    [Parameter(Mandatory)][string] $LeanBin,
    [Parameter(Mandatory)][string[]] $ImportPaths,
    [Parameter(Mandatory)][string] $LandauSource,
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

$landau = (Resolve-Path -LiteralPath $LandauSource).Path
$landauRevision = & git -C $landau rev-parse HEAD
if ($LASTEXITCODE -ne 0 -or $landauRevision -ne 'ba2a065656ec7c638baa601994de3e0245ff6665') {
    throw 'Use the pinned Deicyde/riemann-hypothesis checkout and pass its src directory.'
}
$prefix = 'Development/AutomorphicArithmetic/DedekindLFunctions'
& git -C $landau diff --quiet HEAD -- $prefix
if ($LASTEXITCODE -ne 0) { throw 'Use the unchanged Landau sources at the pinned revision.' }

$imports = foreach ($path in $ImportPaths) {
    $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($path)
}
$output = (New-Item -ItemType Directory -Force -Path $OutputFolder).FullName
$oldLeanPath = $env:LEAN_PATH
$oldThreads = $env:LEAN_NUM_THREADS

function Invoke-LeanModule([string] $SourceRoot, [string] $Module, [int] $AuditCount) {
    $source = Join-Path $SourceRoot "$Module.lean"
    $object = Join-Path $output "$Module.olean"
    $null = New-Item -ItemType Directory -Force -Path (Split-Path $object -Parent)
    $warningFlag = if ($AuditCount -gt 0) { '-DwarningAsError=true' } else { '-DwarningAsError=false' }
    "$Module.lean SHA-256 $((Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash)"
    $result = & $lean -j1 -s32768 -M5000 $warningFlag "--root=$SourceRoot" -o $object $source 2>&1
    $status = $LASTEXITCODE
    $result | Tee-Object -FilePath (Join-Path $output "$Module.log")
    if ($status -ne 0) { throw "$Module failed with exit code $status." }
    if ($AuditCount -gt 0) {
        $reports = [regex]::Matches(($result -join "`n"), 'depends on axioms: \[([^\]]*)\]')
        if ($reports.Count -ne $AuditCount) { throw "Wrong number of axiom reports for $Module." }
        foreach ($report in $reports) {
            $axioms = $report.Groups[1].Value -split ',' | ForEach-Object { $_.Trim() }
            if ($axioms.Count -ne 3 -or
                @('propext', 'Classical.choice', 'Quot.sound').Where({ $_ -notin $axioms }).Count -ne 0) {
                throw "Unexpected axioms in $Module."
            }
        }
    }
    "$Module exit=$status"
}

$version
"Landau source revision $landauRevision"
try {
    $env:LEAN_PATH = (@($output) + $imports) -join [IO.Path]::PathSeparator
    $env:LEAN_NUM_THREADS = '1'
    $localModules = [ordered]@{
        DedekindDiscriminant23EulerProduct = 6
        DedekindDiscriminant23CompletedProduct = 5
        Discriminant23PaintedFrobenius = 12
        EulerFactorLogDerivative = 2
        Discriminant23RamifiedPrime = 11
        Discriminant23RationalLogRegroup = 17
        Discriminant23ClassLogDerivative = 6
        DyadicLogResidue = 5
        DyadicLogMellin = 4
    }
    foreach ($module in $localModules.Keys) {
        Invoke-LeanModule $PSScriptRoot $module $localModules[$module]
    }

    Invoke-LeanModule $landau "$prefix/CharFamily" 0
    Invoke-LeanModule $landau "$prefix/LandauZeroFreeCriterion" 0
    Invoke-LeanModule $PSScriptRoot 'DyadicPoleData' 1
    Invoke-LeanModule $PSScriptRoot 'Discriminant23PrimeMellin' 3
    $landauModules = @(
        'LandauCauchy', 'LandauPoleAsym', 'kernelIntegral', 'landauTails', 'LandauKernelMax',
        'landauWindowIneq', 'LandauPoleReLe', 'IteratedDerivLaplace', 'LandauCoeff', 'LandauFinite',
        'LandauNearest', 'LandauDichotomy', 'LandauGrowthContra', 'landauWindow'
    )
    foreach ($module in $landauModules) {
        Invoke-LeanModule $landau "$prefix/LandauTheorems/$module" 0
    }
    Invoke-LeanModule $PSScriptRoot 'Discriminant23PrimeWindow' 2
} finally {
    $env:LEAN_PATH = $oldLeanPath
    $env:LEAN_NUM_THREADS = $oldThreads
}
