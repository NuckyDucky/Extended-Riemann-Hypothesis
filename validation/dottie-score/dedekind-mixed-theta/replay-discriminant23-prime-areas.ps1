#Requires -Version 7.4
[CmdletBinding()]
param(
    [Parameter(Mandatory)][string] $LeanBin,
    [Parameter(Mandatory)][string[]] $ImportPaths,
    [Parameter(Mandatory)][string] $OutputFolder,
    [switch] $GeneralDedekind,
    [switch] $FactorialCells,
    [switch] $IndexCells,
    [switch] $LiuCMTransfer,
    [switch] $CenteredSplitCells,
    [switch] $RelativeSplitCells
)

$ErrorActionPreference = 'Stop'
[Console]::OutputEncoding = [Text.Encoding]::UTF8
$suffix = if ($IsWindows) { '.exe' } else { '' }
$lean = Join-Path (Resolve-Path -LiteralPath $LeanBin).Path "lean$suffix"
$version = & $lean --version
if ($LASTEXITCODE -ne 0 -or $version -notmatch '470d5ce1400764999581fd26d5d72b00d990b0f4') {
    throw 'Use the pinned Lean 4.35.0-rc3.'
}

$imports = foreach ($path in $ImportPaths) {
    $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($path)
}
$output = (New-Item -ItemType Directory -Force -Path $OutputFolder).FullName
$modules = if ($GeneralDedekind -or $FactorialCells) {
    [ordered]@{
        DedekindRationalPrimeFibers = 2
        DedekindEulerByRationalPrime = 1
        DyadicWindowArea = 4
        DedekindRationalLogDerivative = 5
        DedekindZetaRegularization = 3
        DedekindPositivePrimeArea = 6
    }
} elseif ($IndexCells -or $LiuCMTransfer -or $CenteredSplitCells -or $RelativeSplitCells) {
    [ordered]@{}
} else {
    [ordered]@{
        Discriminant23RealFold = 2
        DyadicWindowArea = 4
        Discriminant23PrimeArea = 2
        DedekindCyclotomicRightInput = 2
        Discriminant23PrimeAreaClosure = 2
        S3CentralClassMajorant = 3
    }
}
if ($FactorialCells) {
    $modules['DyadicCellArea'] = 3
    $modules['DedekindFactorialRootCount'] = 3
    $modules['DedekindIntegralGenerator'] = 1
    $modules['DedekindPrimeAreaFinite'] = 8
}
if ($IndexCells) {
    $modules['DedekindDyadicSquarefree'] = 3
    $modules['PolynomialQuotientCount'] = 3
    $modules['DedekindFactorialLatticeIndex'] = 4
}
if ($LiuCMTransfer) {
    $modules['DedekindLiuCMTransfer'] = 3
}
if ($CenteredSplitCells) {
    $modules['DedekindGaloisSplitCells'] = 7
    $modules['DedekindCenteredPrimeArea'] = 4
}
if ($RelativeSplitCells) {
    $modules['DedekindRelativePrimeArea'] = 9
    $modules['DedekindRelativeGaloisArea'] = 5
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
        $memoryMiB = if ($module -eq 'DedekindLiuCMTransfer') {
            7000
        } elseif ($module -in @('DedekindGaloisSplitCells', 'DedekindCenteredPrimeArea',
                'DedekindRelativePrimeArea', 'DedekindRelativeGaloisArea')) {
            5500
        } else {
            5000
        }
        "$module.lean SHA-256 $((Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash)"
        $result = & $lean -j1 -s32768 "-M$memoryMiB" '-DwarningAsError=true' "--root=$PSScriptRoot" -o $object $source 2>&1
        $status = $LASTEXITCODE
        $result | Tee-Object -FilePath (Join-Path $output "$module.log")
        if ($status -ne 0) { throw "$module failed with exit code $status." }
        $reports = [regex]::Matches(($result -join "`n"), 'depends on axioms: \[([^\]]*)\]')
        if ($reports.Count -ne $modules[$module]) { throw "Wrong number of axiom reports for $module." }
        foreach ($report in $reports) {
            $axioms = $report.Groups[1].Value -split ',' | ForEach-Object { $_.Trim() }
            if ($axioms.Count -ne 3 -or
                @('propext', 'Classical.choice', 'Quot.sound').Where({ $_ -notin $axioms }).Count -ne 0) {
                throw "Unexpected axioms in $module."
            }
        }
        "$module exit=$status"
    }
} finally {
    $env:LEAN_PATH = $oldLeanPath
    $env:LEAN_NUM_THREADS = $oldThreads
}
