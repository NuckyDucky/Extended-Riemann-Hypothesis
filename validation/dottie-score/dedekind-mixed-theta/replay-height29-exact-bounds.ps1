#Requires -Version 7.4
[CmdletBinding()]
param(
    [Parameter(Mandatory)] [string] $Lean,
    [Parameter(Mandatory)] [string] $OutputDirectory,
    [string[]] $Imports = @(),
    [switch] $CircleSamples,
    [switch] $FactorQuadrature,
    [switch] $CenteredTaylor,
    [switch] $IntegerCoefficients,
    [switch] $RefinedHeight58,
    [switch] $RefinedHeight58Kernel,
    [switch] $ScaledTaylor,
    [switch] $ExactPanelTaylor,
    [switch] $Height100Kernel,
    [switch] $Height100Strip,
    [string] $Python = 'python'
)

$ErrorActionPreference = 'Stop'
if ($RefinedHeight58Kernel) { $RefinedHeight58 = $true }
$leanExe = (Resolve-Path -LiteralPath $Lean).Path
$version = & $leanExe --version
if ($LASTEXITCODE -ne 0 -or $version -notmatch '470d5ce1400764999581fd26d5d72b00d990b0f4') {
    throw 'Use the pinned Lean 4.35.0-rc3 toolchain.'
}

$output = (New-Item -ItemType Directory -Force -Path $OutputDirectory).FullName
$importPaths = foreach ($item in $Imports) { (Resolve-Path -LiteralPath $item).Path }
$oldLeanPath = $env:LEAN_PATH
$oldThreads = $env:LEAN_NUM_THREADS
$modules = [ordered]@{}
if ($FactorQuadrature) { $modules.Add('Discriminant23ThetaEnvelope', 8) }
if ($CircleSamples) {
    $modules.Add('DottieClassMellinBounds', 6)
    $modules.Add('Discriminant23DottieDisk', 6)
    $modules.Add('DedekindDiscriminant23DottieReading', 16)
    $modules.Add('DedekindWideOuterDottie', 2)
}
if ((!$FactorQuadrature -and !$CenteredTaylor -and !$IntegerCoefficients -and !$RefinedHeight58 -and
    !$ScaledTaylor -and !$ExactPanelTaylor -and !$Height100Kernel -and !$Height100Strip) -or $CircleSamples) {
    $base = [ordered]@{
        DedekindDiscriminant23Height29Polynomials = 2
        DottieGaussianPolynomial = 6
        DedekindDiscriminant23Height29ExactBounds = 7
    }
    foreach ($module in $base.Keys) { $modules.Add($module, $base[$module]) }
}
if ($CircleSamples) {
    $modules.Add('DedekindDiscriminant23Height29FourierError', 3)
    $modules.Add('DedekindDiscriminant23Height29CircleCertificate', 7)
    $modules.Add('ContourGaussianDFT', 5)
    $modules.Add('ContourRoot128', 3)
    $modules.Add('DedekindDiscriminant23Height29Samples', 1)
    foreach ($block in 0..22) { $modules.Add(('Height29DFTSum.Block{0:D2}' -f $block), 1) }
    $modules.Add('DedekindDiscriminant23Height29DFT', 2)
}
if ($FactorQuadrature) {
    $modules.Add('ComplexMellinFoldEstimates', 4)
    $modules.Add('RationalPanelQuadrature', 4)
    $modules.Add('Gauss24PanelTable', 4)
    $modules.Add('Discriminant23ClassMellinTruncation', 3)
    $modules.Add('Discriminant23ClassMellinGauss', 4)
    $modules.Add('DedekindDiscriminant23Height29FactorEnclosures', 1)
    $modules.Add('DedekindDiscriminant23Height29QuadratureCertificate', 4)
}
if ($CenteredTaylor) {
    if (!$FactorQuadrature) {
        $modules.Add('Discriminant23ClassMellinGauss', 4)
        $modules.Add('DedekindDiscriminant23Height29FactorEnclosures', 1)
        $modules.Add('DedekindDiscriminant23Height29QuadratureCertificate', 4)
    }
    $modules.Add('CenteredExponentialSum', 2)
    $modules.Add('Discriminant23ClassMellinCentered', 1)
    $modules.Add('GaussianRationalPolynomial', 3)
    $modules.Add('DedekindDiscriminant23Height29TaylorData', 3)
    $modules.Add('DedekindDiscriminant23Height29TaylorTransfer', 2)
    foreach ($block in 0..15) { $modules.Add(('Height29TaylorBatch.Block{0:D2}' -f $block), 1) }
    $modules.Add('DedekindDiscriminant23Height29TaylorArithmetic', 1)
    $modules.Add('DedekindDiscriminant23Height29TaylorCertificate', 1)
}

$integerShared = [ordered]@{
    ComplexExponentialDyadic = 2
    GaussianFixedPointExponential = 3
    GaussianFixedPointSquaring = 3
    GaussianFixedPointProducts = 1
    GaussianFixedPointHorner = 1
    GaussianFixedPointFast = 3
    Discriminant23ThetaScaleDyadic = 1
    Discriminant23GaussExponentials = 2
    Discriminant23GaussHeat = 2
    Discriminant23GaussTheta = 2
    Discriminant23GaussMoments = 2
    Discriminant23GaussCoefficientData = 0
    Discriminant23GaussArithmetic = 2
}
if ($IntegerCoefficients) {
    if (!$CenteredTaylor) {
        $modules.Add('Discriminant23ClassMellinCentered', 1)
        $modules.Add('DedekindDiscriminant23Height29TaylorData', 3)
    }
    foreach ($module in $integerShared.Keys) { $modules.Add($module, $integerShared[$module]) }
    $modules.Add('Discriminant23GaussCoefficientError', 1)
    $modules.Add('Discriminant23GaussIntegerComparison', 1)
    $modules.Add('Discriminant23Height29IntegerTransfer', 1)
    foreach ($block in 0..7) { $modules.Add(('Height29IntegerTrace.Data{0:D2}' -f $block), 0) }
    $modules.Add('Height29IntegerTrace.Seeds', 0)
    $modules.Add('Height29IntegerTrace.Table', 0)
    $modules.Add('Height29IntegerTrace.SeedsChecked', 2)
    foreach ($block in 0..7) { $modules.Add(('Height29IntegerTrace.Check{0:D2}' -f $block), 1) }
    $modules.Add('Height29IntegerTrace.TraceChecked', 1)
    foreach ($block in 0..8) { $modules.Add(('Height29IntegerTrace.Coefficients{0:D2}' -f $block), 1) }
    $modules.Add('Height29IntegerTrace.CoefficientsChecked', 1)
    $modules.Add('DedekindDiscriminant23Height29KernelCertificate', 1)
}

if ($RefinedHeight58) {
    $refinedPrerequisites = [ordered]@{
        Discriminant23ClassMellinGauss = 4
        CenteredExponentialSum = 2
        Discriminant23ClassMellinCentered = 1
    }
    foreach ($module in $refinedPrerequisites.Keys) {
        if (!$modules.Contains($module)) { $modules.Add($module, $refinedPrerequisites[$module]) }
    }
    $refined = [ordered]@{
        RationalPanelIntegerWitness = 3
        Gauss24RefinedTable = 4
        RationalFoldedMellinTaylor = 4
        Discriminant23ClassMellinScaledCentered = 5
        Discriminant23ClassMellinRefined = 3
        Discriminant23ClassMellinRefinedTaylor = 3
        GaussianPolynomialDiskWitness = 3
        Height58RefinedDiskData = 0
        Height58RefinedDiskChecks = 4
        DedekindDiscriminant23Height58RefinedDisk = 1
    }
    foreach ($module in $refined.Keys) { $modules.Add($module, $refined[$module]) }
}

if ($RefinedHeight58Kernel) {
    if (!$modules.Contains('GaussianRationalPolynomial')) {
        $modules.Add('GaussianRationalPolynomial', 3)
    }
    foreach ($module in $integerShared.Keys) {
        if (!$modules.Contains($module)) { $modules.Add($module, $integerShared[$module]) }
    }
    $height58 = [ordered]@{
        Discriminant23ThetaScaleFine = 2
        Discriminant23RefinedExponentials = 3
        Discriminant23RefinedHeat = 3
        Discriminant23RefinedTheta = 2
        Discriminant23RefinedCoefficientData = 2
        Discriminant23RefinedCoefficientError = 1
        'Height58IntegerTrace.Arithmetic' = 0
        'Height58IntegerTrace.Seeds' = 0
    }
    foreach ($module in $height58.Keys) { $modules.Add($module, $height58[$module]) }
    foreach ($part in 0..3) { $modules.Add(('Height58IntegerTrace.Panels{0:D2}' -f $part), 0) }
    $modules.Add('Height58IntegerTrace.Table', 0)
    $modules.Add('Height58IntegerTrace.StaticChecks', 3)
    foreach ($part in 0..3) { $modules.Add(('Height58IntegerTrace.Check{0:D2}' -f $part), 16) }
    $modules.Add('Height58IntegerTrace.ArchiveChecked', 2)
    $modules.Add('Discriminant23RefinedIntegerComparison', 1)
    $modules.Add('DedekindDiscriminant23Height58KernelCertificate', 2)
}

if ($ScaledTaylor) {
    $modules.Add('Gauss24RefinedFineMoments', 1)
    $modules.Add('RationalFoldedMellinQuadratureBound', 1)
    $modules.Add('RationalFoldedIntegerCoefficients', 3)
    $modules.Add('Discriminant23RefinedCoefficientCompatibility', 2)
    $modules.Add('Discriminant23ClassMellinHeight101', 3)
}

if ($ExactPanelTaylor -or $Height100Kernel -or $Height100Strip) {
    if (!$modules.Contains('CenteredExponentialSum')) { $modules.Add('CenteredExponentialSum', 2) }
    if (!$modules.Contains('RationalFoldedMellinTaylor')) { $modules.Add('RationalFoldedMellinTaylor', 4) }
    $modules.Add('Chebyshev96ExactPanel', 5)
    $modules.Add('RationalPanelPowerMoments', 2)
    $modules.Add('Discriminant23ClassMellinExactPanel', 5)
}
if ($ExactPanelTaylor) {
    $modules.Add('Discriminant23ExactPanelPrecision', 1)
}

$generatedModules = @()
$witnessRoot = $null
if ($Height100Kernel) {
    if (!$modules.Contains('Discriminant23ThetaScaleFine')) {
        $modules.Add('Discriminant23ThetaScaleFine', 2)
    }
    $height100 = [ordered]@{
        RationalFoldedSplitCoefficients = 2
        Discriminant23ThetaScale320 = 2
        Discriminant23Height100Exponentials = 4
        Discriminant23Height100Heat = 2
        Discriminant23Height100Theta = 3
        Discriminant23Height100CoefficientError = 3
        Height100ExactDiskData = 0
        Height100ExactDiskChecks = 8
        DedekindDiscriminant23Height100ExactDisk = 2
        'Height100IntegerTrace.Arithmetic' = 2
    }
    foreach ($module in $height100.Keys) { $modules.Add($module, $height100[$module]) }
    $generatedModules = @('Height100IntegerTrace.Seeds') +
        @(0..7 | ForEach-Object { 'Height100IntegerTrace.Panels{0:D2}' -f $_ })
    foreach ($module in $generatedModules) { $modules.Add($module, 0) }
    $modules.Add('Height100IntegerTrace.Table', 0)
    $modules.Add('Height100IntegerTrace.StaticChecks', 3)
    foreach ($part in 0..7) { $modules.Add(('Height100IntegerTrace.Check{0:D2}' -f $part), 8) }
    $modules.Add('Height100IntegerTrace.ArchiveChecked', 2)
    $modules.Add('Discriminant23Height100IntegerComparison', 1)
    $modules.Add('DedekindDiscriminant23Height100KernelCertificate', 2)
    $witnessRoot = Join-Path $output 'height100-witness'
    & $Python -B (Join-Path $PSScriptRoot 'generate-height100-integer-trace.py') --emit (Join-Path $witnessRoot 'Height100IntegerTrace')
    if ($LASTEXITCODE -ne 0) { throw 'Height-100 witness generation failed.' }
}

if ($Height100Strip) {
    if (!$Height100Kernel) {
        $modules.Add('Height100ExactDiskChecks', 8)
        $modules.Add('DedekindDiscriminant23Height100ExactDisk', 2)
        $modules.Add('DedekindDiscriminant23Height100KernelCertificate', 2)
    }
    $modules.Add('DedekindDiscriminant23Height100StripBand', 1)
}

try {
    $env:LEAN_PATH = ((@($output) + @($importPaths) + @($oldLeanPath)) | Where-Object { $_ }) -join [IO.Path]::PathSeparator
    $env:LEAN_NUM_THREADS = '1'
    $version
    foreach ($module in $modules.Keys) {
        $modulePath = $module.Replace('.', '/')
        $sourceRoot = if ($module -in $generatedModules) { $witnessRoot } else { $PSScriptRoot }
        $source = Join-Path $sourceRoot "$modulePath.lean"
        $object = Join-Path $output "$modulePath.olean"
        $null = New-Item -ItemType Directory -Force -Path (Split-Path -Parent $object)
        $blob = & git hash-object --no-filters -- $source
        if ($LASTEXITCODE -ne 0) { throw "Could not hash $module." }
        "Super Zeta source $module $blob"
        $result = & $leanExe '-j1' '-s32768' '-M5000' '-DwarningAsError=true' "--root=$sourceRoot" '-o' $object $source 2>&1
        $status = $LASTEXITCODE
        $result
        "$module exit=$status"
        if ($status -ne 0) { throw "$module failed." }
        $reports = [regex]::Matches(($result -join "`n"), 'depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms')
        if ($reports.Count -ne $modules[$module]) { throw "Missing axiom reports for $module." }
        foreach ($report in $reports) {
            if (!$report.Groups[1].Success) { continue }
            $axioms = $report.Groups[1].Value -split ',\s*' | ForEach-Object { $_.Trim() }
            if ($axioms | Where-Object { $_ -notin @('propext', 'Classical.choice', 'Quot.sound') }) {
                throw "Unexpected axiom in $module."
            }
        }
    }
}
finally {
    $env:LEAN_PATH = $oldLeanPath
    $env:LEAN_NUM_THREADS = $oldThreads
}
