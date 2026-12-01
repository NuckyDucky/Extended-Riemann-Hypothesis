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
    [switch] $RelativeSplitCells,
    [switch] $RelativeNonsplitArea,
    [switch] $RelativeRampArea,
    [switch] $RelativeTwoCutoffArea,
    [switch] $FactorialTwoCutoffIndex,
    [switch] $CubicCutoffQuotient,
    [switch] $ClassContourWindow,
    [switch] $CutoffTelescope,
    [switch] $OrderedSpectrum,
    [switch] $ThetaCoupling,
    [switch] $ShearedTheta,
    [switch] $ThetaJetDeterminant,
    [switch] $PolarizedTheta,
    [switch] $ThreeOrder,
    [switch] $WeylJetTransport,
    [switch] $SignedWeylProjection,
    [switch] $FiniteWeil,
    [switch] $ThetaRootWindow,
    [switch] $ThetaFrobenius,
    [switch] $ThetaTraceAverage,
    [switch] $ExactTraceArea,
    [switch] $SexticOppositeTrace,
    [switch] $PrimeHorn,
    [switch] $CubicEulerReadings,
    [string] $LandauSource,
    [switch] $PaintedRelativeDottie,
    [switch] $OriginalSpectralChart
)

$ErrorActionPreference = 'Stop'
if ($ExactTraceArea) { $ThetaTraceAverage = $true }
if ($ThetaTraceAverage) { $ThetaFrobenius = $true }
if ($ThetaFrobenius) { $ThetaRootWindow = $true }
[Console]::OutputEncoding = [Text.Encoding]::UTF8
$suffix = if ($IsWindows) { '.exe' } else { '' }
$lean = Join-Path (Resolve-Path -LiteralPath $LeanBin).Path "lean$suffix"
$version = & $lean --version
if ($OriginalSpectralChart) {
    if ($LASTEXITCODE -ne 0 -or $version -notmatch '819816b2e0a3bf405af45ae5c7af2491d8f5bee6') {
        throw 'Use the pinned Lean 4.33.1 for the original spectrum chart.'
    }
    if ($GeneralDedekind -or $FactorialCells -or $IndexCells -or $LiuCMTransfer -or
        $CenteredSplitCells -or $RelativeSplitCells -or $RelativeNonsplitArea -or $RelativeRampArea -or
        $RelativeTwoCutoffArea -or $FactorialTwoCutoffIndex -or $CubicCutoffQuotient -or
        $ClassContourWindow -or $CutoffTelescope -or $OrderedSpectrum -or $ThetaCoupling -or
        $ShearedTheta -or $ThetaJetDeterminant -or $PolarizedTheta -or $ThreeOrder -or $WeylJetTransport -or $SignedWeylProjection -or $FiniteWeil -or
        $ThetaRootWindow -or $SexticOppositeTrace -or $PrimeHorn -or $CubicEulerReadings -or $PaintedRelativeDottie) {
        throw 'Run the original spectrum chart and Lean 4.35.0-rc3 replays separately.'
    }
} elseif ($LASTEXITCODE -ne 0 -or $version -notmatch '470d5ce1400764999581fd26d5d72b00d990b0f4') {
    throw 'Use the pinned Lean 4.35.0-rc3.'
}

$imports = foreach ($path in $ImportPaths) {
    $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($path)
}
$output = (New-Item -ItemType Directory -Force -Path $OutputFolder).FullName
$modules = if ($OriginalSpectralChart) {
    [ordered]@{
        DottieDyadicGeometry = 4
        OriginalSpectralChartTwoSlot = 2
    }
} elseif ($GeneralDedekind -or $FactorialCells) {
    [ordered]@{
        DedekindRationalPrimeFibers = 2
        DedekindEulerByRationalPrime = 1
        DyadicWindowArea = 4
        DedekindRationalLogDerivative = 5
        DedekindZetaRegularization = 3
        DedekindPositivePrimeArea = 6
    }
} elseif ($IndexCells -or $LiuCMTransfer -or $CenteredSplitCells -or $RelativeSplitCells -or
        $RelativeNonsplitArea -or $RelativeRampArea -or $RelativeTwoCutoffArea -or
        $FactorialTwoCutoffIndex -or $CubicCutoffQuotient -or $ClassContourWindow -or
        $CutoffTelescope -or $OrderedSpectrum -or $ThetaCoupling -or $ShearedTheta -or
        $ThetaJetDeterminant -or $PolarizedTheta -or $ThreeOrder -or $WeylJetTransport -or $SignedWeylProjection -or $FiniteWeil -or
        $ThetaRootWindow -or $SexticOppositeTrace -or $PrimeHorn -or $CubicEulerReadings -or $PaintedRelativeDottie) {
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
if ($RelativeNonsplitArea) {
    $modules['DedekindRelativeNonsplitArea'] = 3
}
if ($PaintedRelativeDottie) {
    $modules['DedekindRelativePaintedDottie'] = 5
}
if ($RelativeRampArea -or $RelativeTwoCutoffArea) {
    $modules['RampLogMellin'] = 5
    $modules['RampWindowPoleData'] = 4
    $modules['DedekindRelativeRampArea'] = 6
}
if ($RelativeTwoCutoffArea) {
    $modules['TwoCutoffRamp'] = 6
    $modules['TwoCutoffMellin'] = 3
    $modules['TwoCutoffPoleData'] = 5
    $modules['TwoCutoffPrefixArea'] = 2
    $modules['DedekindRelativeTwoCutoffArea'] = 5
    $modules['DedekindRelativePrimePrefix'] = 10
    if (-not ($imports | Where-Object {
        Test-Path -LiteralPath (Join-Path $_ 'DedekindCuretonThorner.olean') -PathType Leaf
    } | Select-Object -First 1)) {
        throw 'Include the compiled right-edge replay in -ImportPaths.'
    }
}
if ($FactorialTwoCutoffIndex) {
    if (-not $RelativeTwoCutoffArea -and -not ($imports | Where-Object {
        Test-Path -LiteralPath (Join-Path $_ 'DedekindRelativeTwoCutoffArea.olean') -PathType Leaf
    } | Select-Object -First 1)) {
        throw 'Include the compiled two-cutoff area replay in -ImportPaths.'
    }
    if (-not ($imports | Where-Object {
        Test-Path -LiteralPath (Join-Path $_ 'Discriminant23RationalFrobenius.olean') -PathType Leaf
    } | Select-Object -First 1)) {
        throw 'Include the compiled discriminant-23 prime-log replay in -ImportPaths.'
    }
    $modules['DedekindRelativePrimePrefix'] = 10
    $modules['FactorialTwoCutoffIndex'] = 7
    $modules['DedekindFactorialTwoCutoff'] = 2
    $modules['DedekindFactorialCutoffArea'] = 2
    $modules['Discriminant23FactorialSplitMask'] = 3
    $modules['Discriminant23FactorialTwoCutoff'] = 5
}
if ($CubicCutoffQuotient) {
    if (-not $FactorialTwoCutoffIndex -and -not ($imports | Where-Object {
        Test-Path -LiteralPath (Join-Path $_ 'Discriminant23FactorialTwoCutoff.olean') -PathType Leaf
    } | Select-Object -First 1)) {
        throw 'Include the compiled factorial-index replay in -ImportPaths.'
    }
    $modules['PolynomialQuotientCount'] = 3
    $modules['PolynomialCutoffPrimePowers'] = 1
    $modules['Discriminant23CubicRootTrace'] = 2
    $modules['Discriminant23CubicCutoffQuotient'] = 4
    $modules['Discriminant23CubicGcd'] = 4
}
if ($ClassContourWindow) {
    if (-not $CubicCutoffQuotient -and -not ($imports | Where-Object {
        Test-Path -LiteralPath (Join-Path $_ 'Discriminant23CubicGcd.olean') -PathType Leaf
    } | Select-Object -First 1)) {
        throw 'Include the compiled cubic quotient replay in -ImportPaths.'
    }
    foreach ($dependency in @('DedekindDiscriminant23DirichletReduction', 'Discriminant23PrimeMellin')) {
        if (-not ($imports | Where-Object {
            Test-Path -LiteralPath (Join-Path $_ "$dependency.olean") -PathType Leaf
        } | Select-Object -First 1)) {
            throw "Include the compiled $dependency replay in -ImportPaths."
        }
    }
    $modules['TwoCutoffContourInversion'] = 1
    $modules['Discriminant23ContourWindow'] = 5
    $modules['Discriminant23WindowAudit'] = 10
    $modules['Discriminant23ModulusWindowBalance'] = 3
}
if ($CutoffTelescope) {
    $dependencies = @('Discriminant23PaintedFrobenius')
    if (-not $ClassContourWindow) { $dependencies += 'Discriminant23ContourWindow' }
    foreach ($dependency in $dependencies) {
        if (-not ($imports | Where-Object {
            Test-Path -LiteralPath (Join-Path $_ "$dependency.olean") -PathType Leaf
        } | Select-Object -First 1)) {
            throw "Include the compiled $dependency replay in -ImportPaths."
        }
    }
    $modules['LiuCutoffTelescope'] = 7
    $modules['Discriminant23CutoffTelescope'] = 6
    $modules['Discriminant23CutoffAudit'] = 8
}
if ($OrderedSpectrum) {
    $dependencies = @()
    if (-not $CutoffTelescope) { $dependencies += 'Discriminant23CutoffAudit' }
    if (-not $ClassContourWindow) { $dependencies += 'Discriminant23ModulusWindowBalance' }
    if (-not $PaintedRelativeDottie) { $dependencies += 'DedekindRelativePaintedDottie' }
    foreach ($dependency in $dependencies) {
        if (-not ($imports | Where-Object {
            Test-Path -LiteralPath (Join-Path $_ "$dependency.olean") -PathType Leaf
        } | Select-Object -First 1)) {
            throw "Include the compiled $dependency replay in -ImportPaths."
        }
    }
    $modules['Discriminant23OrderedResidue'] = 9
    $modules['Discriminant23OrderedSpectrum'] = 7
}
if ($ThetaCoupling) {
    if (-not $OrderedSpectrum -and -not ($imports | Where-Object {
        Test-Path -LiteralPath (Join-Path $_ 'Discriminant23OrderedResidue.olean') -PathType Leaf
    } | Select-Object -First 1)) {
        throw 'Include the compiled ordered-residue replay in -ImportPaths.'
    }
    $modules['Discriminant23CubicUnit'] = 9
    $modules['Discriminant23ThetaCoupling'] = 10
    $modules['Discriminant23ThetaCoupling193'] = 1
    $modules['Discriminant23ThetaPaint'] = 10
    $modules['Discriminant23ThetaPaintChart'] = 1
}
if ($ThetaRootWindow) {
    $modules['WeightedThetaPaint'] = 6
    $modules['PrimitiveThetaMinors'] = 7
    $modules['SexticThetaRoot'] = 10
    $modules['SexticThetaWindow'] = 4
}
if ($ThetaFrobenius) {
    $modules['SexticFrobeniusGram'] = 9
    $modules['PrimeWindowDenominator'] = 6
    $modules['SexticTracePrime'] = 4
    $modules['SexticTraceLogWindow'] = 1
}
if ($ThetaTraceAverage) {
    $modules['SexticTraceAverage'] = 5
    $modules['SexticGcdComparison'] = 5
}
if ($ExactTraceArea) {
    if (-not ($imports | Where-Object {
        Test-Path -LiteralPath (Join-Path $_ 'Discriminant23PrimeAreaClosure.olean') -PathType Leaf
    } | Select-Object -First 1)) {
        throw 'Include the base discriminant-23 prime-area replay in -ImportPaths.'
    }
    $modules['SexticExactTraceWindow'] = 7
    $modules['SexticTraceArea'] = 6
}
if ($SexticOppositeTrace) {
    if (-not $ThetaFrobenius -and -not ($imports | Where-Object {
        Test-Path -LiteralPath (Join-Path $_ 'SexticFrobeniusGram.olean') -PathType Leaf
    } | Select-Object -First 1)) {
        throw 'Include the compiled theta Frobenius replay in -ImportPaths.'
    }
    $modules['SexticOppositeTrace'] = 5
}
if ($PrimeHorn) {
    if (-not $ExactTraceArea -and -not ($imports | Where-Object {
        Test-Path -LiteralPath (Join-Path $_ 'SexticTraceArea.olean') -PathType Leaf
    } | Select-Object -First 1)) {
        throw 'Include the compiled exact trace-area replay in -ImportPaths.'
    }
    $modules['PrimeHorn'] = 9
    $modules['PrimeHornFrobenius'] = 9
    $modules['PrimeHornCoordinates'] = 11
    $modules['PrimeHornVolume'] = 8
    $modules['PrimeHornSexticVolume'] = 6
    $modules['PrimeHornWindowBounds'] = 6
    $modules['PrimeHornSexticWindow'] = 3
    $modules['PrimeHornOrderedPath'] = 6
    $modules['PrimeHornOutsideIn'] = 10
    $modules['PrimeHornCrossings'] = 7
    $modules['PrimeHornCrossingGaps'] = 9
    $modules['PrimeHornFlipData'] = 2
    $modules['PrimeHornFlip829'] = 4
}
if ($ShearedTheta) {
    if (-not $ThetaCoupling -and -not ($imports | Where-Object {
        Test-Path -LiteralPath (Join-Path $_ 'Discriminant23ThetaCoupling.olean') -PathType Leaf
    } | Select-Object -First 1)) {
        throw 'Include the compiled theta-coupling replay in -ImportPaths.'
    }
    $modules['LiuFrobeniusReturn'] = 13
    $modules['LiuThetaSectionShear'] = 11
    $modules['LiuThetaOrderedJet'] = 6
    $modules['LiuThetaShearWeights'] = 6
}
if ($ThetaJetDeterminant) {
    $modules['LiuThetaJetDeterminant'] = 9
}
if ($PolarizedTheta) {
    if (-not $ShearedTheta) {
        $modules['LiuThetaSectionShear'] = 11
    }
    $modules['Discriminant23PolarizedTheta'] = 20
}
if ($ThreeOrder -or $FiniteWeil) {
    $modules['Discriminant23ThreeOrder'] = 20
}
if ($WeylJetTransport) {
    $modules['LiuWeylJetTransport'] = 6
}
if ($SignedWeylProjection) {
    $modules['LiuSignedWeylProjection'] = 5
}
if ($FiniteWeil) {
    $modules['Discriminant23FiniteWeil'] = 8
}
if ($CubicEulerReadings) {
    $dependencies = @('Discriminant23PaintedFrobenius', 'ReturnWordCancellation')
    if (-not $ClassContourWindow) { $dependencies += 'Discriminant23ModulusWindowBalance' }
    foreach ($dependency in $dependencies) {
        if (-not ($imports | Where-Object {
            Test-Path -LiteralPath (Join-Path $_ "$dependency.olean") -PathType Leaf
        } | Select-Object -First 1)) {
            throw "Include the compiled $dependency replay in -ImportPaths."
        }
    }
    $modules['Discriminant23PrimePowerMoebius'] = 3
    $modules['Discriminant23CubicWindowPaint'] = 4
    $modules['LiuCubicEulerDeletion'] = 5
}
$oldLeanPath = $env:LEAN_PATH
$oldThreads = $env:LEAN_NUM_THREADS
$version
try {
    $env:LEAN_PATH = (@($output) + $imports) -join [IO.Path]::PathSeparator
    $env:LEAN_NUM_THREADS = '1'
    if ($RelativeRampArea -or $RelativeTwoCutoffArea) {
        if (-not $LandauSource) { throw 'Pass the pinned Deicyde src directory with -LandauSource.' }
        $landau = (Resolve-Path -LiteralPath $LandauSource).Path
        $prefix = 'Development/AutomorphicArithmetic/DedekindLFunctions'
        $revision = & git -C $landau rev-parse HEAD
        if ($LASTEXITCODE -ne 0 -or $revision -ne 'ba2a065656ec7c638baa601994de3e0245ff6665') {
            throw 'Use the Deicyde source revision recorded in the spectral-log replay.'
        }
        & git -C $landau diff --quiet HEAD -- $prefix
        if ($LASTEXITCODE -ne 0) { throw 'Use the unchanged Landau source files.' }
        "Landau source revision $revision"
        $prior = $imports | Where-Object {
            Test-Path -LiteralPath (Join-Path $_ "$prefix/LandauZeroFreeCriterion.olean") -PathType Leaf
        } | Select-Object -First 1
        if (-not $prior) { throw 'Include the compiled spectral-log replay in -ImportPaths.' }
        if ($prior -ne $output) {
            Copy-Item -LiteralPath (Join-Path $prior 'Development') -Destination $output -Recurse -Force
        }
        foreach ($name in @('MellinRamp', 'GchiGrowth', 'measurableGchi')) {
            $modulePath = "$prefix/LandauTheorems/$name"
            $source = Join-Path $landau "$modulePath.lean"
            $object = Join-Path $output "$modulePath.olean"
            "$name.lean SHA-256 $((Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash)"
            & $lean -j1 -s32768 '-M5000' '-DwarningAsError=false' "--root=$landau" -o $object $source
            if ($LASTEXITCODE -ne 0) { throw "$name failed with exit code $LASTEXITCODE." }
            "$name exit=0"
        }
    }
    foreach ($module in $modules.Keys) {
        $sourceRoot = if ($OriginalSpectralChart -and $module -eq 'DottieDyadicGeometry') {
            (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '../../../lean-ideal73')).Path
        } else {
            $PSScriptRoot
        }
        $source = Join-Path $sourceRoot "$module.lean"
        $object = Join-Path $output "$module.olean"
        $memoryMiB = if ($module -eq 'DedekindLiuCMTransfer') {
            7000
        } elseif ($module -in @('DedekindGaloisSplitCells', 'DedekindCenteredPrimeArea',
                'DedekindRelativePrimeArea', 'DedekindRelativeGaloisArea', 'DedekindRelativePaintedDottie')) {
            5500
        } else {
            5000
        }
        "$module.lean SHA-256 $((Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash)"
        $result = & $lean -j1 -s32768 "-M$memoryMiB" '-DwarningAsError=true' "--root=$sourceRoot" -o $object $source 2>&1
        $status = $LASTEXITCODE
        $result | Tee-Object -FilePath (Join-Path $output "$module.log")
        if ($status -ne 0) { throw "$module failed with exit code $status." }
        $reports = [regex]::Matches(($result -join "`n"), 'depends on axioms: \[([^\]]*)\]')
        $reportCount = $reports.Count
        if ($module -in @('SexticFrobeniusGram', 'SexticOppositeTrace')) {
            $reportCount += [regex]::Matches(($result -join "`n"), 'does not depend on any axioms').Count
        }
        if ($reportCount -ne $modules[$module]) { throw "Wrong number of axiom reports for $module." }
        foreach ($report in $reports) {
            $axioms = $report.Groups[1].Value -split ',' | ForEach-Object { $_.Trim() }
            $allowed = @('propext', 'Classical.choice', 'Quot.sound')
            if ($axioms.Where({ $_ -notin $allowed }).Count -ne 0 -or
                ($module -notin @('FactorialTwoCutoffIndex', 'Discriminant23CutoffAudit',
                        'Discriminant23CubicUnit', 'Discriminant23ThetaCoupling',
                        'LiuFrobeniusReturn', 'LiuThetaSectionShear', 'LiuThetaOrderedJet',
                        'LiuThetaShearWeights', 'Discriminant23PolarizedTheta', 'Discriminant23ThreeOrder', 'LiuSignedWeylProjection',
                        'Discriminant23FiniteWeil', 'WeightedThetaPaint', 'PrimitiveThetaMinors', 'SexticThetaRoot',
                        'SexticFrobeniusGram', 'SexticOppositeTrace', 'PrimeHornFrobenius', 'PrimeHornWindowBounds', 'PrimeHornFlipData') -and
                    $axioms.Count -ne 3)) {
                throw "Unexpected axioms in $module."
            }
        }
        "$module exit=$status"
    }
} finally {
    $env:LEAN_PATH = $oldLeanPath
    $env:LEAN_NUM_THREADS = $oldThreads
}

