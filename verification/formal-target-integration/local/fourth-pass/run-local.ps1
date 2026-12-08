param(
    [string]$SourceRoot = (Get-Location).Path,
    [Parameter(Mandatory=$true)][string]$PilotCommit,
    [switch]$Analytic,
    [switch]$Replay
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
$SourceRoot = (Resolve-Path -LiteralPath $SourceRoot).Path
$baseline = '1fe4d2f87d7e52241fe37d0a9991a4f9cb9ca743'
$original = '388230f992d2b49255e26b648716bc497be9a781'
$mathlibPin = '56a005855ea17e0b0958f73ec801ae140b0a1679'
$leanPin = 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
$prefix = 'verification/formal-target-integration'
$pilot = "$prefix/local/fourth-pass"
if ($PilotCommit -notmatch '^[0-9a-f]{40}$') { throw 'Supply the full pinned pilot commit SHA.' }
$stamp = Get-Date -Format 'yyyyMMdd-HHmmss'
$homeDir = Join-Path $env:USERPROFILE 'ERH-Local'
$out = Join-Path $homeDir "RESULTS/fourth-pass-$stamp"
if (Test-Path -LiteralPath $out) { throw "Existing result directory: $out" }
$null = New-Item -ItemType Directory -Path $out
$src = Join-Path $out 'source'
$objects = Join-Path $out 'objects'
$logs = Join-Path $out 'logs'
$null = New-Item -ItemType Directory -Path $src,$objects,$logs,(Join-Path $objects 'FormalTargets'),(Join-Path $objects 'Exploratory')
$records = [System.Collections.Generic.List[object]]::new()
$hashes = [ordered]@{}
$state = [ordered]@{
    schema='erh-local-fourth-pass-pilot-v1'; original=$original; targetBaseline=$baseline;
    pilotCommit=$PilotCommit; sourceRoot=$SourceRoot; leanPin=$leanPin; mathlibPin=$mathlibPin;
    requestedAnalytic=[bool]$Analytic; requestedReplay=[bool]$Replay;
    proofAcceptanceIssued=$false; denseAuditPerformed=$false; records=$records; sourceBlobHashes=$hashes
}
$oldLeanPath = $env:LEAN_PATH
$oldModule = $env:ERH_BATCH_MODULE
$oldOlean = $env:ERH_BATCH_OLEAN
Push-Location $SourceRoot
function Check-Exit([string]$what) {
    if ($LASTEXITCODE -ne 0) { throw "$what failed with exit code $LASTEXITCODE" }
}
function Git-Value([string[]]$argv) {
    $value = (& git @argv | Out-String).Trim()
    Check-Exit ('git ' + ($argv -join ' '))
    return $value
}
function Save-State {
    $state | ConvertTo-Json -Depth 12 | Set-Content -LiteralPath (Join-Path $out 'summary.json') -Encoding utf8
}
function Compile-Module([string]$module,[string]$root,[string]$file,[bool]$candidate=$false) {
    $dest = Join-Path $objects ($module.Replace('.','/') + '.olean')
    $log = Join-Path $logs "$module.compile.txt"
    Write-Host "Compiling $module"
    $watch = [System.Diagnostics.Stopwatch]::StartNew()
    & lean -j1 -M12000 --tstack=65536 "--root=$root" -o $dest $file *> $log
    $rc = $LASTEXITCODE
    $watch.Stop()
    $logText = Get-Content -LiteralPath $log -Raw
    $ok = ($rc -eq 0) -and (Test-Path -LiteralPath $dest) -and ($logText -notmatch 'sorryAx|uses .sorry.')
    $rec = [ordered]@{module=$module; candidate=$candidate; compileExit=$rc; compileOK=$ok;
        seconds=[Math]::Round($watch.Elapsed.TotalSeconds,2); sourceSHA256=(Get-FileHash -Algorithm SHA256 -LiteralPath $file).Hash.ToLower();
        compileLog=(Split-Path -Leaf $log); replayAttempted=$false; replayOK=$false; objectFamily=@()}
    if ($ok) {
        $rec.objectFamily = @(Get-ChildItem -LiteralPath (Split-Path -Parent $dest) -File |
            Where-Object { $_.Name -eq (Split-Path -Leaf $dest) -or $_.Name.StartsWith((Split-Path -Leaf $dest)+'.') } |
            Sort-Object Name | ForEach-Object { [ordered]@{name=$_.Name; sha256=(Get-FileHash -Algorithm SHA256 -LiteralPath $_.FullName).Hash.ToLower()} })
    } else {
        Get-Content -LiteralPath $log -Tail 35 | Write-Host
        # An unsuccessful object must not be importable by a subsequent attempt.
        Get-ChildItem -LiteralPath (Split-Path -Parent $dest) -File |
            Where-Object { $_.Name -eq (Split-Path -Leaf $dest) -or $_.Name.StartsWith((Split-Path -Leaf $dest)+'.') } |
            Remove-Item -Force
    }
    if ($ok -and $candidate -and $Replay) {
        $env:ERH_BATCH_MODULE = $module
        $env:ERH_BATCH_OLEAN = $dest
        $replayLog = Join-Path $logs "$module.replay.txt"
        $rec.replayAttempted = $true
        & lean -j1 -M12000 --tstack=65536 (Join-Path $src 'verification/stable-prime-horn-all-ranks/ReplayOne.lean') *> $replayLog
        $replayRC = $LASTEXITCODE
        $mark = @(Get-Content -LiteralPath $replayLog | Where-Object { $_ -eq "KERNEL_REPLAY $module" }).Count
        $after = @(Get-ChildItem -LiteralPath (Split-Path -Parent $dest) -File |
            Where-Object { $_.Name -eq (Split-Path -Leaf $dest) -or $_.Name.StartsWith((Split-Path -Leaf $dest)+'.') } |
            Sort-Object Name | ForEach-Object { [ordered]@{name=$_.Name; sha256=(Get-FileHash -Algorithm SHA256 -LiteralPath $_.FullName).Hash.ToLower()} })
        $same = (($rec.objectFamily | ConvertTo-Json -Compress -Depth 5) -eq ($after | ConvertTo-Json -Compress -Depth 5))
        $rec.replayOK = ($replayRC -eq 0) -and ($mark -eq 1) -and $same
        $rec.replayExit = $replayRC
        $rec.replayLog = (Split-Path -Leaf $replayLog)
    }
    $records.Add($rec)
    Save-State
    Write-Host "$module compileOK=$ok replayOK=$($rec.replayOK)"
    return [bool]$ok
}
function Skipped([string]$module,[string]$reason) {
    $records.Add([ordered]@{module=$module; notAttempted=$true; reason=$reason})
    Save-State
}
try {
    Save-State
    $state.localSourceHead = Git-Value @('rev-parse','HEAD')
    if ($state.localSourceHead -ne $original) { throw "Expected original source checkout $original, got $($state.localSourceHead). Use your existing Dottie source directory." }
    $mathlibPath = Join-Path $SourceRoot '.lake/packages/mathlib'
    $state.localMathlibHead = Git-Value @('-C',$mathlibPath,'rev-parse','HEAD')
    if ($state.localMathlibHead -ne $mathlibPin) { throw 'Existing Mathlib is not the pinned revision.' }
    $state.leanVersion = (& lean --version | Out-String).Trim()
    Check-Exit 'Lean version'
    if ($state.leanVersion -notmatch 'version 4\.35\.0,' -or $state.leanVersion -notmatch $leanPin.Substring(0,12)) {
        throw "Wrong Lean compiler: $($state.leanVersion)"
    }
    if (-not (Test-Path -LiteralPath (Join-Path $SourceRoot 'lakefile.dottie-local.toml'))) {
        throw 'The existing Dottie local Lake configuration is missing.'
    }
    # Fetch source only. No Actions artifacts, lake update, cache get, or lake build.
    & git fetch --no-tags 'https://github.com/NuckyDucky/Extended-Riemann-Hypothesis.git' 'research/formal-target-integration-20261207'
    Check-Exit 'Fetch integration source'
    & git merge-base --is-ancestor $baseline $PilotCommit
    Check-Exit 'Check pilot descends from exact target baseline'
    $targetNames = @('SzpiroConjecture','SzpiroConjectureSharp','BombieriLangConjecture','BombieriLangHypersurface')
    $targets = @($targetNames | ForEach-Object { "$prefix/FormalTargets/$_.lean" })
    $targets += "$prefix/Exploratory/ProjectiveVarietyTransfer.lean"
    $candidateNames = @('SzpiroFieldMonotone','SzpiroConstantComparison','BombieriHypersurfaceTransport')
    $candidatePaths = @($candidateNames | ForEach-Object { "$pilot/$_.lean" })
    $analyticRoot = 'verification/dottie-hu-compatible/source'
    $analyticNames = @('HuDottieRightMatch','HuDottieFiniteConditional')
    if ($Analytic) { $targets += @($analyticNames | ForEach-Object { "$analyticRoot/$_.lean" }) }
    $replayPath = 'verification/stable-prime-horn-all-ranks/ReplayOne.lean'
    if ($Replay) { $targets += $replayPath }
    $archive = Join-Path $out 'exact-source.tar'
    $paths = $targets + $candidatePaths
    & git archive --format=tar "--output=$archive" $PilotCommit -- @paths
    Check-Exit 'Archive pinned sources'
    & tar.exe -xf $archive -C $src
    Check-Exit 'Extract pinned sources'
    foreach ($path in $paths) {
        $expected = Git-Value @('rev-parse',"${PilotCommit}:$path")
        $actual = Git-Value @('hash-object','--no-filters',(Join-Path $src $path))
        if ($actual -ne $expected) { throw "Extracted source differs: $path" }
        if ($path -in $targets) {
            $old = Git-Value @('rev-parse',"${baseline}:$path")
            if ($actual -ne $old) { throw "Original target/dependency source changed: $path" }
        }
        $hashes[$path] = $actual
    }
    # Obtain exactly the existing Lake search path without altering its project.
    $lakePath = (& lake -f lakefile.dottie-local.toml env pwsh -NoProfile -Command '$env:LEAN_PATH' | Out-String).Trim()
    Check-Exit 'Read existing Dottie LEAN_PATH'
    if ([string]::IsNullOrWhiteSpace($lakePath)) { throw 'Lake returned an empty LEAN_PATH.' }
    $env:LEAN_PATH = $objects + [IO.Path]::PathSeparator + $lakePath
    $state.leanPath = $env:LEAN_PATH
    Save-State
    $tr = Join-Path $src $prefix
    $cr = Join-Path $src $pilot
    $s1 = Compile-Module 'FormalTargets.SzpiroConjecture' $tr (Join-Path $tr 'FormalTargets/SzpiroConjecture.lean')
    $s2 = Compile-Module 'FormalTargets.SzpiroConjectureSharp' $tr (Join-Path $tr 'FormalTargets/SzpiroConjectureSharp.lean')
    if ($s1 -and $s2) {
        $mon = Compile-Module 'SzpiroFieldMonotone' $cr (Join-Path $cr 'SzpiroFieldMonotone.lean') $true
        if ($mon) { $null = Compile-Module 'SzpiroConstantComparison' $cr (Join-Path $cr 'SzpiroConstantComparison.lean') $true }
        else { Skipped 'SzpiroConstantComparison' 'Field monotonicity module failed' }
    } else {
        Skipped 'SzpiroFieldMonotone' 'Exact Szpiro source compilation failed'
        Skipped 'SzpiroConstantComparison' 'Exact Szpiro source compilation failed'
    }
    $b1 = Compile-Module 'FormalTargets.BombieriLangConjecture' $tr (Join-Path $tr 'FormalTargets/BombieriLangConjecture.lean')
    $b2 = Compile-Module 'FormalTargets.BombieriLangHypersurface' $tr (Join-Path $tr 'FormalTargets/BombieriLangHypersurface.lean')
    if ($b1 -and $b2) {
        $bv = Compile-Module 'Exploratory.ProjectiveVarietyTransfer' $tr (Join-Path $tr 'Exploratory/ProjectiveVarietyTransfer.lean')
        if ($bv) { $null = Compile-Module 'BombieriHypersurfaceTransport' $cr (Join-Path $cr 'BombieriHypersurfaceTransport.lean') $true }
        else { Skipped 'BombieriHypersurfaceTransport' 'Projective variety adapter failed' }
    } else { Skipped 'BombieriHypersurfaceTransport' 'Exact Bombieri source compilation failed' }
    if ($Analytic) {
        $ar = Join-Path $src $analyticRoot
        $right = Compile-Module 'HuDottieRightMatch' $ar (Join-Path $ar 'HuDottieRightMatch.lean') $true
        if ($right) {
            $cond = Compile-Module 'HuDottieFiniteConditional' $ar (Join-Path $ar 'HuDottieFiniteConditional.lean') $true
            if ($cond) {
                $checkFile = Join-Path $ar 'CheckHuDottieConditional.lean'
                @'
import HuDottieFiniteConditional
#check @FieldTarget.hu_trivial_term_eq
#check @FieldTarget.mixedThetaContinuation_ne_zero_of_HuStatement
#print axioms FieldTarget.hu_trivial_term_eq
#print axioms FieldTarget.mixedThetaContinuation_ne_zero_of_HuStatement
'@ | Set-Content -LiteralPath $checkFile -Encoding utf8
                $null = Compile-Module 'CheckHuDottieConditional' $ar $checkFile
            } else { Skipped 'CheckHuDottieConditional' 'Conditional supplier failed' }
        } else {
            Skipped 'HuDottieFiniteConditional' 'Right-match source failed or existing dependency missing'
            Skipped 'CheckHuDottieConditional' 'Conditional supplier unavailable'
        }
    }
    $state.finished = $true
} catch {
    $state.finished = $false
    $state.error = ($_ | Out-String)
    $state.error | Set-Content -LiteralPath (Join-Path $out 'ERROR.txt') -Encoding utf8
    Write-Warning $state.error
} finally {
    Save-State
    $env:LEAN_PATH = $oldLeanPath
    $env:ERH_BATCH_MODULE = $oldModule
    $env:ERH_BATCH_OLEAN = $oldOlean
    Pop-Location
    Write-Host "RESULT DIRECTORY: $out"
    Write-Host "SUMMARY: $(Join-Path $out 'summary.json')"
}
$bad = @($records | Where-Object { $_.notAttempted -or -not $_.compileOK -or ($_.replayAttempted -and -not $_.replayOK) })
if (-not $state.finished -or $bad.Count -gt 0) {
    $bad | ConvertTo-Json -Depth 12 | Set-Content -LiteralPath (Join-Path $out 'FAILED-MODULES.txt') -Encoding utf8
    exit 1
}
exit 0
