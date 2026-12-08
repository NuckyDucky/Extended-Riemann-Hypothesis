param(
    [Parameter(Mandatory=$true)][string]$Previous,
    [Parameter(Mandatory=$true)][string]$PilotCommit
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
[Console]::OutputEncoding = [System.Text.UTF8Encoding]::new($false)
$OutputEncoding = [Console]::OutputEncoding
$Previous = (Resolve-Path -LiteralPath $Previous).Path
$prior = Get-Content -LiteralPath (Join-Path $Previous 'summary.json') -Raw | ConvertFrom-Json
$original = '388230f992d2b49255e26b648716bc497be9a781'
$baseline = '1fe4d2f87d7e52241fe37d0a9991a4f9cb9ca743'
$mathlibPin = '56a005855ea17e0b0958f73ec801ae140b0a1679'
$leanPin = 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
$pilot = 'verification/formal-target-integration/local/fourth-pass'
$sourceRoot = (Resolve-Path -LiteralPath $prior.sourceRoot).Path
$oldObjects = Join-Path $Previous 'objects'
$out = Join-Path (Split-Path -Parent $Previous) ('fourth-pass-retry-' + (Get-Date -Format 'yyyyMMdd-HHmmss'))
$src = Join-Path $out 'source'
$objects = Join-Path $out 'objects'
$logs = Join-Path $out 'logs'
if (Test-Path -LiteralPath $out) { throw "Result directory already exists: $out" }
$null = New-Item -ItemType Directory -Path $out,$src,$objects,$logs
$records = [System.Collections.Generic.List[object]]::new()
$reused = [System.Collections.Generic.List[object]]::new()
$state = [ordered]@{
    schema='erh-local-fourth-pass-targeted-retry-v1'; pilotCommit=$PilotCommit
    previous=$Previous; original=$original; targetBaseline=$baseline; sourceRoot=$sourceRoot
    previousSummarySHA256=(Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $Previous 'summary.json')).Hash.ToLower()
    reused=$reused; records=$records; sourceHashes=[ordered]@{}
    proofAcceptanceIssued=$false; denseAuditPassed=$false
    scope='Windows conditional and arithmetic repair only; no actual Hu proof instantiation'
}
$oldLeanPath = $env:LEAN_PATH
$oldModule = $env:ERH_BATCH_MODULE
$oldOlean = $env:ERH_BATCH_OLEAN
$oldRoots = $env:ERH_ROOT_MODULES_FILE
function Save-State {
    $state | ConvertTo-Json -Depth 15 | Set-Content -LiteralPath (Join-Path $out 'summary.json') -Encoding utf8
}
function Need([bool]$ok,[string]$message) {
    if (-not $ok) { throw $message }
}
function Git-Value([string[]]$argv) {
    $value = (& git @argv | Out-String).Trim()
    Need ($LASTEXITCODE -eq 0) ('git failed: ' + ($argv -join ' '))
    return $value
}
function Hash-File([string]$file) {
    return (Get-FileHash -Algorithm SHA256 -LiteralPath $file).Hash.ToLower()
}
function Run-Lean([string]$log,[string[]]$leanArgs) {
    & lean -j1 -M12000 --tstack=65536 @leanArgs 2>&1 | Tee-Object -FilePath $log | Out-Host
    $rc = $LASTEXITCODE
    if (-not [IO.File]::Exists($log)) { [IO.File]::WriteAllText($log,'') }
    return [int]$rc
}
function Object-Family([string]$dest) {
    $name = Split-Path -Leaf $dest
    Get-ChildItem -LiteralPath (Split-Path -Parent $dest) -File |
        Where-Object { $_.Name -eq $name -or $_.Name.StartsWith($name + '.') } |
        Sort-Object Name | ForEach-Object { [ordered]@{name=$_.Name;sha256=(Hash-File $_.FullName)} }
}
function Compile-Candidate([string]$module,[string]$file) {
    $dest = Join-Path $objects ($module + '.olean')
    $log = Join-Path $logs ($module + '.compile.txt')
    Write-Host "Compiling $module" -ForegroundColor Cyan
    $rc = Run-Lean $log @(('--root=' + (Split-Path -Parent $file)),'-o',$dest,$file)
    $logText = [IO.File]::ReadAllText($log)
    $ok = ($rc -eq 0) -and [IO.File]::Exists($dest) -and (-not [regex]::IsMatch($logText,'sorryAx|declaration uses .sorry.'))
    $rec = [ordered]@{module=$module;compileExit=$rc;compileOK=$ok;sourceSHA256=(Hash-File $file)
        compileLog=(Split-Path -Leaf $log);replayOK=$false;objectFamily=@()}
    if ($ok) {
        $rec.objectFamily = @(Object-Family $dest)
        $env:ERH_BATCH_MODULE = $module
        $env:ERH_BATCH_OLEAN = $dest
        $rlog = Join-Path $logs ($module + '.replay.txt')
        $rr = Run-Lean $rlog @((Join-Path $src 'verification/stable-prime-horn-all-ranks/ReplayOne.lean'))
        $after = @(Object-Family $dest)
        $markers = @(Get-Content -LiteralPath $rlog | Where-Object { $_ -eq ('KERNEL_REPLAY ' + $module) })
        $rec.replayExit = $rr
        $rec.replayOK = ($rr -eq 0) -and ($markers.Count -eq 1) -and (($rec.objectFamily | ConvertTo-Json -Compress) -eq ($after | ConvertTo-Json -Compress))
        $rec.replayLog = Split-Path -Leaf $rlog
    } else {
        $rec.failureLogTail = @(Get-Content -LiteralPath $log -Tail 80)
        $q = Join-Path $out ('quarantine/' + $module)
        $null = [IO.Directory]::CreateDirectory($q)
        Get-ChildItem -LiteralPath $objects -File |
            Where-Object { $_.Name -eq ($module + '.olean') -or $_.Name.StartsWith($module + '.olean.') } |
            Move-Item -Destination $q
    }
    $records.Add($rec)
    Save-State
    Write-Host "$module compileOK=$ok replayOK=$($rec.replayOK)"
    return [bool]($ok -and $rec.replayOK)
}
Push-Location $sourceRoot
try {
    Save-State
    Need ($prior.schema -eq 'erh-local-fourth-pass-pilot-v3' -and $prior.finished -and
        $prior.pilotCommit -eq '3ff32e2158112859f4c63f1696ac991c23a3c2d8' -and
        $prior.targetBaseline -eq $baseline -and $prior.localSourceHead -eq $original -and
        $prior.localMathlibHead -eq $mathlibPin) 'Unexpected prior result receipt.'
    Need ((Git-Value @('rev-parse','HEAD')) -eq $original) 'Original source checkout changed.'
    Need ((Git-Value @('-C',(Join-Path $sourceRoot '.lake/packages/mathlib'),'rev-parse','HEAD')) -eq $mathlibPin) 'Mathlib revision changed.'
    $version = (& lean --version | Out-String).Trim()
    Need ($LASTEXITCODE -eq 0 -and $version -eq $prior.leanVersion -and $version.Contains($leanPin)) 'Lean compiler changed.'
    $state.leanVersion = $version
    Need ($PilotCommit -match '^[0-9a-f]{40}$') 'Use the full retry commit SHA.'
    & git merge-base --is-ancestor $baseline $PilotCommit
    Need ($LASTEXITCODE -eq 0) 'Retry does not descend from exact baseline.'
    $required = @('FormalTargets.SzpiroConjecture','FormalTargets.SzpiroConjectureSharp',
        'SzpiroFieldMonotone','FormalTargets.BombieriLangConjecture','FormalTargets.BombieriLangHypersurface',
        'Exploratory.ProjectiveVarietyTransfer','BombieriHypersurfaceTransport','HuDottieRightMatch','HeckeStableChallenge')
    foreach ($module in $required) {
        $match = @($prior.records | Where-Object { $_.module -eq $module -and $_.compileOK })
        Need ($match.Count -eq 1) "Missing prior successful object receipt: $module"
        $rec = $match[0]
        $rel = ($module -replace '\.','/') + '.olean'
        $dest = Join-Path $oldObjects $rel
        $name = Split-Path -Leaf $dest
        Need (@($rec.objectFamily | Where-Object { $_.name -eq $name }).Count -eq 1) "Missing primary object: $module"
        foreach ($obj in $rec.objectFamily) {
            Need ($obj.name -eq $name -or ($obj.name.StartsWith($name + '.') -and $obj.name -notmatch '[\\/]')) 'Invalid object name.'
            $file = Join-Path (Split-Path -Parent $dest) $obj.name
            Need ((Hash-File $file) -eq $obj.sha256) "Prior object hash mismatch: $file"
        }
        if ($module -in @('SzpiroFieldMonotone','BombieriHypersurfaceTransport','HuDottieRightMatch')) {
            Need ([bool]$rec.replayOK) "Missing prior replay: $module"
            $replayName = if ($module -eq 'HuDottieRightMatch') {'HuDottieRightMatch.prior-replay.txt'} else {$rec.replayLog}
            $replayLog = Join-Path (Join-Path $Previous 'logs') $replayName
            Need (@(Get-Content -LiteralPath $replayLog | Where-Object { $_ -eq ('KERNEL_REPLAY ' + $module) }).Count -eq 1) "Prior replay marker missing: $module"
        }
        $reused.Add([ordered]@{module=$module;objectFamily=$rec.objectFamily;priorReplayOK=[bool]$rec.replayOK})
        Write-Host "Reusing $module"
    }
    Need ((Hash-File $prior.existingIdealNormSeries) -eq $prior.existingIdealNormSeriesSHA256) 'IdealNormSeries changed.'
    Need ($prior.leanPath.StartsWith($oldObjects + [IO.Path]::PathSeparator,[StringComparison]::OrdinalIgnoreCase)) 'Unexpected previous search path.'
    $env:LEAN_PATH = $objects + [IO.Path]::PathSeparator + $prior.leanPath
    $paths = @("$pilot/SzpiroConstantComparison.lean","$pilot/HuDottieFiniteConditionalLegacy.lean",
        'verification/stable-prime-horn-all-ranks/ReplayOne.lean','verification/full-rebuild/FullRebuildAudit.lean')
    $archive = Join-Path $out 'exact-source.tar'
    & git archive --format=tar "--output=$archive" $PilotCommit -- @paths
    Need ($LASTEXITCODE -eq 0) 'Could not archive retry sources.'
    & tar.exe -xf $archive -C $src
    Need ($LASTEXITCODE -eq 0) 'Could not extract retry sources.'
    foreach ($path in $paths) {
        $file = Join-Path $src $path
        $blob = Git-Value @('hash-object','--no-filters',$file)
        Need ($blob -eq (Git-Value @('rev-parse',($PilotCommit + ':' + $path)))) "Source mismatch: $path"
        if ($path -notlike "$pilot/*") {
            Need ($blob -eq (Git-Value @('rev-parse',($baseline + ':' + $path)))) "Verifier changed: $path"
        }
        $state.sourceHashes[$path] = $blob
    }
    Save-State
    $roots = [System.Collections.Generic.List[string]]::new()
    foreach ($m in @('SzpiroFieldMonotone','BombieriHypersurfaceTransport','HuDottieRightMatch')) { $roots.Add($m) }
    foreach ($m in @('SzpiroConstantComparison','HuDottieFiniteConditionalLegacy')) {
        if (Compile-Candidate $m (Join-Path $src "$pilot/$m.lean")) { $roots.Add($m) }
    }
    $auditSrc = Join-Path $src 'verification/full-rebuild/FullRebuildAudit.lean'
    $auditObj = Join-Path $objects 'FullRebuildAudit.olean'
    $auditRC = Run-Lean (Join-Path $logs 'auditor-compile.txt') @(('--root=' + (Split-Path -Parent $auditSrc)),'-o',$auditObj,$auditSrc)
    $state.auditCompilerExit = $auditRC
    if ($auditRC -eq 0) {
        $env:ERH_ROOT_MODULES_FILE = Join-Path $out 'root-modules.txt'
        [IO.File]::WriteAllText($env:ERH_ROOT_MODULES_FILE,($roots -join [char]10))
        $report = Join-Path $out 'declaration-audit.json'
        $caller = Join-Path $out 'AuditRetry.lean'
        $lines = @($roots | ForEach-Object {'import ' + $_})
        $lines += 'import FullRebuildAudit'
        $lines += ('#full_rebuild_audit "{0}"' -f $report.Replace('\','/'))
        [IO.File]::WriteAllLines($caller,[string[]]$lines)
        Write-Host 'Auditing new and reused replayed modules' -ForegroundColor Cyan
        $arc = Run-Lean (Join-Path $logs 'dense-audit.txt') @($caller)
        $state.denseAuditExit = $arc
        if ($arc -eq 0 -and (Test-Path -LiteralPath $report)) {
            $a = Get-Content -LiteralPath $report -Raw | ConvertFrom-Json
            $extra = @($a.actualAxioms | Where-Object { $_ -notin @('propext','Classical.choice','Quot.sound') })
            $state.denseAuditPassed = [bool]($a.accepted -and $a.allTransitivePrivateBodiesLoaded -and
                $extra.Count -eq 0 -and @($a.additionalAxioms).Count -eq 0 -and
                ($a.rootModules -join '|') -eq ($roots -join '|'))
            $state.auditRoots = @($roots.ToArray())
            $state.actualAxioms = $a.actualAxioms
            $state.auditReportSHA256 = Hash-File $report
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
    $env:ERH_ROOT_MODULES_FILE = $oldRoots
    Pop-Location
    Write-Host "RESULT DIRECTORY: $out"
    Write-Host "SUMMARY: $(Join-Path $out 'summary.json')"
}
if (-not $state.finished -or -not $state.denseAuditPassed -or $records.Count -ne 2 -or @($records | Where-Object {-not $_.replayOK}).Count -gt 0) { exit 1 }
exit 0
