param(
    [Parameter(Mandatory=$true)][string]$PilotCommit,
    [string]$RetryRoot,
    [string]$HuCandidate,
    [switch]$Upload,
    [int]$MemoryMiB = 18000
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
[Console]::OutputEncoding = [Text.UTF8Encoding]::new($false)
$OutputEncoding = [Console]::OutputEncoding
$repo = 'NuckyDucky/Extended-Riemann-Hypothesis'
$original = '388230f992d2b49255e26b648716bc497be9a781'
$baseline = 'f833ab8bcc467e479041197e0a53faf7303a899d'
$pin = 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
$mathlib = '56a005855ea17e0b0958f73ec801ae140b0a1679'
$pilot = 'verification/formal-target-integration/local/fourth-pass'
$homeDir = Join-Path $env:USERPROFILE 'ERH-Local'
function Need([bool]$ok,[string]$msg) { if (-not $ok) { throw $msg } }
function Hash-File([string]$p) { (Get-FileHash -Algorithm SHA256 -LiteralPath $p).Hash.ToLower() }
function Read-Receipt([string]$p) { Get-Content -LiteralPath $p -Raw | ConvertFrom-Json }
function GitValue([string[]]$argv) {
    $v = (& git @argv | Out-String).Trim()
    Need ($LASTEXITCODE -eq 0) ('git failed: ' + ($argv -join ' '))
    return $v
}
if (-not $RetryRoot) {
    $match = @(Get-ChildItem -LiteralPath (Join-Path $homeDir 'RESULTS') -Directory -Filter 'fourth-pass-retry-*' |
        Sort-Object Name -Descending | Where-Object {
            $p = Join-Path $_.FullName 'summary.json'
            if (Test-Path -LiteralPath $p) {
                $j = Read-Receipt $p
                $j.pilotCommit -eq $baseline -and $j.finished -and $j.denseAuditPassed
            }
        })
    Need ($match.Count -gt 0) 'No successful pinned retry directory found.'
    $RetryRoot = $match[0].FullName
}
$RetryRoot = (Resolve-Path -LiteralPath $RetryRoot).Path
$retry = Read-Receipt (Join-Path $RetryRoot 'summary.json')
$previous = (Resolve-Path -LiteralPath $retry.previous).Path
$prior = Read-Receipt (Join-Path $previous 'summary.json')
$sourceRoot = (Resolve-Path -LiteralPath $retry.sourceRoot).Path
$stamp = Get-Date -Format 'yyyyMMdd-HHmmss'
$out = Join-Path $homeDir "RESULTS/hu-dottie-actual-$stamp"
$src = Join-Path $out 'source'
$objects = Join-Path $out 'objects'
$hu = Join-Path $out 'hu-inputs'
$logs = Join-Path $out 'logs'
$null = New-Item -ItemType Directory -Path $out,$src,$objects,$hu,$logs
$state = [ordered]@{schema='erh-local-hu-dottie-actual-v1';pilotCommit=$PilotCommit
    retryRoot=$RetryRoot;priorSummarySHA256=(Hash-File (Join-Path $previous 'summary.json'))
    retrySummarySHA256=(Hash-File (Join-Path $RetryRoot 'summary.json'));scope='new actual consumer only'
    uploadedFourthPass=$false;actualCompileOK=$false;actualReplayOK=$false;denseAuditPassed=$false
    originalHuReplayRepeated=$false;fullERHAccepted=$false;height31CountAccepted=$false}
$oldPath=$env:LEAN_PATH
$oldModule=$env:ERH_BATCH_MODULE
$oldOlean=$env:ERH_BATCH_OLEAN
$oldRoots=$env:ERH_ROOT_MODULES_FILE
function Save-State { $state | ConvertTo-Json -Depth 15 | Set-Content -LiteralPath (Join-Path $out 'summary.json') -Encoding utf8 }
function Verify-Families($items,[string]$root) {
    foreach ($item in $items) {
        Need ([bool]$item.compileOK -or [bool]$item.priorReplayOK -or $null -eq $item.compileOK) "Invalid object receipt: $($item.module)"
        $rel = ($item.module -replace '\.','/') + '.olean'
        $dest = Join-Path $root $rel
        $name = Split-Path -Leaf $dest
        Need (@($item.objectFamily | Where-Object { $_.name -eq $name }).Count -eq 1) "Missing primary object: $($item.module)"
        foreach ($f in $item.objectFamily) {
            Need ($f.name -eq $name -or ($f.name.StartsWith($name+'.') -and $f.name -notmatch '[\\/]')) 'Invalid object name'
            $p = Join-Path (Split-Path -Parent $dest) $f.name
            Need ((Hash-File $p) -eq $f.sha256) "Object hash mismatch: $p"
        }
    }
}
function Run-Lean([string]$log,[string[]]$argv) {
    & lean -j1 "-M$MemoryMiB" --tstack=65536 @argv 2>&1 | Tee-Object -FilePath $log | Out-Host
    $rc = $LASTEXITCODE
    if (-not [IO.File]::Exists($log)) { [IO.File]::WriteAllText($log,'') }
    return [int]$rc
}
$seven = (Get-Command 7z.exe -ErrorAction SilentlyContinue | Select-Object -First 1).Source
if (-not $seven) { $seven = Join-Path $env:ProgramFiles '7-Zip\7z.exe' }
Need (Test-Path -LiteralPath $seven) '7-Zip executable not found.'
function Pack-Release([string]$stage,[string]$tag,[string]$title) {
    $archive = Join-Path $out ($tag + '.7z')
    $sum = Join-Path $out ($tag + '.sha256.txt')
    Push-Location $stage
    try {
        & $seven a -t7z -mx=5 $archive '*' | Out-Host
        Need ($LASTEXITCODE -eq 0) '7z creation failed'
        & $seven t $archive | Out-Host
        Need ($LASTEXITCODE -eq 0) '7z integrity test failed'
    } finally { Pop-Location }
    $hash = Hash-File $archive
    "$hash  $(Split-Path -Leaf $archive)" | Set-Content -LiteralPath $sum -Encoding ascii
    $record = [ordered]@{tag=$tag;archive=$archive;sha256=$hash;bytes=(Get-Item -LiteralPath $archive).Length;uploaded=$false;remoteDigestVerified=$false}
    if ($Upload) {
        & gh release create $tag $archive $sum --repo $repo --target $PilotCommit --title $title --notes 'Source-pinned Windows verification evidence. Scope and acceptance boundaries are recorded in the archive receipts.' | Out-Host
        Need ($LASTEXITCODE -eq 0) 'GitHub release upload failed'
        $record.uploaded=$true
        $raw = & gh api "repos/$repo/releases/tags/$tag"
        Need ($LASTEXITCODE -eq 0) 'GitHub release metadata read failed'
        $rel = ($raw | Out-String) | ConvertFrom-Json
        $asset = @($rel.assets | Where-Object { $_.name -eq (Split-Path -Leaf $archive) })
        Need ($asset.Count -eq 1 -and $asset[0].size -eq $record.bytes) 'Uploaded asset missing or wrong size'
        $record.releaseUrl=$rel.html_url
        $record.assetId=$asset[0].id
        if ($asset[0].digest) {
            Need ($asset[0].digest -eq ('sha256:'+$hash)) 'Remote SHA-256 mismatch'
            $record.remoteDigestVerified=$true
        }
    }
    Write-Host "Evidence archive: $archive SHA256=$hash" -ForegroundColor Green
    return $record
}
Push-Location $sourceRoot
try {
    Save-State
    Need ($retry.pilotCommit -eq $baseline -and $retry.finished -and $retry.denseAuditPassed) 'Wrong successful retry receipt'
    Need ($retry.original -eq $original -and $prior.localSourceHead -eq $original -and $prior.localMathlibHead -eq $mathlib) 'Prior environment mismatch'
    Need ($state.priorSummarySHA256 -eq 'b8a95b3cfa600665b636526be88226cd175589fa153c1c3f3aec30613582f193') 'Prior summary digest differs'
    $report = Join-Path $RetryRoot 'declaration-audit.json'
    Need ((Hash-File $report) -eq '21008b73fb7fe3443cdbad5ee53637546834dff53ed810930f383ab99dc97dac' -and (Hash-File $report) -eq $retry.auditReportSHA256) 'Audit report differs'
    $audit = Read-Receipt $report
    Need ($audit.accepted -and $audit.allTransitivePrivateBodiesLoaded -and @($audit.additionalAxioms).Count -eq 0) 'Original dense audit gate failed'
    Need (($audit.rootModules -join '|') -eq 'SzpiroFieldMonotone|BombieriHypersurfaceTransport|HuDottieRightMatch|SzpiroConstantComparison|HuDottieFiniteConditionalLegacy') 'Unexpected audit roots'
    Need ((GitValue @('rev-parse','HEAD')) -eq $original) 'Original checkout changed'
    Need ((GitValue @('-C',(Join-Path $sourceRoot '.lake/packages/mathlib'),'rev-parse','HEAD')) -eq $mathlib) 'Mathlib changed'
    $version = (& lean --version | Out-String).Trim()
    Need ($LASTEXITCODE -eq 0 -and $version -eq $retry.leanVersion -and $version.Contains($pin)) 'Lean version changed'
    $state.leanVersion=$version
    Verify-Families $retry.reused (Join-Path $previous 'objects')
    Verify-Families $retry.records (Join-Path $RetryRoot 'objects')
    $pinnedRoots = @{
        SzpiroFieldMonotone='a6ea041021f95f5b9332f47dcea2d7f2355f356ffff38326a262f6fc2d0f288e'
        BombieriHypersurfaceTransport='e0448daa08692993ec95f921530038fb52babbf0c4e2b967d41767f308f26cd2'
        HuDottieRightMatch='2858d61fb4fb88af2259e45890b5571a40192c4c5e189345671c86532b8ee6e5'
        SzpiroConstantComparison='35c83c7275d3c3057a7d79f151566b3853707a92347b6bc1f0cf616ac0709571'
        HuDottieFiniteConditionalLegacy='ff94b328c04c3a5f553ec85c141119989a3b9953f7a63e68135b19d934c84102'
    }
    foreach ($m in $pinnedRoots.Keys) {
        $f=Join-Path (Join-Path $RetryRoot 'objects') ($m+'.olean')
        if (-not (Test-Path -LiteralPath $f)) { $f=Join-Path (Join-Path $previous 'objects') ($m+'.olean') }
        Need ((Hash-File $f) -eq $pinnedRoots[$m]) "Reported root differs: $m"
    }

    Need (@($retry.records | Where-Object { $_.compileOK -and $_.replayOK }).Count -eq 2) 'Missing successful retry'
    Need ((Hash-File $prior.existingIdealNormSeries) -eq $prior.existingIdealNormSeriesSHA256) 'Existing ideal series changed'
    $stage = Join-Path $out 'fourth-pass-evidence'
    $null = New-Item -ItemType Directory -Path $stage
    foreach ($entry in @(@{name='previous';root=$previous},@{name='retry';root=$RetryRoot})) {
        $dest=Join-Path $stage $entry.name
        $null=New-Item -ItemType Directory -Path $dest
        foreach ($name in @('summary.json','root-modules.txt','declaration-audit.json','AuditRetry.lean','logs','objects','source')) {
            $p=Join-Path $entry.root $name
            if (Test-Path -LiteralPath $p) { Copy-Item -LiteralPath $p -Destination $dest -Recurse }
        }
    }
    $state.fourthPassRelease=Pack-Release $stage "fourth-pass-windows-$stamp" 'Fourth-pass Windows proof evidence'
    $state.uploadedFourthPass=$state.fourthPassRelease.uploaded
    Save-State
    # Only now attempt the new analytic consumer.
    Need ($PilotCommit -match '^[0-9a-f]{40}$') 'Invalid pilot commit'
    & git merge-base --is-ancestor $baseline $PilotCommit
    Need ($LASTEXITCODE -eq 0) 'Pilot is not a descendant of the successful retry'
    $paths=@("$pilot/HuDottieFiniteRightEdgeLegacy.lean",'verification/stable-prime-horn-all-ranks/ReplayOne.lean',
        'verification/full-rebuild/FullRebuildAudit.lean','verification/hu-local-v8-evidence/ERH-Hu-Compatible-v8-20261207-152724.7z')
    $tar=Join-Path $out 'exact-inputs.tar'
    & git archive --format=tar "--output=$tar" $PilotCommit -- @paths
    Need ($LASTEXITCODE -eq 0) 'Source archive failed'
    & tar.exe -xf $tar -C $src
    Need ($LASTEXITCODE -eq 0) 'Source extraction failed'
    $state.sourceBlobs=[ordered]@{}
    foreach ($p in $paths) {
        $actual=GitValue @('hash-object','--no-filters',(Join-Path $src $p))
        Need ($actual -eq (GitValue @('rev-parse',($PilotCommit+':'+$p)))) "Input source mismatch: $p"
        if ($p -notlike "$pilot/*") { Need ($actual -eq (GitValue @('rev-parse',($baseline+':'+$p)))) "Pinned input changed: $p" }
        $state.sourceBlobs[$p]=$actual
    }
    $v8=Join-Path $src $paths[3]
    Need ((Hash-File $v8) -eq 'bd7ad33b966d5b14df6dd7d401fe5db6be5dffd995c12b929925dca8256341f9') 'Hu v8 archive hash mismatch'
    $extract=Join-Path $out 'hu-v8-extracted'
    & $seven x -y "-o$extract" $v8
    Need ($LASTEXITCODE -eq 0) 'Hu v8 extraction failed'
    $expected=[ordered]@{
        'HuDifferentiabilityCompatibility.olean'='d81936e7081f4d782237fbe6631679d7c13628bd906e87896c46972f403a29e5'
        'HeckeSevenEighthsSolution.olean'='ac91396122550907e216f285915a707fb4d9375c29734ff44e3a39129358dfb1'
    }
    foreach ($name in $expected.Keys) {
        $matches=@(Get-ChildItem -LiteralPath $extract -Recurse -File -Filter $name | Where-Object { (Hash-File $_.FullName) -eq $expected[$name] })
        Need ($matches.Count -ge 1) "Missing authenticated Hu object: $name"
        Copy-Item -LiteralPath $matches[0].FullName -Destination (Join-Path $hu $name)
    }
    $challenge=Join-Path $previous 'objects/HeckeStableChallenge.olean'
    Need ((Hash-File $challenge) -eq 'd41360f9cb1e63016a27f54b03827aaf1611d0835f34b9085f0267df14e0e7e0') 'Hecke interface hash mismatch'
    $want='89c396476a097c498862ebd3c68c75f5d0c3c95f4e060a313153cc0a9ab31c22'
    if (-not $HuCandidate) {
        Write-Host 'Locating existing 2 GB Hu candidate (no download or rebuild)'
        foreach ($f in Get-ChildItem -LiteralPath $homeDir -Recurse -File -Filter 'HuTransportedCandidate.olean' -ErrorAction SilentlyContinue) {
            if ($f.Length -eq 2035415096 -and (Hash-File $f.FullName) -eq $want) { $HuCandidate=$f.FullName; break }
        }
    }
    Need ([bool]$HuCandidate) 'Hu candidate not found; rerun with -HuCandidate pointing to the original 2 GB .olean'
    $HuCandidate=(Resolve-Path -LiteralPath $HuCandidate).Path
    Need ((Get-Item -LiteralPath $HuCandidate).Length -eq 2035415096 -and (Hash-File $HuCandidate) -eq $want) 'Hu candidate hash or size mismatch'
    $linked=Join-Path $hu 'HuTransportedCandidate.olean'
    try { $null=New-Item -ItemType HardLink -Path $linked -Target $HuCandidate }
    catch { Copy-Item -LiteralPath $HuCandidate -Destination $linked }
    Need ((Hash-File $linked) -eq $want) 'Staged candidate hash mismatch'
    $state.huCandidatePath=$HuCandidate
    $state.huCandidateSHA256=$want
    $state.huInputSHA256=$expected
    $state.heckeInterfaceSHA256=Hash-File $challenge
    Need ((Hash-File ($challenge+'.private')) -eq 'e72d3ab6f81df6215a0dfb00b501e5d959b1c017fed5d7a48d7103482f269097') 'Hecke private object mismatch'
    Need ((Hash-File ($challenge+'.server')) -eq '8efc8b67f0ef77e730a8f97c6aa1e8fd8b2e2ad9886429da541076c0cb498230') 'Hecke server object mismatch'
    Need ($prior.leanPath.StartsWith((Join-Path $previous 'objects')+[IO.Path]::PathSeparator,[StringComparison]::OrdinalIgnoreCase)) 'Prior search path changed'
    $env:LEAN_PATH=(@($objects,$hu,(Join-Path $RetryRoot 'objects'),$prior.leanPath) -join [IO.Path]::PathSeparator)
    Save-State
    $module='HuDottieFiniteRightEdgeLegacy'
    $file=Join-Path $src "$pilot/$module.lean"
    $dest=Join-Path $objects "$module.olean"
    $log=Join-Path $logs "$module.compile.txt"
    Write-Host 'Instantiating conditional transfer with actual Hu theorem' -ForegroundColor Cyan
    $rc=Run-Lean $log @(('--root='+(Split-Path -Parent $file)),'-o',$dest,$file)
    $state.actualCompileExit=$rc
    $state.actualCompileOK=($rc -eq 0) -and [IO.File]::Exists($dest) -and (-not [regex]::IsMatch([IO.File]::ReadAllText($log),'sorryAx|declaration uses .sorry.'))
    Save-State
    Need $state.actualCompileOK 'Actual consumer compilation failed'
    $state.actualObjectSHA256=Hash-File $dest
    $env:ERH_BATCH_MODULE=$module
    $env:ERH_BATCH_OLEAN=$dest
    $rl=Join-Path $logs "$module.replay.txt"
    $rr=Run-Lean $rl @((Join-Path $src $paths[1]))
    $state.actualReplayExit=$rr
    $state.actualReplayOK=($rr -eq 0) -and @(Get-Content -LiteralPath $rl | Where-Object { $_ -eq ('KERNEL_REPLAY '+$module) }).Count -eq 1 -and (Hash-File $dest) -eq $state.actualObjectSHA256
    Save-State
    Need $state.actualReplayOK 'Actual consumer independent replay failed'
    $auditor=Join-Path $src $paths[2]
    $ac=Run-Lean (Join-Path $logs 'auditor-compile.txt') @(('--root='+(Split-Path -Parent $auditor)),'-o',(Join-Path $objects 'FullRebuildAudit.olean'),$auditor)
    Need ($ac -eq 0) 'Auditor compilation failed'
    $env:ERH_ROOT_MODULES_FILE=Join-Path $out 'root-modules.txt'
    [IO.File]::WriteAllText($env:ERH_ROOT_MODULES_FILE,$module)
    $report=Join-Path $out 'declaration-audit.json'
    $caller=Join-Path $out 'AuditActual.lean'
    [IO.File]::WriteAllLines($caller,[string[]]@("import $module",'import FullRebuildAudit',('#full_rebuild_audit "{0}"' -f $report.Replace('\','/'))))
    $ar=Run-Lean (Join-Path $logs 'dense-audit.txt') @($caller)
    $state.denseAuditExit=$ar
    Need ($ar -eq 0 -and (Test-Path -LiteralPath $report)) 'Dense audit failed'
    $a=Read-Receipt $report
    $state.denseAuditPassed=[bool]($a.accepted -and $a.allTransitivePrivateBodiesLoaded -and @($a.additionalAxioms).Count -eq 0 -and
        @($a.actualAxioms | Where-Object { $_ -notin @('propext','Classical.choice','Quot.sound') }).Count -eq 0 -and
        ($a.rootModules -join '|') -eq $module)
    $state.auditReportSHA256=Hash-File $report
    $state.actualAxioms=$a.actualAxioms
    Need $state.denseAuditPassed 'Dense audit verdict failed'
    $state.finished=$true
    Save-State
    $stage2=Join-Path $out 'actual-evidence'
    $null=New-Item -ItemType Directory -Path $stage2
    foreach ($name in @('summary.json','root-modules.txt','declaration-audit.json','AuditActual.lean','objects','logs')) {
        Copy-Item -LiteralPath (Join-Path $out $name) -Destination $stage2 -Recurse
    }
    Copy-Item -LiteralPath $file -Destination $stage2
    $state.actualRelease=Pack-Release $stage2 "hu-dottie-actual-windows-$stamp" 'Hu-Dottie actual consumer Windows evidence'
} catch {
    $state.finished=$false
    $state.error=($_ | Out-String)
    $state.error | Set-Content -LiteralPath (Join-Path $out 'ERROR.txt') -Encoding utf8
    Write-Warning $state.error
} finally {
    Save-State
    $env:LEAN_PATH=$oldPath
    $env:ERH_BATCH_MODULE=$oldModule
    $env:ERH_BATCH_OLEAN=$oldOlean
    $env:ERH_ROOT_MODULES_FILE=$oldRoots
    Pop-Location
    Write-Host "RESULT DIRECTORY: $out"
    Write-Host "SUMMARY: $(Join-Path $out 'summary.json')"
}
if (-not $state.finished -or -not $state.denseAuditPassed) { exit 1 }
exit 0
