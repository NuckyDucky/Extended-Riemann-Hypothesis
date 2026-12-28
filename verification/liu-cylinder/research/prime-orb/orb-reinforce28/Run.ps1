param([Parameter(Mandatory)][ValidatePattern('^[A-Za-z][A-Za-z0-9]+$')][string]$Unit,
      [ValidateSet('clean','predecessors','supported')][string]$Scope='clean',
      [switch]$EmitObject)
$ErrorActionPreference = 'Stop'
$home37="$HOME/ERH-Local/L37"
$root="$home37/stable"
$compiler="$home37/elan/toolchains/leanprover--lean4---v4.37.0/bin"
$py="$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe"
$paths=foreach($pkg in (Get-Content "$root/lake-manifest.json" -Raw | ConvertFrom-Json).packages) {
    $p="$root/.lake/packages/$($pkg.name)/.lake/build/lib/lean"
    if(Test-Path -LiteralPath $p -PathType Container){ $p }
}
$save=$env:LEAN_PATH
$savePath=$env:Path
Push-Location $PSScriptRoot
try {
    $env:Path="$compiler;$savePath"
    $paths=@($paths)
    $extras=@()
    if ($EmitObject) {
        $od=Join-Path $PSScriptRoot 'private'
        if (!(Test-Path -LiteralPath $od)) {New-Item -ItemType Directory -Path $od|Out-Null}
        if ((Get-Item -LiteralPath $od).LinkType) {throw 'No linked output directories'}
        foreach ($file in Get-ChildItem -LiteralPath $od -Filter "$Unit.*") {
            if ($file.LinkType) {throw 'Linked build output'}
        }
        $extras=@('-o',"private/$Unit.olean")
    }
    if ($Unit -like 'Replay*' -or $Scope -eq 'supported') {
        $paths+=@("$home37/day19/unified20/lib","$PSScriptRoot/../orb-arithmetic27/.obj")
    } elseif ($Scope -eq 'predecessors') {
        $paths+=@("$home37/day19/unified20/lib")
    }
    if ($Scope -ne 'clean' -or $Unit -like 'Replay*') {$paths+=@("$PSScriptRoot/private")}
    $env:LEAN_PATH=$paths -join ';'
    $src="$Unit.lean"
    $log="$Unit.log"
    if ($Unit -eq 'ReplaySupported' -and (Test-Path 'supported/sealed.json')) {throw 'The baseline has been sealed'}
    if (!(Test-Path -LiteralPath $src)) {throw "Missing $src"}
    if ((Test-Path -LiteralPath $log) -and (Get-Item -LiteralPath $log).LinkType) {throw 'Linked output'}
    $hash=(Get-FileHash -LiteralPath $src).Hash
    & $py -B "$home37/gate19.py" worker "$compiler/lean.exe" -j1 -M4600 --tstack=65536 @extras $src *> $log
    $code=$LASTEXITCODE
    Get-Content -LiteralPath $log
    if ($code -ne 0) {throw "Lean failure in $src"}
    if ($hash -ne (Get-FileHash -LiteralPath $src).Hash) {throw 'Source changed during check'}
    $objects=@{}
    if ($EmitObject) {
        foreach ($file in Get-ChildItem -LiteralPath $od -Filter "$Unit.*") {
            $objects[$file.Name]=(Get-FileHash -LiteralPath $file.FullName).Hash
        }
    }
    @{source=$hash;log=(Get-FileHash -LiteralPath $log).Hash;lean='4.37.0';exit=$code;scope=$Scope;outputs=$objects} |
        ConvertTo-Json | Set-Content -LiteralPath "$Unit.receipt.json" -Encoding utf8
} finally {
    $env:LEAN_PATH=$save
    $env:Path=$savePath
    Pop-Location
}
