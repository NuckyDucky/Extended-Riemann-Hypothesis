param([Parameter(Mandatory)][string]$Module, [switch]$Force)
$ErrorActionPreference='Stop'
$home37="$HOME/ERH-Local/L37"
$root="$home37/stable"
$shared="$home37/day19/unified20/lib"
$compiler="$home37/elan/toolchains/leanprover--lean4---v4.37.0/bin"
$py="$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe"
$paths=foreach($pkg in (Get-Content "$root/lake-manifest.json" -Raw | ConvertFrom-Json).packages) {
    $p="$root/.lake/packages/$($pkg.name)/.lake/build/lib/lean"
    if(Test-Path -LiteralPath $p -PathType Container){ $p }
}
if ($Module -notmatch '^[a-zA-Z][a-zA-Z0-9]*$') { throw 'Need a single local module name' }
Push-Location $PSScriptRoot
$save=$env:LEAN_PATH
$savePath=$env:Path
try {
    New-Item -ItemType Directory -Path .obj -Force | Out-Null
    $env:Path="$compiler;$savePath"
    $env:LEAN_PATH=(@($paths)+@($shared,"$PSScriptRoot/.obj")) -join ';'
    $src="$Module.lean"
    $output=".obj/$Module.olean"
    $log="$Module.log"
    $record=".obj/$Module.json"
    $inputs=@($src)
    foreach ($line in (Get-Content -LiteralPath $src)) {
        if ($line -match '^import (\w+)$' -and (Test-Path ".obj/$($Matches[1]).olean")) {
            $inputs+=".obj/$($Matches[1]).olean"
        }
    }
    $hash=((Get-FileHash -LiteralPath $inputs).Hash -join ',')
    if (!$Force -and (Test-Path $output) -and (Test-Path $log) -and (Test-Path $record)) {
        $saved=Get-Content -LiteralPath $record -Raw | ConvertFrom-Json
        if ($saved.inputs -eq $hash -and $saved.output -eq (Get-FileHash -LiteralPath $output).Hash -and $saved.log -eq (Get-FileHash -LiteralPath $log).Hash) {
            Write-Host "Verified receipt $Module"
            return
        }
    }
    & $py -B "$home37/gate19.py" worker "$compiler/lean.exe" -j1 -M4600 --tstack=65536 -o $output $src *> $log
    $code=$LASTEXITCODE
    Get-Content $log
    if ($code -ne 0) { throw "Lean failure in $src" }
    if ($hash -ne ((Get-FileHash -LiteralPath $inputs).Hash -join ',')) { throw "Source or imports changed" }
    @{inputs=$hash;output=(Get-FileHash $output).Hash;log=(Get-FileHash $log).Hash} | ConvertTo-Json | Set-Content $record
} finally {
    $env:LEAN_PATH=$save
    $env:Path=$savePath
    Pop-Location
}
