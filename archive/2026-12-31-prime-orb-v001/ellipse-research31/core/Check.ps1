param([string]$Log)
$ErrorActionPreference="Stop"
Set-Location $PSScriptRoot
& "$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe" -B Assemble.py
if ($LASTEXITCODE) {throw 'Assembly failed'}
$libs=@((Get-Content ../crt/Links.json -Raw|ConvertFrom-Json).project_libs)+@(Get-Content ../../ellipse-inverse30/Libs.json -Raw|ConvertFrom-Json)
$libs|ConvertTo-Json|Set-Content Libs.json
& ../../../L37/Check-SharedLean.ps1 -Source Sharp31.lean -ProjectLib $libs *> $Log
Get-Content $Log -Tail 16
