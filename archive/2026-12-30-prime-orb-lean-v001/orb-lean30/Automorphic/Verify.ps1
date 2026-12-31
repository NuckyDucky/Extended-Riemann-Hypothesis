# Read-only check of the local evidence inventory. Never invokes a compiler.
param([string]$Run = 'Run6.log')
$ErrorActionPreference = 'Stop'
$root = (Resolve-Path "$PSScriptRoot/../../..").Path
$replay = "$root/work/grand-rh-staging/replay-244d6410ddc8"
$paper = "$root/work/orb-integrated30"
$tex = Get-Content "$paper/source/Automorphic.tex"
$anchors = @(Import-Csv "$paper/verification/Anchors.tsv" -Delimiter "`t" | Where-Object source -eq 'Automorphic.tex')
$rows = @(Import-Csv "$PSScriptRoot/Coverage.tsv" -Delimiter "`t")
if($rows.Count -ne 75 -or $anchors.Count -ne $rows.Count){throw 'Label count changed'}
foreach($row in $rows){
  $hit = @($anchors | Where-Object label -eq $row.Label)
  if($hit.Count -ne 1 -or $hit[0].number -ne $row.Number -or $hit[0].line -ne $row.Line -or !$tex[[int]$row.Line-1].Contains(('\label{'+$row.Label+'}'))){throw $row.Label}
}
if(($rows.Label | Sort-Object -Unique).Count -ne 75){throw 'Duplicate label'}
$archive = @(Import-Csv "$PSScriptRoot/Archive.csv")
$report = Get-Content "$replay/report.json" -Raw | ConvertFrom-Json
if($archive.Count -ne 48 -or $report.joint_import.returncode -ne 0){throw 'Archive count or joint import changed'}
foreach($record in $archive){
  $m=$record.Module
  if($report.modules.$m.sha256 -ne $record.SHA256 -or $report.modules.$m.status -ne 'passed' -or
    (Get-FileHash "$root/$($record.Archive)").Hash -ne $record.SHA256 -or
    (Get-FileHash "$replay/lib/$m.lean").Hash -ne $record.SHA256 -or
    (Get-FileHash "$replay/lib/$m.olean").Hash -ne $record.ObjectSHA256){throw $m}
}
$log = Get-Content "$PSScriptRoot/$Run"
$reports = @($log | Select-String 'depends on axioms:')
$names = @(Get-Content "$PSScriptRoot/Recovery.lean" | Select-String '^theorem (\S+)' | ForEach-Object {$_.Matches[0].Groups[1].Value})
foreach($name in $names){if(!($reports | Select-String -SimpleMatch ".$name' depends on axioms:")){throw $name}}
if($log[-1] -ne 'ExitCode=0' -or ($log | Select-String 'sorryAx|error:|warning:') -or
  ($reports | Select-String -NotMatch '\[propext, Classical.choice, Quot.sound\]$')){throw $Run}
"Verified $($rows.Count) paper labels, $($archive.Count) archived modules, $($names.Count) new theorem reports, $($reports.Count) total reports, $Run"
Get-FileHash "$PSScriptRoot/Recovery.lean","$PSScriptRoot/$Run","$PSScriptRoot/Coverage.tsv" | ForEach-Object {"$($_.Hash) $($_.Path)"}
