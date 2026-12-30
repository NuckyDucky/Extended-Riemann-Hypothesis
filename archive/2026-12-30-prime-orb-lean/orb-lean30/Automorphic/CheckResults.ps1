# Validate the final additional standalone checks and build the result-only index.
param([string]$LateRun)
$ErrorActionPreference='Stop'
$root=(Resolve-Path "$PSScriptRoot/../../..").Path
$source=Get-Content "$root/work/orb-integrated30/source/Automorphic.tex"
$rows=Import-Csv "$PSScriptRoot/Coverage.tsv" -Delimiter "`t"
$statements=Import-Csv "$PSScriptRoot/../Statements.tsv" -Delimiter "`t" | Where-Object source -eq 'Automorphic.tex'
if ($statements.Count -ne 24) { throw 'Paper result count changed' }
$logs=@{Reversal='Reversal-6.log';Fourier='Fourier-3.log'}
if ($LateRun) { $logs.Late=$LateRun }
if(Test-Path "$PSScriptRoot/AcceptedMinority.txt"){
  $logs.Minority=Get-Content "$PSScriptRoot/AcceptedMinority.txt" -First 1
}
foreach($name in @("Cauchy","Mixing","Probes","Family")){
  if(Test-Path "$PSScriptRoot/Accepted$name.txt"){$logs[$name]=Get-Content "$PSScriptRoot/Accepted$name.txt" -First 1}
}
foreach($key in $logs.Keys) {
  $run=$logs[$key]
  $log=Get-Content "$PSScriptRoot/$run"
  $lean=Get-Content "$PSScriptRoot/$key.lean"
  if($lean | Select-String '\b(admit|sorry|unsafe|native_decide|axiom)\b'){throw "Unsafe marker in $key"}
  if($log[-1] -ne 'ExitCode=0' -or ($log | Select-String 'sorryAx|error|warning:')){throw $run}
  $claims=$lean | Select-String '^#print axioms ' | ForEach-Object {($_ -split ' ')[2]}
  $reports=$log | Select-String 'depends on axioms:'
  if($claims.Count -ne $reports.Count -or ($reports | Select-String -NotMatch '\[propext, Classical.choice, Quot.sound\]$')){throw "Check axiom list in $run"}
  foreach($name in $claims){if(!($reports | Select-String -SimpleMatch ".$name' depends on axioms:")){throw "$run $name"}}
  "$key has $($reports.Count) reports"
  Get-FileHash "$PSScriptRoot/$key.lean","$PSScriptRoot/$run" | ForEach-Object {"$($_.Hash) $($_.Path)"}
}
$items=foreach($s in $statements){
  $r=@($rows | Where-Object Label -eq $s.label)
  if(!$s.label -and $s.number -eq '47.2'){
    if(!$source[1618].Contains('A library at minimum width')){throw 'Unlabelled statement mismatch'}
    $extra=Get-Content "$PSScriptRoot/Unlabelled.txt"
    $scope,$evidence=$extra.Split('|')
  }else{
    if($r.Count -ne 1 -or $r[0].Line -ne $s.first -or $r[0].Number -ne $s.number){throw $s.label}
    $scope=$r[0].Scope
    $evidence=$r[0].Evidence
  }
  [PSCustomObject]@{Number=$s.number;Label=$s.label;Source=$s.source;First=$s.first;Last=$s.last;Page=$s.page;Scope=$scope;Evidence=$evidence;StatementSHA=$s.statement_sha256}
}
$items | Export-Csv "$PSScriptRoot/Results.tsv" -Delimiter "`t" -UseQuotes AsNeeded
$items | Group-Object Scope | ForEach-Object {"$($_.Name) $($_.Count)"}





