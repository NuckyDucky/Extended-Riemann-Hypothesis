param([string]$Tag,[string]$Actor,[string]$Project,[string]$Module,[string]$Name,[string]$Folder,[string]$Log,[string]$Supplier,[string]$Result,[string]$Next,[switch]$Support)
$ErrorActionPreference='Stop'
Set-Location $PSScriptRoot
$e='../../lean-research-engine'
$sha=(Get-FileHash "../$Folder/$Module.lean").Hash.ToLowerInvariant()
if (Select-String -Path "../$Folder/$Log" -Pattern 'sorryAx|error:|failed') {throw 'Check log'}
if (!(Select-String -Path "../$Folder/$Log" -SimpleMatch "'$Name' depends on axioms:")) {throw "Need axiom report for $Name"}
& "$e/Workflow.ps1" --project $Project --module $Module --name $Name --source-sha $sha > "$Tag-flow.json"
$flow=Get-Content "$Tag-flow.json" -Raw|ConvertFrom-Json
if ($flow.receipt.state -ne 'matched') {throw "Receipt mismatch $Name"}
$ev="work/ellipse-research31/$Folder/$Module.lean SHA256 $sha Lean 4.37 log $Log receipt $($flow.receipt.sha256)"
if (!$Support) {
  $claim=& "$e/research.ps1" priority claim ellipse30 --part $Tag --actor $Actor --effort medium|ConvertFrom-Json
  $a=$claim.assignment
  & "$e/research.ps1" priority handoff ellipse30 --actor $Actor --part $Tag --lease $a.lease --finding $Result --evidence $ev --next $Next --state review > "$Tag-hand.json"
}
$head=(& "$e/research.ps1" priority show ellipse30|ConvertFrom-Json).head
& "$e/research.ps1" priority attach ellipse30 --local --project $Project --module $Module --name $Name --source-sha $sha --expected $head --actor $Actor --tag $Tag --focus $Supplier --finding $Result --evidence $ev --next $Next > "$Tag-attach.json"
Get-Content "$Tag-attach.json"
