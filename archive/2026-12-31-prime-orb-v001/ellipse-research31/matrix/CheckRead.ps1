param(
  [Parameter(Mandatory)][string]$Tag,
  [Parameter(Mandatory)][string]$Project,
  [Parameter(Mandatory)][string]$Source,
  [Parameter(Mandatory)][string]$Name,
  [Parameter(Mandatory)][string[]]$Require,
  [string]$Proposal
)
$ErrorActionPreference='Stop'
Push-Location $PSScriptRoot
try {
  $eng='../../lean-research-engine'
  $mod=[IO.Path]::GetFileNameWithoutExtension($Source)
  $sha=(Get-FileHash -LiteralPath "../$Source").Hash.ToLowerInvariant()
  $forbid=@((Get-Content '../review/SharpDry.json' -Raw|ConvertFrom-Json).forbid)
  & "$eng/Workflow.ps1" --project $Project --module $mod --name $Name --source-sha $sha > "$Tag-workflow.json"
  $w=Get-Content "$Tag-workflow.json" -Raw|ConvertFrom-Json
  if(!$w.safe_to_start_audit) { "$Tag $($w.state) $($w.inventory.reason) $($w.next_action)"; return }
  if($w.source_sha256 -ne $sha -or $w.receipt.state -ne 'matched' -or $w.project -ne $Project -or $w.module -ne $mod){throw 'Source or project mismatch'}
  & "$eng/research.ps1" audit $Name --label $w.loaded.label --module $mod --scope full --max-nodes 240000 --depth 240 --require @Require --forbid @forbid --brief > "$Tag-audit.json"
  $a=Get-Content "$Tag-audit.json" -Raw|ConvertFrom-Json
  if(!$a.graph_complete -or $a.missing_count -ne 0 -or $a.truncated -or $a.revision -ne $w.loaded.revision -or $a.graph_sha256 -ne $w.graph.sha256 -or $a.axiom_policy -ne 'pass' -or $a.graph_axiom_policy -ne 'pass' -or $a.forbidden_status -notin @('unreachable','absent_in_graph') -or $a.required_status -ne 'found'){throw "Audit incomplete $Tag $($a.reached) $($a.required_status) $($a.forbidden_status)"}
  "$Tag passed $($a.reached) dependencies, $($a.missing_count) missing"
  if(!$Proposal){return}
  & "$eng/research.ps1" names $Name --links > "$Tag-names.json"
  $r=Get-Content "$Tag-names.json" -Raw|ConvertFrom-Json
  if($r.active_count -ne 1 -or $r.review.head -ne 'new'){"$Tag already reviewed or has multiple active copies";return}
  $p=@($r.items|Where-Object {$_.active -and $_.id -eq $w.selection.id -and $_.revision -eq $a.revision -and $_.label -eq $w.loaded.label -and $_.module -eq $mod})
  if($p.Count -ne 1 -or (Get-FileHash "../$Source").Hash.ToLowerInvariant() -ne $sha){throw 'Target changed'}
  & "$eng/research.ps1" name-record $Name propose --ref $p[0].ref --expected $r.review.head --actor carl-ellipse31 --reason "Full graph audit $($a.graph_sha256), $($a.reached) dependencies, zero missing. $Proposal" > "$Tag-proposal.json"
  "$Tag proposal recorded for $($p[0].ref)"
} finally {Pop-Location}
