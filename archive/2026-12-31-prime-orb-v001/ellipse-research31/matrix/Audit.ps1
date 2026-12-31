param([string]$Tag,[string[]]$Require,[string]$RootName,[switch]$Apply)
$ErrorActionPreference='Stop'
Push-Location $PSScriptRoot
try {
$e='../../lean-research-engine'
$base=if($Tag -eq 'inverse'){'../Flow.json'}else{"$Tag-flow.json"}
$f=Get-Content $base -Raw|ConvertFrom-Json
if(!$RootName){$RootName=$f.name}
$stem=if($RootName -eq $f.name){$Tag}else{$RootName}
& "$e/Workflow.ps1" --project $f.project --module $f.module --name $RootName --source-sha $f.source_sha256 > "$stem-latest.json"
$r=Get-Content "$stem-latest.json" -Raw|ConvertFrom-Json
if(!$r.safe_to_start_audit){ "$Tag $($r.state) $($r.inventory.reason) $($r.inventory.error)"; return }
$forbidden=@((Get-Content ../review/SharpDry.json -Raw|ConvertFrom-Json).forbid)
if ($forbidden.Count -lt 5){throw 'forbidden list'}
& "$e/research.ps1" audit $RootName --label $r.loaded.label --module $f.module --scope full --max-nodes 120000 --depth 240 --require @Require --forbid @forbidden --brief > "$stem-full.json"
$g=Get-Content "$stem-full.json" -Raw|ConvertFrom-Json
$g|Select-Object name,reached,graph_complete,required_status,forbidden_status,missing_count,graph_axiom_policy|Format-List
if($g.revision -ne $r.loaded.revision -or !$g.graph_complete -or $g.missing_count -or $g.required_status -ne 'found' -or $g.forbidden_status -notin @('unreachable','absent_in_graph') -or $g.graph_axiom_policy -ne 'pass' -or $g.axiom_policy -ne 'pass'){throw "Review graph $stem"}
if($stem -ne $Tag){return}
$mode=if($Apply){'--apply'}else{'--audit'}
$suffix=if($Apply){'applied'}else{'dry'}
& "$e/research.ps1" priority finish ellipse30 --tag $Tag $mode --actor carl-ellipse31 --require @Require --forbid @forbidden > "$Tag-$suffix.json"
(Get-Content "$Tag-$suffix.json" -Raw|ConvertFrom-Json).items|Select-Object tag,state,reason,ref
} finally {Pop-Location}
