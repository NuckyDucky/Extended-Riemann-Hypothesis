$ErrorActionPreference='Stop'
Push-Location (Join-Path $PSScriptRoot '../../lean-research-engine')
try {
$p='../ellipse-research31/exclusive'
$sha=(Get-FileHash "$p/Exclusive31.lean").Hash.ToLowerInvariant()
$f=./Workflow.ps1 --project exclusive-4b9ea63c1b --module Exclusive31 --name E31.Exclusive.boolean_product --source-sha $sha
$r=$f|ConvertFrom-Json
if($r.state -ne 'complete') { $r.graph|ConvertTo-Json -Depth 4; return }
if($r.loaded.revision -ne (Get-Content "$p/Loaded.json"|ConvertFrom-Json).revision){throw "Loaded pin differs"}
$f > "$p/GraphReady.json"
$label='lib-exclusive-4b9ea63c1b'
./research.ps1 audit E31.Exclusive.boolean_extract --label $label --scope project --require E31.Exclusive.extract E31.Exclusive.single_hit --brief > "$p/Local.json"
foreach ($name in @('boolean_product','boolean_extract','unique_quotient')){
$req=@('E31.Exclusive.single_hit','E31.Double.classify','E31.Double.only_A','E31.Double.only_B','FieldTarget.CylinderThesis.Ellipse.Product.multiplicative')
if ($name -ne 'boolean_product'){$req+=@('E31.Exclusive.extract','ArithmeticFunction.isUnit_iff_isUnit_apply_one')}
if ($name -eq 'unique_quotient'){$req+=@('E31.Exclusive.boolean_product','E31.Exclusive.boolean_extract')}
./research.ps1 audit "E31.Exclusive.$name" --label $label --scope full --trace-inputs --require @req --forbid sorryAx PhaseSigned29.WindowBound PhaseSigned29.ArithmeticBound FieldTarget.CylinderThesis.AggregateNoExcess StrictSigned --max-nodes 350000 --brief > "$p/$name.json"
Get-Content "$p/$name.json" | ConvertFrom-Json | Select-Object name,flags,graph_complete,required_status,forbidden_status,graph_axiom_policy,missing_count,reached,required_hits|ConvertTo-Json
}
./research.ps1 compare E31.Exclusive.boolean_product E31.Exclusive.boolean_extract --label $label --max-nodes 350000 --limit 30 > "$p/Compare.json"
Set-Location $p; & "$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe" -B Evidence.py > Evidence.json; if($LASTEXITCODE -ne 0){throw "Evidence check failed"}; Get-Content Evidence.json | Select-Object -Last 15
} finally { Pop-Location }
