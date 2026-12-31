# Read-only workflow and audits. Each module is gated by its own exact source hash.
$ErrorActionPreference = 'Stop'
$base = Split-Path -Parent $PSScriptRoot
$engine = Join-Path (Split-Path -Parent $base) 'lean-research-engine'
$ban = @('PhaseSigned29.WindowBound','PhaseTargets29.ArithmeticBound','PhaseSigned29.StrictSigned','AggregateReceiver.AggregateNoExcess','AggregateReceiver.zero_free_of_aggregate','AggregateReceiver.zero_free_of_aggregate_base','AggregateReceiver.zero_free_of_aggregate_galois')
$req = @{
 'mu_neg' = @('ActualGao31.flipped_at')
 'actual_inverse' = @('EllipseInverse30.signed_inverse','FieldTarget.CylinderThesis.Ellipse.Product.inverse')
 'difference' = @('FieldTarget.CylinderThesis.Ellipse.Product.eval_pow','FieldTarget.CylinderThesis.Ellipse.Product.inv_power','E31.Fold.count_power')
 'prime_power' = @('E31.Fold.difference','E31.Fold.actual_inverse')
 'formula' = @('E31.Fold.prime_power','E31.Fold.folded_mult','E31.Fold.count_mul')
 'Lambda_power' = @('EllipseInverse30.weighted_power')
 'log_formula' = @('E31.Fold.formula','E31.Fold.log_fold')
 'weighted_power' = @('E31.Fold.difference')
 'block_log' = @('E31.Fold.block_at','E31.Fold.log_fold')
 'off_power' = @('Scott.EllipseLog.composite_zero','E31.Fold.actual_inverse')
 'together' = @('E31.Fold.read','E31.Fold.off_power')
 'generator' = @('E31.Fold.together','E31.Fold.formula')
 'even_total' = @('E31.Fold.together','E31.Fold.block_at')
 'contrast' = @('EllipseInverse30.at_23','EllipseInverse30.mass_log','EllipseInverse30.regular_log')
 'prime_test' = @('E31.Fold.contrast','E31.Fold.turn_read','Scott.EllipseLog.composite_zero','E31.Fold.mu_one')
}
foreach ($d in 'fold','fold-read') {
 $dir = Join-Path $base $d
 $rec = Get-Content (Join-Path $dir 'Receipts.json') -Raw | ConvertFrom-Json
 $m = $rec.Receipt.module
 $src = Join-Path $dir "$m.lean"
 if ((Get-FileHash -LiteralPath $src).Hash -ne $rec.Receipt.sha256) {throw "$m source mismatch"}
 $oleandir = Join-Path (Split-Path -Parent (Split-Path -Parent $base)) $rec.Directory
 if ((Get-FileHash -LiteralPath (Join-Path $oleandir "$m.olean")).Hash -ne $rec.Receipt.parts."$m.olean") {throw "$m object mismatch"}
 $lib = Get-Content (Join-Path $dir 'Libs.json') -Raw | ConvertFrom-Json
 if (($lib -join '|') -ne ($rec.Receipt.libraries -join '|')) {throw "$m ordered library mismatch"}
 $proj = ((Get-Content (Join-Path $dir 'status.json') -Raw|ConvertFrom-Json).projects)[0].project
 $names = @(Get-Content $src | Select-String '^#print axioms ' | ForEach-Object {$_.Line.Replace('#print axioms ','')})
 $flow = & (Join-Path $engine 'Workflow.ps1') --project $proj --module $m --name $names[-1] --source-sha $rec.Receipt.sha256 | ConvertFrom-Json
 $flow|ConvertTo-Json -Depth 14 | Set-Content (Join-Path $dir 'Workflow.json')
 if (-not $flow.safe_to_start_audit) {
    Write-Output "$m pending: $($flow.next_action)"
    continue
 }
 $log = Join-Path $dir 'FullAudits.json'
 if (Test-Path -LiteralPath $log) {
    $old = Get-Content $log -Raw|ConvertFrom-Json
    if (($old.Count -eq $names.Count) -and ($old[0].revision -eq $flow.loaded.revision)) {Write-Output "$m already audited at $($flow.loaded.revision)"; continue}
 }
 $rows = foreach($name in $names) {
    $tail = $name.Split('.')[-1]
    $argsList = @('audit',$name,'--label',$flow.loaded.label,'--scope','full','--brief','--forbid')+$ban
    if ($req.ContainsKey($tail)) {$argsList+=@('--require')+$req[$tail]}
    $r = & (Join-Path $engine 'research.ps1') @argsList | ConvertFrom-Json
    if ($r.revision -ne $flow.loaded.revision -or $r.graph_sha256 -ne $flow.graph.sha256 -or -not $r.graph_complete -or $r.missing_count -ne 0 -or
        $r.graph_axiom_policy -ne 'pass' -or $r.forbidden_status -ne 'absent_in_graph' -or ($req.ContainsKey($tail) -and $r.required_status -ne 'found')) {throw "Audit requires inspection for $name"}
    $r
 }
 $rows|ConvertTo-Json -Depth 18|Set-Content $log
 Write-Output "$m completed $($rows.Count) declarations at $($flow.loaded.revision)"
}

