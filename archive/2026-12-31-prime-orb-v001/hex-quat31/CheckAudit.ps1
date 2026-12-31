# Query the existing monitor and check only the exact captured sources.
# No proof compilation, re-registration or queue changes.
$ErrorActionPreference='Stop'
$engine=Join-Path (Split-Path $PSScriptRoot) 'lean-research-engine'
function Test-SpinDependency {
    param($Folder,$Library,$Spec)
    $opts=@('audit',$Spec.Name,'--scope','full','--brief','--label',$Library.loaded.label,
            '--max-nodes','300000','--forbid','sorryAx')
    if($Spec.Need){$opts+=@('--require')+$Spec.Need}
    $res=& "$engine/research.ps1" @opts
    $graph=$res|ConvertFrom-Json
    if($graph.revision -ne $Library.loaded.revision -or $graph.graph_sha256 -ne $Library.graph.sha256 -or
       !$graph.graph_complete -or $graph.truncated -or $graph.missing_count -ne 0 -or
       $graph.graph_axiom_policy -ne 'pass' -or $graph.forbidden_hits -or
       ($Spec.Need -and $graph.required_status -ne 'found')) {throw "Incomplete or mismatched audit of $($Spec.Name)"}
    $res|Set-Content -LiteralPath (Join-Path $Folder ($Spec.Out+'Audit.json')) -Encoding utf8
    Write-Output "$($Spec.Name) audited across $($graph.reached) names"
}
foreach($folder in @($PSScriptRoot,(Join-Path $PSScriptRoot 'pivot'))){
    $path=Join-Path $folder 'Workflow.json'
    $prev=Get-Content -LiteralPath $path -Raw|ConvertFrom-Json
    $src=Join-Path $folder ($prev.module+'.lean')
    if((Get-FileHash $src).Hash -ne $prev.source_sha256){throw "Source changed in $folder"}
    $json=& "$engine/Workflow.ps1" --project $prev.project --module $prev.module --name $prev.name --source-sha $prev.source_sha256
    $w=$json|ConvertFrom-Json
    if($w.receipt.sha256 -ne $prev.receipt.sha256 -or $w.receipt.state -ne 'matched'){throw 'Receipt changed'}
    if(!$w.safe_to_start_audit){
        if(!$prev.safe_to_start_audit){$json|Set-Content $path -Encoding utf8}
        Write-Output "$($w.module) $($w.inventory.reason) $($w.graph.state)"
        continue
    }
    if($prev.safe_to_start_audit -and $prev.loaded.revision -ne $w.loaded.revision){throw 'Review new revision separately'}
    $json|Set-Content $path -Encoding utf8
    $p=& "$engine/Link-Proof.ps1" -Project $w.project -Module $w.module -Revision $w.loaded.revision
    $p|Set-Content -LiteralPath (Join-Path $folder 'Pin.json') -Encoding utf8
    if($w.module -eq 'SpinGrid31'){
        Test-SpinDependency $folder $w @{Name='SuperZeta.SpinGrid31.paint_clocks'; Out='Paint'; Need=@(
          'OrbAudit.PiPaint.injective','OrbTwin.e_distinct','SuperZeta.RawHankel31.raw_limit',
          'SuperZeta.SpinGrid31.oriented','SuperZeta.MellinCylinderRotation.recovered_radius_strip')}
        Test-SpinDependency $folder $w @{Name='SuperZeta.SpinGrid31.identifies'; Out='Rate'; Need=@(
          'SuperZeta.SpinGrid31.unique_rate','SuperZeta.RawHankel31.raw_limit')}
        Test-SpinDependency $folder $w @{Name='SuperZeta.SpinGrid31.measured_paint'; Out='Odd'; Need=@(
          'SuperZeta.SpinGrid31.odd_eq','SuperZeta.SpinGrid31.oriented')}
    }else{
        Test-SpinDependency $folder $w @{Name='QuaternionPivot31.untwist'; Out='Undo'; Need=@('QuaternionPivot31.rotate_re')}
        Test-SpinDependency $folder $w @{Name='QuaternionPivot31.either_chart'; Out='Chart'; Need=@('QuaternionPivot31.ordered')}
    }
}
