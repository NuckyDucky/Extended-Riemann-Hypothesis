$ErrorActionPreference='Stop'
$f=@('sorryAx','PhaseSigned29.WindowBound','PhaseSigned29.StrictSigned','AggregateReceiver.AggregateNoExcess','PhaseTargets29.ArithmeticBound')
foreach($t in @('actual_counts','paired_residue','ramified_missing','ramified_pair','paired_cycle','missing_count')) {
    $p=$PSScriptRoot
    $m='Orbit31'
    $r=@('E31.Orbit.missing_of_nonsquare')
    if($t -in @('actual_counts','paired_residue','paired_cycle','missing_count')) {
        $r+=@('E31.Orbit.obstruction_iff','E31.Orbit.blocked_missing')
    }
    if($t -in @('ramified_missing','ramified_pair','paired_cycle','missing_count')) {
        $r+=@('E31.Orbit.lift23','E31.Orbit.strip','FieldTarget.CylinderThesis.Ellipse.counts23')
    }
    if($t -in @('paired_cycle','missing_count')) {
        $p=Join-Path $p 'half'
        $m='OrbitHalf31'
    }
    if ($t -eq 'missing_count') { $r+=@('E31.Orbit.layer_half') }
    $links=Get-Content "$p/LoadedLinks.json" -Raw | ConvertFrom-Json
    $label='lib-'+$links.project
    $out="$p/$t-audit.json"
    $raw=& "$PSScriptRoot/../../../lean-research-engine/research.ps1" audit "E31.Orbit.$t" --label $label --module $m --scope full --max-nodes 120000 --depth 240 --require @r --forbid @f --brief
    $data=$raw | ConvertFrom-Json
    if ($data.revision -ne $links.revision -or !$data.graph_complete -or $data.required_status -ne 'found' -or $data.forbidden_status -ne 'absent_in_graph' -or $data.graph_axiom_policy -ne 'pass') {throw "Unexpected graph or verdict $t"}
    $raw | Set-Content $out
    $data | Select-Object name,reached,missing_count,graph_axiom_policy
}
