$ErrorActionPreference='Stop'
$f=@('sorryAx','PhaseSigned29.WindowBound','PhaseSigned29.StrictSigned','AggregateReceiver.AggregateNoExcess','PhaseTargets29.ArithmeticBound')
foreach($t in @('periodic_sharp','periodic_uniform','periodic_pairs','periodic_asymptotic','sharp_at_start')) {
    $p='diagonal'
    $m='Diagonal31'
    $r=@('E31.diagonal_exact','E31.j_zero','E31.j_bound','E31.j_cancel_three','E31.survivors_card','E31.row_shell')
    if($t -eq 'sharp_at_start') {
        $p='equality'
        $m='SharpEquality31'
        $r=@('E31.prefix_five','E31.rows_generic','E31.row_shell')
    }
    $links=Get-Content "$PSScriptRoot/$p/LoadedLinks.json" -Raw | ConvertFrom-Json
    $label='lib-'+$links.project
    $out="$PSScriptRoot/$p/$t-audit.json"
    $raw=& "$PSScriptRoot/../../lean-research-engine/research.ps1" audit "E31.$t" --label $label --module $m --scope full --max-nodes 120000 --depth 240 --require @r --forbid @f --brief
    $data=$raw | ConvertFrom-Json
    if ($data.revision -ne $links.revision -or !$data.graph_complete -or $data.required_status -ne 'found' -or $data.forbidden_status -ne 'absent_in_graph' -or $data.graph_axiom_policy -ne 'pass') {throw "Unexpected graph or verdict $t"}
    $raw | Set-Content $out
    $data | Select-Object name,reached,missing_count,graph_axiom_policy
}
