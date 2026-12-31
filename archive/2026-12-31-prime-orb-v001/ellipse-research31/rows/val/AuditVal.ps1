$ErrorActionPreference='Stop'
$f=@('sorryAx','PhaseSigned29.WindowBound','PhaseSigned29.StrictSigned','AggregateReceiver.AggregateNoExcess','PhaseTargets29.ArithmeticBound')
$tables=@(
  @('narrow','NarrowFork31','E31.DirectForcing.class_fork',@('E31.DirectForcing.minimal_bad','E31.DirectForcing.parity_fork','E31.DirectForcing.primitive_fork','E31.DirectForcing.force','E31.ValWitness.exists_prime','Nat.multiplicity_pow_sub_pow')),
  @('narrow','NarrowFork31','E31.DirectForcing.bad_forces',@('E31.DirectForcing.force','E31.DirectForcing.blocked_sign','E31.ValWitness.exists_prime','Nat.multiplicity_pow_sub_pow')),
  @('narrow','NarrowFork31','E31.DirectForcing.exceptional_free',@('E31.DirectForcing.class_fork')),
  @('three','PrimeRule31','E31.DirectForcing.full_exclusions',@('E31.DirectForcing.no_three','E31.DirectForcing.prime_rule','E31.DirectForcing.no_four','E31.DirectForcing.no_ten','E31.DirectForcing.no_eleven','E31.DirectForcing.not_ramified')),
  @('three','PrimeRule31','E31.DirectForcing.prime_rule',@('E31.DirectForcing.good_sign','E31.DirectForcing.force','E31.ValWitness.exists_prime')),
  @('three','PrimeRule31','E31.DirectForcing.no_three',@('E31.DirectForcing.prime_rule','E31.DirectForcing.good_top')),
  @('direct','DirectDescent31','E31.DirectForcing.exclusions',@('E31.DirectForcing.next_inert','E31.DirectForcing.only89','E31.DirectForcing.factor_check','E31.DirectForcing.witness979','E31.DirectForcing.no_four','E31.DirectForcing.no_eleven','E31.ValWitness.exists_prime','Nat.multiplicity_pow_sub_pow','FieldTarget.CylinderThesis.Ellipse.inert_counts','FieldTarget.CylinderThesis.Ellipse.overlap_count')),
  @('direct','DirectDescent31','E31.DirectForcing.no_eleven',@('E31.DirectForcing.next_inert','E31.DirectForcing.only89','E31.DirectForcing.factor_check','E31.DirectForcing.witness979','E31.ValWitness.exists_prime','Nat.multiplicity_pow_sub_pow')),
  @('direct','DirectDescent31','E31.DirectForcing.no_four',@('E31.DirectForcing.no_eleven','E31.DirectForcing.force')),
  @('.','Forced31','E31.Forced.blocked_forces',@('E31.Orbit.obstruction_iff','E31.Forced.inert_even','E31.Pair.mass_zero','E31.ValWitness.exists_prime','Nat.multiplicity_pow_sub_pow')),
  @('primitive','Primitive31','E31.Forced.minimal_bad',@('E31.Forced.parity_fork','E31.Forced.primitive_fork','E31.Forced.force','E31.ValWitness.exists_prime','Nat.multiplicity_pow_sub_pow'))
)
foreach($row in $tables) {
    $folder,$m,$t,$r=$row
    $p=Join-Path $PSScriptRoot $folder
    $w=Get-Content "$p/Workflow.json" -Raw | ConvertFrom-Json
    if ($w.state -ne 'complete') {Write-Host "Skipping $m (workflow $($w.state))"; continue}
    $links=Get-Content "$p/LoadedLinks.json" -Raw | ConvertFrom-Json
    $label='lib-'+$links.project
    $out="$p/$($t.Split('.')[-1])-audit.json"
    $raw=& "$PSScriptRoot/../../../lean-research-engine/research.ps1" audit $t --label $label --module $m --scope full --max-nodes 120000 --depth 240 --require @r --forbid @f --brief
    $data=$raw | ConvertFrom-Json
    if ($data.revision -ne $links.revision -or !$data.graph_complete -or $data.required_status -ne 'found' -or $data.forbidden_status -ne 'absent_in_graph' -or $data.graph_axiom_policy -ne 'pass') {throw "Unexpected graph or verdict $t"}
    $raw | Set-Content $out
    $data | Select-Object name,reached,missing_count,graph_axiom_policy
}
