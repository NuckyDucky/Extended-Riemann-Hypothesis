$p='work/orb-lean30/Volume'
$actual=Import-Csv "$p/Ledger.tsv" -Delimiter "`t"
$expect=Import-Csv work/orb-lean30/Statements.tsv -Delimiter "`t" | Where-Object {$_.part -eq 'II' -and $_.paper_result -eq 1}
if($actual.Count -ne 19 -or (Compare-Object $actual.number $expect.number)){throw 'numbers'}
$reports=Get-Content "work/prime-orb-paper-next/evidence/OrbTurnCap-02.log","work/prime-orb-paper-next/evidence/OrbVolumePrice-03.log","work/orb-turn-free29/TurnClass-2.log","work/orb-turn-free29/TurnCells-3.log","$p/run13.log","$p/rad2.log","$p/supp2.log","work/orb-turn-free29/TurnMoving-1.log","work/orb-phase2-29/simultaneous/primes/PrimeOrbRotation29-2.log","work/orb-phase2-29/simultaneous/primes/PrimeOrbRotationLimits29-2.log"
Import-Csv "$p/AdditionalReceipts.tsv" -Delimiter "`t" | ForEach-Object {
if((Get-FileHash "$p/$($_.Module).lean").Hash -ne $_.SHA){throw $_.Module}
if((Get-FileHash "$p/$($_.Log)").Hash -ne $_.LogSHA){throw $_.Log}
$reports+=Get-Content "$p/$($_.Log)"
}
foreach($row in $actual){
foreach($decl in $row.declarations.Split(',')){if($decl -ne '-' -and $reports -cnotcontains "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]"){throw $decl}}
foreach($src in $row.source.Split(',')){if($src -ne '-' -and !(Test-Path "$p/$src")){throw $src}}
}
'19 rows, 19 statement IDs, declarations present with standard axiom prints'
$actual|Group-Object scope|Select-Object Count,Name
