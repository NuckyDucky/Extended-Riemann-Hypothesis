# Regenerate label and statement ledgers after the successful shared check.
param([Parameter(Mandatory=$true)][string]$LateRun)
$ErrorActionPreference='Stop'
$base=$PSScriptRoot
& "$base/CheckResults.ps1" -LateRun $LateRun | Out-Null
$rows=Import-Csv "$base/Coverage.tsv" -Delimiter "`t"
function Set-LabelEvidence([string]$suffix,[string]$scope,[string]$detail){
  $row=@($rows | Where-Object Label -eq ("Automorphic-"+$suffix))
  if($row.Count -ne 1){throw "Missing label $suffix"}
  $row[0].Scope=$scope
  $row[0].Evidence=$detail
}
Set-LabelEvidence 'finite' 'Index' 'See blockthm and lp. Analytic envelope estimates remain written.'
Set-LabelEvidence 'blockthm' 'Partial' 'Late:84 residue_floor and :383 rate_of_poles give the limit under OuterInput and PoleInput (uniform upper envelope and finite residue model plus error). :408 late_iff gives the late criterion for radius one. Still need actual meromorphic and arithmetic estimates, compact minimization, and the zero-to-radius argument.'
Set-LabelEvidence 'block' 'Partial' 'Late:524 filtered and :553 perturb give coefficient control for moving roots and input changes on the finite band. Need the arithmetic error size and a mesh construction.'
Set-LabelEvidence 'residueblock' 'Partial' 'Late:31 isolate, :49 control, :84 residue_floor. Fixed row isolates a chosen pole with the other poles included and a constant before the moving roots. The contour-derived remainder is input.'
Set-LabelEvidence 'basis' 'Partial' 'Rows:70 expansion, :255 rows and :294 pairedRead connect all nonempty actual matrix words to an integral leading row plus twice a parity-correct polynomial. Late:501 independence and :872 balanced_zero. Still need assembly of balanced specialization, rational spanning and the chosen row permutation.'
Set-LabelEvidence 'levels' 'Exact' 'Late:1070 OrbLevels.filtered_level and :1093 minimum_bill prove the product and infinite tariff infimum for the actual polynomial recursion with nonnegative extended-real tariffs and every positive branching schedule. Real finite dyadic sum of equation 249. The circle integral identity is unnecessary here.'
Set-LabelEvidence 'rec' 'Exact' 'Late:1026 G, :1028 scatter, :1065 L, :1066 U implement the polynomial recursion. :1031 scatter_degree and :1044 scatter_energy use the block separation.'
Set-LabelEvidence 'dyadic' 'Exact' 'Fourier:40 moment, :53 weight and :66 energy. Arbitrary complex coefficients on any finite subset of the natural numbers. Complex-valued probability circle average of the embedded real integrand.'
Set-LabelEvidence 'white' 'Partial' 'RecursiveBudget:21 whiten gives the real finite recurrence. Late:1044 scatter_energy applied to shifted copies of X−2 gives the real discrete whitening mechanism. Complex integral identification remains separate.'
if (Test-Path "$base/AcceptedMinority.txt") {
  function Get-MinorityLine ([string]$name) {
    $found=@(Select-String -Path "$base/Minority.lean" -Pattern "^theorem $name ")
    if ($found.Count -ne 1) {throw "$name missing or duplicated"}
    return $found[0].LineNumber
  }
  Set-LabelEvidence 'basis' 'Exact' "Minority:$(Get-MinorityLine basis) OrbRows.basis for every positive length and every selection of one word per minority count. Actual complex matrices with c+d=cd=zu=1. At :$(Get-MinorityLine phase_basis) phase_basis takes c=exp(−iπ/3) and z of modulus one. Lines $(Get-MinorityLine expansion), $(Get-MinorityLine rows), $(Get-MinorityLine pairedRead) give the integral polynomial. Lines $(Get-MinorityLine atOriginVal) and $(Get-MinorityLine normalize) divide the balanced row. Lines $(Get-MinorityLine in_span) and $(Get-MinorityLine independent) handle parity and rational independence."
  Set-LabelEvidence 'white' 'Exact' "Minority:$(Get-MinorityLine parseval) OrbWhite.parseval and :$(Get-MinorityLine cancel) cancel, :$(Get-MinorityLine white) white. Arbitrary finite complex polynomial, no normalization required. :$(Get-MinorityLine bounds) proves the 1/3 and 3 weight bounds."
  Set-LabelEvidence 'towercrit' 'Partial' "Cylinder:63 vanishes, :83 criterion and :195 tower_criterion under TowerEstimates. Minority:$(Get-MinorityLine tower) OrbTowerRate.tower supplies the sharp log H(B) limit with a common summable H(B) envelope and fixed positive displacement rates. Theorem cost_summable at :$(Get-MinorityLine cost_summable) checks the specific dyadic majorant series. Need the actual analytic estimates from the paper's inputs."
}

. "$base/AnalyticRows.ps1" 
$rows | Export-Csv "$base/Coverage.tsv" -Delimiter "`t" -UseQuotes AsNeeded
$rows | ForEach-Object {($_.Label -replace '^Automorphic-','')+'|'+$_.Scope+'|'+$_.Evidence} | Set-Content "$base/Scope.txt"
'Exact|Late:589-614 nonempty cubic words, width, weight, safe interiors. :742 walk, :770 Library, :775 optimum, :786 minimum_width. H=(m+1)/2, a=sqrt(H−1)+1 and b=(H−1)/a+1 with natural division and integer square root. Includes the exact size cap and both lower bounds.' | Set-Content "$base/Unlabelled.txt"
& "$base/Verify.ps1" | Set-Content "$base/Verified.txt"
& "$base/CheckResults.ps1" -LateRun $LateRun | Tee-Object "$base/ExtraChecks.txt"








& "$base/Ledger.ps1"
