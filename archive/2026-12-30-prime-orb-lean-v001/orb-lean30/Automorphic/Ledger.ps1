# Gather accepted application names and retain the latest checked fallback.
$ErrorActionPreference='Stop'
$D=$PSScriptRoot
$refs=@{
'39.1'='GrandRH.PrimeSupport.support_iff,GrandRH.PrimeSupport.exact_roundtrip,GrandRH.PrimeSupport.prefix_real|Recovery.lean|Normalized arithmetic functions have the prime-power support converse, exact array round trip and real prefix recovery.'
'39.2'='GrandRH.PrimeSupport.channel_product,GrandRH.PrimeSupport.channel_inverse|Recovery.lean|The logarithmic derivative sends convolution to addition and inversion to negation without requiring multiplicativity.'
'41.1'='GrandRH.Disk.log_test|Recovery.lean|The analytic disk criterion uses a nonzero center and the coefficient test on the disk.'
'41.2'='GrandRH.Disk.riemann_iff,GrandRH.Disk.dirichlet_iff|Recovery.lean|Checks both disk criteria with the Dirichlet statement via primitive nonprincipal characters.'
'41.3'='GrandRH.Standard.all_ranks|Recovery.lean|The catalogue argument requires supplied edge regularity, safety and Euler inputs for every member.'
'42.1'='OrbBlock.rate_of_poles,OrbBlock.late_iff|Late.lean|Checks the rate from a uniform outer bound and an isolated pole model with moving roots and remainder, leaving meromorphic and arithmetic estimates and identification of the radius.'
'42.2'='-|-|The rational probe minimization and rounded exponent transfer remain to be checked.'
'43.1'='DeltaEnergy.complex_terminal|Recovery.lean|Complex terminal telescoping is verified for finite data.'
'43.2'='-|-|The explicit formula, unconditional growth and multiplicity asymptotic are outstanding in this review.'
'44.1'='GrandRH.Nesting.stopped|Recovery.lean|The finite stopped sum is verified, leaving the analytic implications.'
'44.2'='-|-|The local estimate to uniform smoothing implication is under review.'
'44.3'='-|-|The existence and rates for a common mixing sequence are under review.'
'45.1'='DeltaTower.kernel,DeltaTower.allDegrees|Recovery.lean|The exact tower kernel and all degrees use shifted index j+1.'
'45.2'='OrbTowerRate.tower,OrbTowerRate.cost_summable,GrandRH.Cylinder.tower_criterion|Minority.lean,Recovery.lean|The limit and criterion need a summable uniform majorant, individual positive rates and the tower estimates.'
'45.3'='-|-|DottieMajorant supplies binomial, dimension and pole algebra, leaving the analytic upper estimate.'
'46.1'='OrbRows.phase_basis,OrbRows.basis|Minority.lean|Every positive length and choice of representatives gives the stated real-phase basis and equality of rational spans.'
'47.1'='GrandRH.Alphabet.sharp,GrandRH.Alphabet.count_paths,GrandRH.Alphabet.two_slots|Recovery.lean|Checks the sharp count and slot construction at all stated lengths and multiplicities.'
'47.2'='OrbLibrary.minimum_width,OrbLibrary.optimum|Late.lean|Checks the nonempty word library optimum, width, safe transitions and lower bounds.'
'48.1'='OrbReversal.persistent,OrbReversal.odd_choice,OrbReversal.alternating_growth|Reversal.lean|Checks the persistent and odd reversals with equal counts and the growth separation.'
'49.1'='OrbLevels.filtered_level,OrbLevels.minimum_bill|Late.lean|The recursively filtered level has the stated exact energy and minimum bill including infinite tariffs.'
}
if(Test-Path "$D/AcceptedCauchy.txt"){
  $refs['43.1']='OrbPrefix.complex_prefix,OrbPrefix.box_terminal|Cauchy.lean|Both transform identities hold for arbitrary finite complex measures, with the exact box cutoff and final atom in the arithmetic sum.'
  $refs['44.1']='OrbSmooth.stopped_summable,GrandRH.Nesting.stopped|Cauchy.lean,Recovery.lean|The integer local bound alone gives the prescribed stopped series convergence, leaving the forward Laplace continuation and pole argument.'
  $refs['44.2']='OrbSmooth.smoothing_unit,OrbTilt.uniform_box|Cauchy.lean|Uniform squared Cauchy bound for N≥3 from the integer local estimate on any locally integrable complex density on the positive half-line, with normalization absorbed in the density and transform.'
  $refs['45.3']='OrbTilt.strip_integral,OrbSaving.region,OrbSaving.saving|Cauchy.lean|The uniform tilted strip, conditional distance estimate and cube-root saving constant are verified, leaving the analytic weighted zero and remainder bounds.'
}
if(Test-Path "$D/AcceptedMixing.txt"){
  $refs['43.2']='FixedMix.criterion|Mixing.lean|The arbitrarily late criterion follows from the growth and multiplicity limits and strict growth off the line, leaving both limits.'
  $refs['44.3']='FixedMix.exists_common,FixedMix.box_family,FixedMix.from_square|Mixing.lean|The three Cauchy-space limits, common sequence and on-line decay follow from the individual rates and the common smoothing envelope, leaving the normalized signal identification separate.'
}
if(Test-Path "$D/AcceptedProbes.txt"){
  $refs['42.1']='OrbProbe.min_block,OrbProbe.radius_iff,OrbProbe.radius_pos,OrbBlock.rate_of_poles,OrbBlock.late_iff|Probes.lean,Late.lean|Checks compact root minima, disk geometry and radius under reflection and local finiteness, with the exponent still conditional on pole and error estimates.'
  $refs['42.2']='OrbProbe.minimum,OrbProbe.rounding,OrbProbe.rounded_limit|Probes.lean|Checks attainment for all probes and stability of the maximum of minima including exponent transfer from the unrounded rate, which remains an input.'
}
if(Test-Path "$D/AcceptedFamily.txt"){
  $refs['44.3']='OrbFamily.simultaneous,OrbFamily.uniform_norm,FixedMix.exists_common|Family.lean|The three rates, one common sequence and line decay hold on the Cauchy windows under the stated uniform local and individual growth assumptions.'
  foreach($n in '43.1','43.2','44.1','44.2','45.3'){$refs[$n]=$refs[$n].Replace('Cauchy.lean','Family.lean').Replace('Mixing.lean','Family.lean')}
}
if(Test-Path "$D/AcceptedProbes.txt"){
  $refs['44.1']=$refs['44.1'].Replace('OrbSmooth.stopped_summable','OrbSmooth.stopped_summable,OrbGrowth.stopped_bound').Replace(',Recovery.lean|',',Probes.lean,Recovery.lean|').Replace('series convergence','series convergence and a finite series gives a quadratic log bound')
  $refs['45.3']=$refs['45.3'].Replace('OrbSaving.saving','OrbSaving.saving,OrbBox.attenuation').Replace('.lean|','.lean,Probes.lean|')
}
$items=foreach($r in (Import-Csv "$D/Results.tsv" -Delimiter "`t")){
 if(!$refs.ContainsKey($r.Number)){continue}
 $dec,$src,$msg=$refs[$r.Number].Split('|')
 $scope=if($r.Scope -eq 'Open'){'Unmatched'}else{$r.Scope}
 [pscustomobject]@{number=$r.Number;scope=$scope;declarations=$dec;source=$src;detail=$msg}
}
if($items.Count -ne 20){throw $items.Count}
$items|Export-Csv "$D/Ledger.tsv" -Delimiter "`t" -UseQuotes AsNeeded -Encoding utf8



