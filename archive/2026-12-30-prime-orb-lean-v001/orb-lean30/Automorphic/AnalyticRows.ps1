function Find-ResultLine([string]$file,[string]$name) {
  if($file -in @("Mixing","Cauchy") -and (Test-Path "$base/AcceptedFamily.txt")){$file="Family"}
  $found=@(Select-String -Path "$base/$file.lean" -Pattern "^theorem $name ")
  if ($found.Count -ne 1) {throw "$name missing or duplicated"}
  return $found[0].LineNumber
}
if(Test-Path "$base/AcceptedCauchy.txt"){
  Set-LabelEvidence 'prefix' 'Exact' "Cauchy:$(Find-ResultLine Cauchy complex_prefix) OrbPrefix.complex_prefix on arbitrary finite complex measures and :$(Find-ResultLine Cauchy box_terminal) box_terminal for N=n+1, any width, J ≥ exp((1+a)N), exact Cauchy integral, sum from 1 to J−1 and terminal term."
  Set-LabelEvidence 'pidentity' 'Exact' "Cauchy:$(Find-ResultLine Cauchy complex_prefix) complex_prefix includes the positive control and Radon–Nikodym representation. See cauchy, integrate, mass_eq, prefix_identity."
  Set-LabelEvidence 'terminal' 'Exact' "Cauchy:$(Find-ResultLine Cauchy corrected_terminal) corrected_terminal for a weight with cutoff, :$(Find-ResultLine Cauchy box_terminal) box_terminal for actual convolutions. Arithmetic starts at 2."
  Set-LabelEvidence 'stack' 'Partial' "Nesting:74 stopped, :115 summable_iff_cofinal. Cauchy:$(Find-ResultLine Cauchy stopped_summable) stopped_summable gives the full local-bound-to-summability implication at X_k=2^(2^k) without CL. Forward implication via Laplace continuation remains."
  Set-LabelEvidence 'smoothing' 'Exact' "Cauchy:$(Find-ResultLine Cauchy smoothing_unit) OrbSmooth.smoothing_unit with a complex density relative to a positive s-finite measure, locally integrable on left rays, zero below 0. Natural unit intervals. N=n+3. Transform divided by H(b)^N with M absorbed in the density. Explicit squared-norm bound O(1/√(N−1)) uniformly in 0 ≤ b ≤ 1/2. See PrefixNotes.md."
  Set-LabelEvidence 'maj' 'Partial' "DottieMajorant:19-45,122-167 binomial, dimension and pole estimates. Cauchy:$(Find-ResultLine Cauchy strip_integral) uniform integral for |b| ≤ 1/2, :$(Find-ResultLine Cauchy region) region from digamma inequality and :$(Find-ResultLine Cauchy saving) saving. Need analytic zero estimates, gamma and power remainder, summable weighted zero counts and assembly."
  Set-LabelEvidence 'dottiebound' 'Partial' "Cauchy:$(Find-ResultLine Cauchy saving) saving proves the displayed strict one-quarter cube-root inequality. See maj for remaining analytic inputs."
}
if(Test-Path "$base/AcceptedMixing.txt"){
  Set-LabelEvidence 'family' 'Conditional' "Mixing:$(Find-ResultLine Mixing exists_common) exists_common, :$(Find-ResultLine Mixing family) family, :$(Find-ResultLine Mixing family_sup) family_sup and :$(Find-ResultLine Mixing line) line. All three growth limits, one choice of coefficients across all stages and line bound in any second-countable real normed space with supplied common envelope and individual rates. Cauchy L² with actual boxH at :$(Find-ResultLine Mixing box_family) box_family and normalization at :$(Find-ResultLine Mixing from_square) from_square. Remaining link is identifying the concrete corrected signals with the L² elements and feeding smoothing_unit into this bound."
  Set-LabelEvidence 'rate' 'Partial' "Mixing:$(Find-ResultLine Mixing criterion) criterion proves the arbitrarily late equivalence under the growth and multiplicity limits and strict H>1 off-line. Need both limits from actual hypotheses."
}
if(Test-Path "$base/AcceptedProbes.txt"){
  Set-LabelEvidence 'rho' 'Exact' "Probes:$(Find-ResultLine Probes radius_iff) radius_iff under reflection and :$(Find-ResultLine Probes radius_pos) radius_pos under local finiteness in every proper closed subdisk. The radius is the stated infimum including 1."
  Set-LabelEvidence 'blockthm' 'Partial' "Probes:$(Find-ResultLine Probes min_block) min_block gives the attained minimum for any compact nonempty allowed root set. At :$(Find-ResultLine Probes allowed) allowed proves the disk geometry. See rho. Late:84 residue_floor and :383 rate_of_poles give the limit under OuterInput and PoleInput. At :408 late_iff gives the late criterion for radius one. Still need actual meromorphic, coefficient and rounding bounds at this rate."
  Set-LabelEvidence 'lp' 'Partial' "Probes:$(Find-ResultLine Probes minimum) minimum proves attainment for each probe. At :$(Find-ResultLine Probes rounding) rounding and :$(Find-ResultLine Probes rounded_limit) rounded_limit give the full stability and rate transfer to the rounded mesh at K=m² for any finite probe sets, positive d≤m eventually. The unrounded analytic rate remains."
}

if(Test-Path "$base/AcceptedFamily.txt"){
  Set-LabelEvidence 'family' 'Exact' "Family:$(Find-ResultLine Family simultaneous) OrbFamily.simultaneous for actual Cauchy L² windows, with complex densities scaled by 1/M. Uses only the local hypothesis and individual growth as analytic bounds. At :$(Find-ResultLine Family uniform_norm) uniform_norm supplies the common bound from smoothing_unit. At :$(Find-ResultLine Family exists_common) exists_common chooses one sequence for all stages. Includes all three limits and boundary-zero-free line conclusion at B=0, allowing padding by zero signals."
}
if(Test-Path "$base/AcceptedProbes.txt"){
  $row=($rows | Where-Object Label -eq 'Automorphic-stack')
  $row.Evidence=$row.Evidence.Replace('Forward implication via Laplace continuation remains.', "Probes:$(Find-ResultLine Probes stopped_bound) stopped_bound proves the opposite quadratic growth estimate on every y≥0. Laplace continuation and the zero exclusion remain.")
  $row=($rows | Where-Object Label -eq 'Automorphic-lp')
  $row.Evidence+=" At :$(Find-ResultLine Probes nearby) nearby bounds |Q(z)| below by 1/2 at distance at most 2/d^5 when d≥4."
  $row=($rows | Where-Object Label -eq 'Automorphic-maj')
  $row.Evidence+=" Probes:$(Find-ResultLine Probes attenuation) attenuation checks H(β−1/2)/H(1/2) ≤ exp(β−1) throughout the strip."
}

if(Test-Path "$base/AcceptedFamily.txt"){
  foreach($r in $rows){ $r.Evidence=$r.Evidence.Replace("Cauchy:","Family:").Replace("Mixing:","Family:") }
}
