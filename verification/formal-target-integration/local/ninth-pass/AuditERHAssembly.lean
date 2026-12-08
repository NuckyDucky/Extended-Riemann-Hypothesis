import ERHAssemblyLinked
import FullRebuildAudit

open Lean Elab Command

set_option maxHeartbeats 0 in
elab "#verify_erh_assembly_paths" : command => do
  let env := (← getEnv).setExporting false
  let main := `DedekindZetaZeroFree.dedekindZeta_ne_zero
  let quant := `DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero
  let adapter := `AxiomDifferentiabilityCompatibility.nativeQuantitative
  let archive := `AxiomMainArchived.DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero
  let residue := `FormalTargetSeventhPass.regularized_one_ne_zero
  let closed := `FormalTargetSeventhPass.regularized_closed_right_nonzero
  let reg := `FieldTarget.exists_entire_dedekind_regularization
  let theta := `FieldTarget.exists_dedekind_continuation_with_mixedTheta
  let compare := `FieldTarget.continuation_ne_zero_above
  let forward := `FormalTargetResearch.supplied_erh_of_field_data
  let reverse := `FormalTargetResearch.field_rh_of_supplied_erh
  let data := `FieldTarget.NinthPass.regularized_field_data
  let exactTarget := `FieldTarget.NinthPass.supplied_erh_iff_all_field_rh
  for (decl, owner) in #[(main, `DedekindZetaZeroFree.Main),
      (quant, `DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.DedekindZetaNonvanishing),
      (adapter, `AxiomDifferentiabilityCompatibility),
      (archive, `AxiomDedekindTransportedCandidate),
      (residue, `ERHPoleResidue), (closed, `ERHPoleResidue),
      (reg, `DedekindZetaRegularization), (theta, `DedekindMixedTheta),
      (compare, `DedekindFieldInputs), (forward, `Exploratory.ERHFieldOverlap),
      (reverse, `Exploratory.ERHFieldOverlap),
      (data, `ERHAssemblyLinked), (exactTarget, `ERHAssemblyLinked)] do
    unless FullRebuildAudit.owner env decl == owner do
      throwError "Unexpected theorem owner: {decl}"
  let common := #[main, quant, adapter, archive, residue, closed, reg, theta, compare]
  for (root, required) in #[(data, common), (exactTarget, ((common.push data).push forward).push reverse)] do
    let mut queue := #[root]
    let mut seen : NameSet := {}
    let mut i := 0
    while i < queue.size do
      let n := queue[i]!
      i := i + 1
      if !seen.contains n then
        seen := seen.insert n
        if required.all (fun x => seen.contains x) then
          break
        let some info := env.checked.get.find? n
          | throwError "Missing checked dependency {n}"
        queue := queue ++ FullRebuildAudit.dependencies info
    unless required.all (fun x => seen.contains x) do
      throwError "Missing actual assembly dependency in {root}"
    logInfo m!"ERH_ASSEMBLY_PATH_PASS {root}"

#verify_erh_assembly_paths
#check @FieldTarget.NinthPass.regularized_field_data
#check @FieldTarget.NinthPass.supplied_erh_iff_all_field_rh
#print axioms FieldTarget.NinthPass.regularized_field_data
#print axioms FieldTarget.NinthPass.supplied_erh_iff_all_field_rh
