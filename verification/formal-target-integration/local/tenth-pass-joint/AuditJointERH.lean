import TenthPassERHLinked
import FullRebuildAudit

open Lean Elab Command

set_option maxHeartbeats 0 in
elab "#verify_joint_erh_paths" : command => do
  let env := (← getEnv).setExporting false
  let exactTarget := `FieldTarget.NinthPass.supplied_erh_iff_all_field_rh
  let data := `FieldTarget.NinthPass.regularized_field_data
  let provider := `DedekindZetaZeroFree.dedekindZeta_ne_zero
  let transported := `AxiomMainArchived.DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero
  let residue := `FormalTargetSeventhPass.regularized_one_ne_zero
  let dyadic := `FieldTarget.CylinderWindows.allRH_of_field_dyadic_cylinders
  let area := `FieldTarget.allRH_of_twelfth_root_sextic_overfield_green_rank_area
  let relative := `FieldTarget.allRH_of_twelfth_root_sextic_relative_area
  let dirichlet := `ERH.StableCompactDirichlet.zeros_on_line
  let hu := `HeckeSevenEighths.heckeL_zeroFree
  let pair := `FieldTarget.Results.sexticRH_of_pair_budget
  for (decl, owner) in #[(exactTarget, `ERHAssemblyLinked),
      (provider, `DedekindZetaZeroFree.Main),
      (transported, `AxiomDedekindTransportedCandidate),
      (residue, `ERHPoleResidue), (dyadic, `CylinderDyadicWindows),
      (area, `AllFieldGreenRanks), (relative, `DirichletFieldApplications),
      (dirichlet, `ERH.StableCompactDirichlet), (hu, `HeckeSevenEighthsSolution),
      (pair, `FieldResults)] do
    unless FullRebuildAudit.owner env decl == owner do
      throwError "Unexpected joint proof owner: {decl}"
  let common := #[exactTarget, data, provider, transported, residue]
  let targets : Array (Name × Array Name) := #[
    (`FieldTarget.TenthPassJoint.supplied_erh_of_field_dyadic_cylinders,
      ((common.push dyadic).push area).push `FieldTarget.fieldGreenRankArea_eq),
    (`FieldTarget.TenthPassJoint.supplied_erh_of_relative_area,
      (common.push relative).push dirichlet),
    (`FieldTarget.TenthPassJoint.supplied_erh_iff_nonabelian_weighted_cover,
      (((common.push hu).push dirichlet).push
        `FieldTarget.EighthPass.all_fields_of_nonabelian_weighted_cover).push
        `FieldTarget.EighthPass.dedekindZetaRH_iff_completed_weighted_samples_to_seven_eighths),
    (`FieldTarget.TenthPassJoint.character_tail_of_pair_budget,
      #[pair, `PrimeHorn.PrimePair.area_add_overlap_le,
        `FieldTarget.EighthPass.sexticRH_iff_character_tail, hu, dirichlet])]
  for (root, required) in targets do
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
      throwError "Missing actual joint proof dependency in {root}"
    logInfo m!"JOINT_ERH_PATH_PASS {root}"

#verify_joint_erh_paths
#print axioms FieldTarget.TenthPassJoint.supplied_erh_of_field_dyadic_cylinders
#print axioms FieldTarget.TenthPassJoint.supplied_erh_of_relative_area
#print axioms FieldTarget.TenthPassJoint.supplied_erh_iff_nonabelian_weighted_cover
#print axioms FieldTarget.TenthPassJoint.character_tail_of_pair_budget
