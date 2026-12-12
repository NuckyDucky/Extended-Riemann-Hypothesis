import DottieHeight31Linked
import FullRebuildAudit

open Lean Elab Command

set_option maxHeartbeats 0 in
elab "#verify_linked31_paths" : command => do
  let env := (← getEnv).setExporting false
  let hu := `HeckeSevenEighths.heckeL_zeroFree
  let char := `FieldTarget.discriminant23_character_ne_zero_above_seven_eighths
  let census := `FieldTarget.discriminant23_character_line_through_thirty_one
  let dirichlet := `ERH.StableCompactDirichlet.zeros_on_line
  let quadratic := `FieldTarget.linked_discriminant23_base
  let weighted := `FieldTarget.exists_dottieRationalWeightedSamples_of_nonzero
  for (decl, owner) in #[(hu, `HeckeSevenEighthsSolution),
      (char, `HuDottieFiniteRightEdgeLegacy), (census, `DedekindDiscriminant23ThirtyOneCount),
      (dirichlet, `ERH.StableCompactDirichlet), (quadratic, `DirectAbelianScope),
      (weighted, `DedekindWeightedDottieCompleteness)] do
    unless FullRebuildAudit.owner env decl == owner do
      throwError "Unexpected supplier owner for {decl}"
  if env.header.moduleNames.contains `HeckeSevenEighthsTransfer then
    throwError "Obsolete broad transfer entered linked closure"
  let common := #[hu, char, census, dirichlet, quadratic]
  let targets : Array (Name × Array Name) := #[
    (`FieldTarget.SixthPass.discriminant23_field_line_through_thirty_one, common),
    (`FieldTarget.SixthPass.discriminant23_field_counts_equal_through_thirty_one, common),
    (`FieldTarget.discriminant23_field_nonzero_right_through_thirty_one, common),
    (`FieldTarget.discriminant23ThirtyOneCertificate, common.push weighted),
    (`FieldTarget.discriminant23_thirty_one_boundary_nonzero_via_weighted_samples,
      (common.push weighted).push `FieldTarget.mixedTheta_ne_zero_of_dottie_weighted_samples),
    (`FieldTarget.discriminant23QuadraticWeightedCertificate, #[dirichlet, quadratic, weighted])]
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
      throwError "Missing actual proof dependency in {root}"
    logInfo m!"LINKED31_PATH_PASS {root}"

#verify_linked31_paths
#check @FieldTarget.linked_discriminant23_base
#check @FieldTarget.SixthPass.discriminant23_field_line_through_thirty_one
#check @FieldTarget.SixthPass.discriminant23_field_counts_equal_through_thirty_one
#check @FieldTarget.discriminant23_thirty_one_boundary_weighted_samples
#print axioms FieldTarget.linked_discriminant23_base
#print axioms FieldTarget.SixthPass.discriminant23_field_line_through_thirty_one
#print axioms FieldTarget.SixthPass.discriminant23_field_counts_equal_through_thirty_one
#print axioms FieldTarget.discriminant23ThirtyOneCertificate
#print axioms FieldTarget.discriminant23QuadraticWeightedCertificate
