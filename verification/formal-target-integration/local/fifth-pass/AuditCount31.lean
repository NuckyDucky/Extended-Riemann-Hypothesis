import Discriminant23FiniteClassExclusion
import FullRebuildAudit

open Lean Elab Command

/-! In addition to the unchanged dense axiom audit, test the actual dependency
path of the count proof (not merely the presence of imported declarations). -/
elab "#verify_count31_hu_path" : command => do
  let env := (← getEnv).setExporting false
  let roots := #[`FieldTarget.discriminant23_character_counts_at_thirty_one,
    `FieldTarget.discriminant23_character_line_through_thirty_one,
    `FieldTarget.discriminant23_field_counts_at_thirty_one_add_eighty_four,
    `FieldTarget.discriminant23_character_off_line_count_through_thirty_one_eq_zero]
  let supplier := `FieldTarget.discriminant23_character_ne_zero_above_seven_eighths
  let continuation := `FieldTarget.mixedThetaContinuation_ne_zero_above_seven_eighths
  let hu := `HeckeSevenEighths.heckeL_zeroFree
  for n in #[supplier, continuation] do
    unless FullRebuildAudit.owner env n == `HuDottieFiniteRightEdgeLegacy do
      throwError "Wrong proof owner for {n}"
  unless FullRebuildAudit.owner env hu == `HeckeSevenEighthsSolution do
    throwError "Wrong Hu proof owner"
  if env.header.moduleNames.contains `HeckeSevenEighthsTransfer then
    throwError "Obsolete broad Hecke transfer is present in the finite closure"
  for root in roots do
    let mut queue := #[root]
    let mut seen : NameSet := {}
    let mut i := 0
    while i < queue.size do
      let n := queue[i]!
      i := i + 1
      if !seen.contains n then
        seen := seen.insert n
        -- Once all three required declarations have been reached, their own
        -- transitive proof bodies are checked by the separate full auditor.
        unless seen.contains supplier && seen.contains continuation && seen.contains hu do
          let some info := env.checked.get.find? n
            | throwError "Missing checked dependency {n}"
          queue := queue ++ FullRebuildAudit.dependencies info
        else
          break
    unless seen.contains supplier && seen.contains continuation && seen.contains hu do
      throwError "Count theorem lacks the actual Hu path: {root}"
    logInfo m!"COUNT31_HU_PATH_PASS {root}"

#verify_count31_hu_path
#check @FieldTarget.discriminant23_character_counts_at_thirty_one
#check @FieldTarget.discriminant23_character_line_through_thirty_one
#check @FieldTarget.discriminant23_field_counts_at_thirty_one_add_eighty_four
#check @FieldTarget.discriminant23_zero_iff_base_through_thirty_one_off_line
#print axioms FieldTarget.discriminant23_character_counts_at_thirty_one
#print axioms FieldTarget.discriminant23_character_line_through_thirty_one
#print axioms FieldTarget.discriminant23_field_counts_at_thirty_one_add_eighty_four
#print axioms FieldTarget.discriminant23_zero_iff_base_through_thirty_one_off_line
