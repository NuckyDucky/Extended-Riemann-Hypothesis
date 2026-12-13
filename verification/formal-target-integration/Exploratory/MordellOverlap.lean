import FormalTargets.EffectiveMordell

set_option autoImplicit false

namespace FormalTargetResearch

/-- The joint plane-height target retains the same smooth-curve witness. -/
theorem joint_of_mordell_statement (h : EffectiveMordell.Statement) :
    EffectiveMordell.JointStatement := by
  rcases h with ⟨hplane, hgenus⟩
  intro d δ K _ _ i G H hd hδ hm hh P hp j
  exact hplane d δ K i G H hd hδ ((hgenus _).2 hm) hh P hp j

#print axioms joint_of_mordell_statement
end FormalTargetResearch
