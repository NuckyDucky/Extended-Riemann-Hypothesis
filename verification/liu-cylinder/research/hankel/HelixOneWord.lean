import HelixLastRun

/-! The one visible word. Every unmarked run off this word is tied at the
start, as is every circle off it. On the word the last tag keeps the sign. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
variable {ps : List ℕ} {k : ℕ}

theorem diamond_start (hi : independent ps) {r : Runs ps.length} (hr : r ∈ runs ps.length k) :
    firstDiff (encodeNegative k r) = if r = lastRun ps.length k then -(2*3^k) else 0 := by
  have hm := (store_bij 2 (show 0 < 3^k by positivity)).mapsTo (pack.mapsTo hr)
  rw [← colored_neg] at hm
  rw [encodeNegative,Function.comp_apply,Function.comp_apply,first_draw hi (by positivity) hm.1]
  split
  · rename_i h
    subst r
    rw [atStart,last_power_weight]
    simp [storeClass,powers,lastRun,chi]
  · rename_i h
    exact Classical.byContradiction fun hne => h (last_only r hr _ (fun _ => dvd_refl _) 2 hne)

theorem circle_start (hi : independent ps) {r : Runs ps.length} (hr : r ∈ runs ps.length k)
    (j : Fin (ps.length+1)) :
    firstDiff (encodePositive k (j,r)) =
    if r = lastRun ps.length k then
      if j = Fin.last ps.length then 4*3^k else -(2*3^k)
    else 0 := by
  have ht := pack_twice.mapsTo (show (j,r) ∈ labels ps.length k from ⟨Set.mem_univ _,hr⟩)
  have hm := (store_bij 1 (show 0 < 2*3^k by positivity)).mapsTo ht
  rw [← colored_pos] at hm
  rw [encodePositive,Function.comp_apply,Function.comp_apply,first_draw hi (by positivity) hm.1]
  split
  · rename_i h
    subst r
    rw [atStart,last_amplify_weight]
    by_cases he : j = Fin.last ps.length
    · simp [he,storeClass,amplify,twice,powers,lastRun,chi]
      ring
    · simp [he,Ne.symm he,storeClass,amplify,twice,powers,lastRun,chi]
  · rename_i h
    exact Classical.byContradiction fun hne => h (last_only r hr (amplify (j,r))
      (fun _ => dvd_mul_left _ _) 1 hne)

theorem square_start (hi : independent ps) {r : Runs ps.length} (hr : r ∈ runs ps.length k)
    (j : Fin (ps.length+1)) : firstDiff (encodeNeutral k (j,r)) = 0 := by
  have ht := pack_twice.mapsTo (show (j,r) ∈ labels ps.length k from ⟨Set.mem_univ _,hr⟩)
  have hm := (store_bij 3 (show 0 < 2*3^k by positivity)).mapsTo ht
  rw [← neutral_class] at hm
  rw [encodeNeutral,Function.comp_apply,Function.comp_apply,first_draw hi (by positivity) hm.1]
  simp [atStart,storeClass,chi]

#print axioms diamond_start
#print axioms circle_start
#print axioms square_start
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
