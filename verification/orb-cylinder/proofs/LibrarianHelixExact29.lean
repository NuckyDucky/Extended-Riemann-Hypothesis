import LibrarianHelixHistory29

/-! Necessity even for walks permitted to jump arbitrarily. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Forward

variable {d m e s : ℕ} {ps : List ℕ}

theorem extend (π : Policy d) (f g : Trace d) (h : History)
    (n a b t : ℕ) (hn : n ≤ a+b+t) :
    ∃ l : History, l.length = h.length+n ∧ lost l ≤ lost h+t ∧
      errors π f l ≤ errors π f h+a ∧ errors π g l ≤ errors π g h+b := by
  induction n generalizing a b t with
  | zero => exact ⟨h, by simp⟩
  | succ n ih =>
    by_cases ht : 0 < t
    · obtain ⟨l,hl,he,hf,hg⟩ := ih a b (t-1) (by omega)
      refine ⟨none::l,?_⟩
      simp only [List.length_cons,lost,errors]
      omega
    by_cases ha : 0 < a
    · obtain ⟨l,hl,he,hf,hg⟩ := ih (a-1) b t (by omega)
      refine ⟨some (g (π l))::l,?_⟩
      simp only [List.length_cons,lost,errors,if_true]
      split <;> omega
    · obtain ⟨l,hl,he,hf,hg⟩ := ih a (b-1) t (by omega)
      refine ⟨some (f (π l))::l,?_⟩
      simp only [List.length_cons,lost,errors,if_true]
      split <;> omega

theorem necessary {S : Set (Trace d)} (π : Policy d)
    (miss : ¬Set.InjOn (fun f : Trace d => f (π [])) S)
    (hr : Recovers S π m e s) : 2*e+s+2 ≤ m := by
  obtain ⟨decode,hdec⟩ := hr
  by_contra! small
  apply miss
  intro f hf g hg eq
  cases m with
  | zero =>
    exact (hdec [] rfl (by simp [lost]) f hf (by simp [errors])).symm.trans
      (hdec [] rfl (by simp [lost]) g hg (by simp [errors]))
  | succ n =>
    change f (π []) = g (π []) at eq
    obtain ⟨l,hl,he,ef,eg⟩ := extend π f g [some (f (π []))] n e e s (by omega)
    simp only [List.length_cons,List.length_nil,lost,errors,eq,if_true,zero_add] at hl he ef eg
    have len : l.length = n.succ := by omega
    exact (hdec l len he f hf ef).symm.trans (hdec l len he g hg eg)

theorem six_exact (hi : independent ps) (hd : 2 ≤ ps.length) (m e s : ℕ) :
    (∃ π : Policy ps.length, ForwardOnly π ∧
        Recovers (allTraces ps 6) π m e s) ↔ 2*e+s+2 ≤ m := by
  constructor
  · rintro ⟨π,_,hr⟩
    refine necessary π ?_ hr
    intro inj
    have h := (single_iff hi (by decide : 0 < 6) (by omega)).mp ⟨π [],inj⟩
    rcases h with h|h
    · exact h (by decide)
    · exact h 2 (by decide) (by decide)
  intro hm
  obtain ⟨o,ho⟩ := common hi (by decide : 0 < 6) m
  obtain ⟨π,_,hf,hr⟩ := recover_from_box hi (by decide : 0 < 6) ho hm
  exact ⟨π,hf,hr⟩

#print axioms extend
#print axioms necessary
#print axioms six_exact
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Forward
end
