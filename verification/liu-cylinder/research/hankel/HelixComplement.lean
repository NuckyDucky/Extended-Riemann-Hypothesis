import HelixSpelling

/-! Erase the final star to index a complementary pair of balanced words.
Each pair has one and only one member ending in a star. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
variable {d k : ℕ}

def flip (w : List Bool) := w.map Bool.not
def grow (p : Bool × List Bool) :=
  if p.1 then p.2 ++ [true] else flip p.2 ++ [false]

theorem counts_flip (w : List Bool) :
    (flip w).count true = w.count false ∧ (flip w).count false = w.count true := by
  induction w with
  | nil => simp [flip]
  | cons b w ih =>
    unfold flip at *
    cases b <;> simp [ih.1,ih.2]

theorem not_not_id : Bool.not ∘ Bool.not = id := by funext b;cases b <;> rfl

theorem flip_twice (w : List Bool) : flip (flip w) = w := by simp [flip,not_not_id]

theorem grow_inj : Function.Injective grow := by
  rintro ⟨b,w⟩ ⟨c,v⟩ he
  have hl := congrArg List.getLast? he
  cases b <;> cases c <;> simp [grow] at hl he ⊢
  · simpa only [flip_twice] using congrArg flip he
  · exact he

theorem grow_flip (b : Bool) (w : List Bool) :
    grow (!b,w) = flip (grow (b,w)) := by
  cases b <;> simp [grow,flip,not_not_id]

theorem balanced_pairs (d : ℕ) :
    Set.BijOn grow ((Set.univ : Set Bool) ×ˢ language (d+1) d) (language (d+1) (d+1)) := by
  refine ⟨?_,grow_inj.injOn,?_⟩
  · rintro ⟨b,w⟩ ⟨_,h₀,h₁⟩
    cases b <;> simp [language,grow,(counts_flip w).1,(counts_flip w).2,h₀,h₁]
  · intro w
    induction w using List.reverseRecOn with
    | nil => simp [language]
    | append_singleton w b _ =>
      cases b with
      | true =>
        rintro ⟨h₀,h₁⟩
        exact ⟨(true,w),⟨Set.mem_univ _,by simpa [language] using And.intro h₀ h₁⟩,rfl⟩
      | false =>
        rintro ⟨h₀,h₁⟩
        refine ⟨(false,flip w),⟨Set.mem_univ _,?_⟩,by simp [grow,flip_twice]⟩
        simp [language,(counts_flip w).1,(counts_flip w).2]
        simpa using And.intro h₁ h₀

def parse : (d : ℕ) → List Bool → Runs d
  | 0,w => fun _ => w.length
  | d+1,w => Fin.cons (w.takeWhile id).length (parse d (w.dropWhile id).tail)

theorem leading (a : ℕ) (w : List Bool) :
    ((segment a w).takeWhile id).length = a ∧ ((segment a w).dropWhile id).tail = w := by
  induction a with
  | zero => simp [segment]
  | succ a ih =>
    rw [show segment (a+1) w = true :: segment a w by simp [segment,List.replicate_succ]]
    simp [ih.1,ih.2]

theorem parse_spell (d : ℕ) (r : Runs d) : parse d (spell d r) = r := by
  induction d with
  | zero =>
    funext i
    rw [show i = 0 by omega]
    simp [parse,spell]
  | succ d ih =>
    rw [spell,parse,(leading _ _).1,(leading _ _).2,ih,Fin.cons_self_tail]

theorem parser (d k : ℕ) : Set.BijOn (parse d) (language d k) (runs d k) := by
  apply (dictionary d k).symm
  refine ⟨?_,fun r _ => parse_spell d r⟩
  intro w hw
  obtain ⟨r,_,rfl⟩ := (dictionary d k).surjOn hw
  rw [parse_spell]

#print axioms grow_flip
#print axioms balanced_pairs
#print axioms parser
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
