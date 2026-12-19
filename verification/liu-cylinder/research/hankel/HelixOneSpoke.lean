import HelixOneWord

/-! At diagonal height all initially unequal grids lie on a single spoke.
On that spoke exactly the d+2 nonneutral labels for the all-final run show. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
variable {d k : ℕ} {ps : List ℕ}

theorem last_spell (d k : ℕ) :
    spell d (lastRun d k) = List.replicate d false ++ List.replicate k true := by
  induction d with
  | zero => simp [spell,lastRun]
  | succ d ih =>
    have ht : Fin.tail (lastRun (d+1) k) = lastRun d k := by
      funext i
      simp [Fin.tail,lastRun,← Fin.succ_last]
    have hz : lastRun (d+1) k 0 = 0 := by
      have hn : (0 : Fin (d+1+1)) ≠ Fin.last (d+1) := by
        intro he
        have hval : 0 = d+1 := congrArg Fin.val he
        omega
      simp [lastRun,hn]
    rw [spell,hz,ht,ih,segment,List.replicate_succ]
    simp

theorem grow_last (d k : ℕ) :
    grow (true,spell d (lastRun d k)) = spell d (lastRun d (k+1)) := by
  simp [grow,last_spell,List.replicate_add]

theorem last_location (h : d = k+1) {w : List Bool}
    (hw : w ∈ language d k) (b : Bool) :
    parse d (grow (b,w)) = lastRun d (k+1) ↔
      (b,w) = (true,spell d (lastRun d k)) := by
  have hw' := (dictionary d k).mapsTo (last_runs d k)
  have ha : (parse d ∘ grow) (true,spell d (lastRun d k)) = lastRun d (k+1) := by
    rw [Function.comp_apply,grow_last,parse_spell]
  constructor
  · intro he
    exact (pair_runs d k h).injOn ⟨Set.mem_univ b,hw⟩ ⟨Set.mem_univ true,hw'⟩
      (he.trans ha.symm)
  · intro he
    change (parse d ∘ grow) (b,w) = _
    rw [he,ha]

def activeBadge (d : ℕ) (a : Badge d) : Bool :=
  match a with
  | .inl b => b
  | .inr (.inl (_,b)) => b
  | .inr (.inr _) => false

theorem one_spoke (hi : independent ps) (h : ps.length = k+1) {w : List Bool}
    (hw : w ∈ language ps.length k) (a : Badge ps.length) :
    firstDiff (spoke ps.length k (a,w)) ≠ 0 ↔
      activeBadge ps.length a = true ∧
      w = List.replicate ps.length false ++ List.replicate k true := by
  have hp (b : Bool) : parse ps.length (grow (b,w)) ∈ runs ps.length (k+1) := (pair_runs _ _ h).mapsTo
    (show (b,w) ∈ (Set.univ : Set Bool) ×ˢ language ps.length k from ⟨Set.mem_univ _,hw⟩)
  rw [← last_spell]
  rcases a with b|⟨j,b⟩|j
  · simp only [spoke]
    rw [diamond_start hi (hp b)]
    simp [last_location h hw,activeBadge]
  · simp only [spoke]
    rw [circle_start hi (hp b) j]
    by_cases hj : j = Fin.last ps.length <;>
      simp [last_location h hw,activeBadge,hj]
  · simp only [spoke]
    rw [square_start hi ((parser _ _).mapsTo hw)]
    simp [activeBadge]

#print axioms last_spell
#print axioms last_location
#print axioms one_spoke
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
