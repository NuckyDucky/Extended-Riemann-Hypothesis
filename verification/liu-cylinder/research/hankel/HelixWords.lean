import HelixFour

/-! Ten complementary pairs of balanced words. Each pair indexes fourteen
actual grids at height 108. This is the indexing used by the drawing. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Cube.Words

abbrev Word := List Bool

/-- True is a star and false is a divider. -/
def strings : ℕ → List Word
  | 0 => [[]]
  | n+1 => (strings n).map (true :: ·) ++ (strings n).map (false :: ·)

def words (a b : ℕ) : List Word :=
  (strings (a+b)).filter (fun w => w.count true == a)

def ending : List Word := (words 2 3).map (· ++ [true])
def flip (w : Word) : Word := w.map Bool.not

/-- Encode each run of stars as three to the length of the run. -/
def bins : Word → Row
  | [] => (1,1,1,1)
  | true :: w =>
    let (x,y,z,u) := bins w
    (3*x,y,z,u)
  | false :: w =>
    let (x,y,z,_) := bins w
    (1,x,y,z)

def four (r : Row) : List Row :=
  let (x,y,z,u) := r
  [(2*x,y,z,u),(x,2*y,z,u),(x,y,2*z,u),(x,y,z,2*u)]

def dark (r : Row) : State :=
  let (x,y,z,u) := r
  ((x,y,z,2*u),-2*(u:ℤ))

def lights (r : Row) : List State :=
  (four r).map (fun q => (q,2*(q.2.2.2:ℤ)))

def groupOf (w : Word) : List State :=
  let a := bins w
  let b := bins (flip w)
  [dark a] ++ lights a ++ (four a).map (fun q => (q,0)) ++ [dark b] ++ lights b

def chart : List State := ending.flatMap groupOf

theorem ten : ending.length = 10 := by decide +kernel
theorem fourteen (w : Word) : (groupOf w).length = 14 := by
  simp [groupOf,lights,four]

theorem pairs : (ending ++ ending.map flip).Perm (words 3 3) := by decide +kernel

theorem chart_length : chart.length = 140 := by decide +kernel
theorem chart_nodup : chart.Nodup := by decide +kernel

theorem all_states : chart.Perm states := by decide +kernel

theorem covers : patterns = layout '' {s | s ∈ chart} := by
  rw [pattern_image]
  congr 1
  ext s
  exact all_states.mem_iff.symm

theorem no_overlap : (chart.map layout).Nodup := by
  refine chart_nodup.map_on ?_
  intro a ha b hb h
  exact layout_injective (all_states.mem_iff.mp ha) (all_states.mem_iff.mp hb) h

#print axioms pairs
#print axioms all_states
#print axioms covers
#print axioms no_overlap
end FieldTarget.CylinderThesis.Ellipse.Corners.Cube.Words
