import PaintSecond

/-!
The i-coordinate of the quadratic coefficient is twice the original
planimeter, with its own return chord. The scalar part tracks squared steps.
-/
noncomputable section
namespace FieldTarget.Spire.Second
open PrimeHorn.Planimeter Finset

abbrev Plane := ℝ × ℝ
abbrev Path := ℕ → Plane

def jump (p q : Plane) : H := ⟨0,0,q.1-p.1,q.2-p.2⟩
def cost (p q : Plane) := (q.1-p.1)^2 + (q.2-p.2)^2
def energy (z : Path) (n : ℕ) :=
  (∑ k ∈ range n, cost (z k) (z (k+1))) + cost (z n) (z 0)

def path (z : Path) : ℕ → R
  | 0 => 1
  | n + 1 => path z n * stroke (jump (z n) (z (n+1)))

def loop (z : Path) (n : ℕ) := path z n * stroke (jump (z n) (z 0))

def openCoeff (z : Path) (n : ℕ) : H :=
  ⟨energy z n / 2 - cost (z n) (z 0), 2 * closedArea z n, 0,0⟩

def coeff (z : Path) (n : ℕ) : H := ⟨energy z n / 2,2 * closedArea z n,0,0⟩

theorem jump_add (p q r : Plane) : jump p q + jump q r = jump p r := by
  apply Quaternion.ext <;> simp [jump]

theorem coeff_succ (z : Path) (n : ℕ) :
    openCoeff z n + jump (z 0) (z n) * jump (z n) (z (n+1)) = openCoeff z (n+1) := by
  apply Quaternion.ext <;>
    simp [jump,openCoeff,energy,closedArea,sum_range_succ,cost,edge] <;> ring

theorem close_coeff (z : Path) (n : ℕ) :
    openCoeff z n + jump (z 0) (z n) * jump (z n) (z 0) = coeff z n := by
  apply Quaternion.ext <;> simp [openCoeff,jump,coeff,cost] <;> ring

theorem jump_same (p : Plane) : jump p p = 0 := by
  apply Quaternion.ext <;> simp [jump]

theorem coeff_zero (z : Path) : openCoeff z 0 = 0 := by
  apply Quaternion.ext <;> simp [openCoeff,closedArea,energy,cost,edge,mul_comm]

theorem open_path (z : Path) (n : ℕ) :
    path z n = jet 1 (jump (z 0) (z n)) (openCoeff z n) := by
  induction n with
  | zero => rw [path,jump_same,coeff_zero,jet_one]
  | succ n ih => rw [path,ih,append,jump_add,coeff_succ]

theorem planimeter (z : Path) (n : ℕ) : loop z n = jet 1 0 (coeff z n) := by
  rw [loop,open_path,append,jump_add,jump_same,close_coeff]

theorem readings (z : Path) (n : ℕ) :
    (loop z n).fst.snd = 0 ∧ (loop z n).snd.snd.re = energy z n ∧
    (loop z n).snd.snd.imI = 4 * closedArea z n := by
  rw [planimeter]
  refine ⟨rfl,?_,?_⟩
  · change energy z n / 2 + energy z n / 2 = _
    ring
  · change 2 * closedArea z n + 2 * closedArea z n = _
    ring

theorem energy_nonneg (z : Path) (n : ℕ) : 0 ≤ energy z n := by
  unfold energy cost
  positivity

theorem survives (z : Path) {i n : ℕ} (hi : i < n) (he : z i ≠ z (i+1)) :
    0 < energy z n ∧ loop z n ≠ 1 := by
  have hc (p q : Plane) : 0 ≤ cost p q := by unfold cost;positivity
  have h : 0 < cost (z i) (z (i+1)) := by
    unfold cost
    by_contra! hu
    apply he
    apply Prod.ext
    · nlinarith [sq_nonneg ((z (i+1)).2 - (z i).2)]
    · nlinarith [sq_nonneg ((z (i+1)).1 - (z i).1)]
  have hE : 0 < energy z n :=
    add_pos_of_pos_of_nonneg
      (sum_pos' (fun _ _ => hc _ _) ⟨i,mem_range.mpr hi,h⟩) (hc _ _)
  refine ⟨hE,?_⟩
  intro h1
  have e := (readings z n).2.1
  rw [h1] at e
  exact hE.ne e

#print axioms open_path
#print axioms planimeter
#print axioms readings
#print axioms survives
end FieldTarget.Spire.Second
