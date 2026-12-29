import PaintBlock
noncomputable section
namespace FieldTarget.Spire.Block
open FieldTarget.CylinderThesis.Triad (s s_pos)
open Finset

/-- Coefficients in chronological multiplication order, with a central variable. -/
def chronological (f g : ℕ → H) (n : ℕ) : H :=
  ∑ i ∈ range (n+1), f i * g (n-i)

theorem early (f g : ℕ → H) (a : f 0 = 1) (b : g 0 = 1)
    (c : f 1 = 0) (d : g 1 = 0) (n : ℕ) (hn : n < 4) :
    chronological f g n = chronological g f n := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;>
    norm_num [chronological,sum_range_succ,a,b,c,d,add_comm]

theorem fourth (f g : ℕ → H) (a : f 0 = 1) (b : g 0 = 1)
    (c : f 1 = 0) (d : g 1 = 0) (E L F U M G : ℝ)
    (e : f 2 = ink E L F) (h : g 2 = ink U M G) :
    chronological f g 4 - chronological g f 4 =
      base (2*s*(F*M-L*G)) := by
  norm_num [chronological,sum_range_succ,a,b,c,d,e,h]
  apply Quaternion.ext <;> simp [ink,base] <;> ring

theorem signed_example (f g : ℕ → H) (a : f 0 = 1) (b : g 0 = 1)
    (c : f 1 = 0) (d : g 1 = 0)
    (e : f 2 = ink 2 1 1) (h : g 2 = ink 2 1 (-1)) :
    chronological f g 4 ≠ chronological g f 4 := by
  have k := fourth f g a b c d _ _ _ _ _ _ e h
  intro eq
  rw [eq,sub_self] at k
  have u := congrArg (fun z : H => z.imI) k
  simp [base] at u
  linarith [s_pos]

#print axioms early
#print axioms fourth
#print axioms signed_example
end FieldTarget.Spire.Block

