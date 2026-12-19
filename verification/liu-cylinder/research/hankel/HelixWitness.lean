import HelixBudget

/-!
The original two positive starts. All three painted vertices have zero
signed difference. Their common reading chooses the later separating visit.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Cube
open Crossing

def seed : Fin 3 → ℕ := fun _ => 2

def traceAt (n : ℤ) :=
  (pair n, pair (24*n), pair (58*n), signal n, pair (174*n))

theorem silent {m : ℤ} (hf : free axes m) (h : mass m = 4) :
    let n := scale axes seed*m
    traceAt n = ((36,36),(96,96),(64,64),8328,
      ((256+2*diff m)/3,(256-diff m)/3)) := by
  let n := scale axes seed*m
  have hd := (grid axes_ok hf seed).1
  have hm := (grid axes_ok hf seed).2
  have hl := after axes_ok hf seed left
  have hr := after axes_ok hf seed right
  have ht := after axes_ok hf seed diagonal
  have g : factor seed = 0 ∧ height seed = 27 ∧
      factor (d:=axes.length) (fun j => seed j + left j) = 0 ∧ height (d:=axes.length) (fun j => seed j + left j) = 72 ∧
      factor (d:=axes.length) (fun j => seed j + right j) = 0 ∧ height (d:=axes.length) (fun j => seed j + right j) = 48 ∧
      factor (d:=axes.length) (fun j => seed j + diagonal j) = 1 ∧
      height (d:=axes.length) (fun j => seed j + diagonal j) = 64 := by decide +kernel
  obtain ⟨d₀,h₀,d₁,h₁,d₂,h₂,d₃,h₃⟩ := g
  have d : diff n = 0 := hd.trans (show factor seed*diff m = 0 by rw [d₀,zero_mul])
  have a : mass n = 108 := hm.trans
    (show height seed*mass m = 108 by rw [h₀,h];decide)
  have b : mass (24*n) = 288 := by
    rw [← locations.1,hl.2,h₁,h]
    decide
  have c : mass (58*n) = 192 := by
    rw [← locations.2.1,hr.2,h₂,h]
    decide
  have f : diff (24*n) = 0 := by rw [← locations.1,hl.1,d₁,zero_mul]
  have t : diff (58*n) = 0 := by rw [← locations.2.1,hr.1,d₂,zero_mul]
  have u : mass (174*n) = 256 := by rw [← locations.2.2,ht.2,h₃,h];decide
  have v : diff (174*n) = diff m := by rw [← locations.2.2,ht.1,d₃,one_mul]
  change traceAt n = _
  rw [traceAt,signal_eq,← invert n,← invert (24*n),← invert (58*n),← invert (174*n),
      a,b,c,d,f,t,u,v]
  norm_num

theorem two_starts :
    traceAt 393588 = ((36,36),(96,96),(64,64),8328,(84,86)) ∧
    traceAt 1786284 = ((36,36),(96,96),(64,64),8328,(88,84)) := by
  have hf : free axes 13 := by
    intro p hp
    simp [axes] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  have h : mass 13 = 4 := by norm_num [mass,seeds.1,seeds.2.1]
  have hd : diff 13 = -2 := by norm_num [diff,seeds.1,seeds.2.1]
  have ha := silent hf h
  have hb := silent (fresh axes_ok).1 seed59.2
  have hs : scale axes seed = 30276 := by decide +kernel
  dsimp only at ha hb
  norm_num [hs,hd,seed59.1] at ha hb
  exact ⟨ha,hb⟩

#print axioms silent
#print axioms two_starts
end FieldTarget.CylinderThesis.Ellipse.Corners.Cube
