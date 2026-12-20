import EllipseMixed
import Mathlib.Tactic

/-!
After two doublings and two triplings, each separate walk has lost its
initial signed difference. One of each restores it. All counts are taken
from integer pairs on the original ellipses.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Crossing
open Finset

def board : Finset Grid :=
  (Icc (-7:ℤ) 7) ×ˢ (Icc (-4:ℤ) 4)

theorem board_count (Q : Grid → ℤ) {n : ℤ} (hn : n ≤ 59)
    (hx : ∀ x y : ℤ, 23*x^2 ≤ 24*Q (x,y))
    (hy : ∀ x y : ℤ, 23*y^2 ≤ 8*Q (x,y)) :
    reps Q n = ((board.filter fun v => Q v = n).card : ℤ) := by
  have hs : shell Q n = ↑(board.filter fun v => Q v = n) := by
    ext ⟨x,y⟩
    simp only [shell,Set.mem_ofPred_eq,mem_coe,mem_filter,board,mem_product,mem_Icc]
    refine ⟨fun h => ⟨?_,h⟩,And.right⟩
    have h₁ := hx x y
    have h₂ := hy x y
    rw [h] at h₁ h₂
    constructor
    · constructor <;> by_contra! q
      · have hh : x ≤ -8 := by omega
        nlinarith
      · have hh : 8 ≤ x := by omega
        nlinarith
    · constructor <;> by_contra! q
      · have hh : y ≤ -5 := by omega
        nlinarith
      · have hh : 5 ≤ y := by omega
        nlinarith
  rw [reps,hs,Set.ncard_coe_finset]

theorem boardA {n : ℤ} (hn : n ≤ 59) :
    reps A n = ((board.filter fun v => A v = n).card : ℤ) := by
  apply board_count _ hn
  · intro x y
    simp only [A]
    nlinarith [sq_nonneg (x+12*y)]
  · intro x y
    simp only [A]
    nlinarith [sq_nonneg (2*x+y),sq_nonneg y]

theorem boardB {n : ℤ} (hn : n ≤ 59) :
    reps B n = ((board.filter fun v => B v = n).card : ℤ) := by
  apply board_count _ hn
  · intro x y
    simp only [B]
    nlinarith [sq_nonneg (x+6*y),sq_nonneg x]
  · intro x y
    simp only [B]
    nlinarith [sq_nonneg (4*x+y)]

theorem seeds : reps A 13 = 0 ∧ reps B 13 = 2 ∧ reps A 59 = 4 ∧ reps B 59 = 0 := by
  rw [boardA (by decide : (13:ℤ) ≤ 59),boardB (by decide : (13:ℤ) ≤ 59),
    boardA le_rfl,boardB le_rfl]
  decide +kernel

def pair (n : ℤ) := (reps A n,reps B n)

theorem corner {n : ℤ} (h₂ : ¬ 2 ∣ n) (h₃ : ¬ 3 ∣ n) (i j : ℕ) :
    mass (2^i*(3^j*n)) = ((i:ℤ)+1)*((j:ℤ)+1)*mass n := by
  rw [mixed_grid,(mixed_away h₂ h₃).1,mass_away (by decide) two_balance h₂,
    mass_away (by decide) three_balance h₃]
  ring

theorem rays {n : ℤ} (h₂ : ¬ 2 ∣ n) (h₃ : ¬ 3 ∣ n) (k : ℕ) :
    let m := ((k:ℤ)+3)*mass n
    pair (2^k*(36*n)) = (m,m) ∧ pair (3^k*(36*n)) = (m,m) := by
  have h₁ := corner h₂ h₃ (k+2) 2
  have h₄ := corner h₂ h₃ 2 (k+2)
  rw [show (2:ℤ)^(k+2)*(3^2*n) = 2^k*(36*n) by ring] at h₁
  rw [show (2:ℤ)^2*(3^(k+2)*n) = 3^k*(36*n) by ring] at h₄
  have hp : ¬(3:ℤ) ∣ 2^(k+2)*n := by
    intro hd
    rcases (show Prime (3:ℤ) by norm_num).dvd_or_dvd hd with e|e
    · exact absurd ((show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow e) (by decide)
    · exact h₃ e
  have hq : ¬(2:ℤ) ∣ 3^(k+2)*n := by
    intro hd
    rcases (show Prime (2:ℤ) by norm_num).dvd_or_dvd hd with e|e
    · exact absurd ((show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow e) (by decide)
    · exact h₂ e
  have hx := neutral (by decide) three_balance hp
  have hy := neutral (by decide) two_balance hq
  rw [show (3:ℤ)^2*(2^(k+2)*n) = 2^k*(36*n) by ring] at hx
  rw [show (2:ℤ)^2*(3^(k+2)*n) = 3^k*(36*n) by ring] at hy
  norm_num at h₁ h₄
  unfold mass at h₁ h₄
  unfold diff at hx hy
  dsimp only [pair,mass]
  constructor <;> apply Prod.ext <;> dsimp <;> linarith

theorem diagonal {n : ℤ} (h₂ : ¬ 2 ∣ n) (h₃ : ¬ 3 ∣ n) :
    pair (6*(36*n)) = (reps A n + 5*mass n,reps B n + 5*mass n) := by
  obtain ⟨_,ha,hb⟩ := turn_grid n 1 1
  obtain ⟨hc,hd⟩ := mixed_away h₂ h₃
  unfold sumRise at hd
  norm_num at ha hb
  rw [show 6*(36*n) = 8*(27*n) by ring]
  unfold pair
  rw [ha,hb,hc]
  apply Prod.ext <;> dsimp <;> linarith

theorem invisible (k : ℕ) :
    let m : ℤ := 4*((k:ℤ)+3)
    pair (2^k*468) = (m,m) ∧ pair (3^k*468) = (m,m) ∧
    pair (2^k*2124) = (m,m) ∧ pair (3^k*2124) = (m,m) := by
  obtain ⟨a,b,c,d⟩ := seeds
  have u := rays (n:=13) (by decide) (by decide) k
  have v := rays (n:=59) (by decide) (by decide) k
  norm_num [mass,a,b,c,d,mul_comm (4:ℤ)] at u v ⊢
  exact ⟨u.1,u.2,v⟩

theorem visible : pair (6*468) = (20,22) ∧ pair (6*2124) = (24,20) := by
  obtain ⟨a,b,c,d⟩ := seeds
  have u := diagonal (n:=13) (by decide) (by decide)
  have v := diagonal (n:=59) (by decide) (by decide)
  norm_num [mass,a,b,c,d] at u v ⊢
  exact ⟨u,v⟩

#print axioms seeds
#print axioms rays
#print axioms diagonal
#print axioms invisible
#print axioms visible
end FieldTarget.CylinderThesis.Ellipse.Crossing
