import EllipseInert
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace E31.Orbit
open FieldTarget.CylinderThesis.Ellipse

def M (n : ℕ) : ℤ := 2^n - 1
def blocked (n : ℕ) := n%11 = 3 ∨ n%11 = 4 ∨ n%11 = 6 ∨ n%11 = 9 ∨ n%11 = 10
def missing (n : ℤ) := reps A n = 0 ∧ reps B n = 0
def square23 (z : ZMod 23) := ∃ u : ZMod 23, u^2 = z

private theorem squareA (p : Grid) : square23 (A p) := by
  rcases p with ⟨x,y⟩
  refine ⟨(x:ZMod 23) + 12*y, ?_⟩
  simp only [A]
  push_cast
  have h : (23 : ZMod 23) = 0 := by decide
  linear_combination ((x:ZMod 23)*y + 6*y^2)*h

private theorem squareB (p : Grid) : square23 (B p) := by
  rcases p with ⟨x,y⟩
  refine ⟨5*(x:ZMod 23) + 7*y, ?_⟩
  simp only [B]
  push_cast
  have h : (23 : ZMod 23) = 0 := by decide
  linear_combination ((x:ZMod 23)^2 + 3*x*y + 2*y^2)*h

theorem missing_of_nonsquare (n : ℤ) (h : ¬square23 n) : missing n := by
  have e (Q : Grid → ℤ) (hq : ∀ p, square23 (Q p)) : reps Q n = 0 := by
    have he : shell Q n = ∅ := by
      ext p
      simp only [shell,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      intro hp
      exact h (hp ▸ hq p)
    simp [reps,he]
  exact ⟨e A squareA,e B squareB⟩

theorem orbit (n : ℕ) : (M n : ZMod 23) = 2^(n%11) - 1 := by
  have h : (2:ZMod 23)^11 = 1 := by decide
  unfold M
  push_cast
  conv_lhs => lhs; rhs; rw [← Nat.mod_add_div n 11]
  rw [pow_add,pow_mul,h,one_pow,mul_one]

private theorem table : ∀ i : Fin 11, (¬ ∃ u : ZMod 23, u^2 = 2^i.val-1) ↔
    i.val = 3 ∨ i.val = 4 ∨ i.val = 6 ∨ i.val = 9 ∨ i.val = 10 := by
  decide +kernel

theorem obstruction_iff (n : ℕ) : ¬square23 (M n) ↔ blocked n := by
  rw [orbit]
  exact table ⟨n%11,by omega⟩

theorem blocked_missing (n : ℕ) (hn : blocked n) : missing (M n) :=
  missing_of_nonsquare _ ((obstruction_iff n).mpr hn)

theorem paired_residue (n m : ℕ) (hn : n%11 ≠ 0) (hm : (n+m)%11 = 0) :
    (¬square23 (M n) ↔ square23 (M m)) ∧ (missing (M n) ∨ missing (M m)) := by
  have he : blocked n ↔ ¬blocked m := by unfold blocked; omega
  constructor
  · rw [obstruction_iff,he,← obstruction_iff,not_not]
  · by_cases h : blocked m
    · exact Or.inr (blocked_missing m h)
    · exact Or.inl (blocked_missing n (he.mpr h))

/-- Twice the geometric quotient modulo 23² avoids division by two. -/
private theorem geometric (t : ℤ) (m : ℕ) :
    ∃ S v : ℤ, (1+23*t)^m = 1 + 23*t*S ∧
      2*S = 2*(m:ℤ) + 23*(m:ℤ)*(m-1)*t + 529*v := by
  induction m with
  | zero => exact ⟨0,0,by norm_num,by norm_num⟩
  | succ m ih =>
    obtain ⟨S,v,hS,hv⟩ := ih
    refine ⟨1+(1+23*t)*S,(1+23*t)*v+(m:ℤ)*(m-1)*t^2,?_,?_⟩
    · rw [pow_succ,hS]
      ring
    · push_cast
      linear_combination (1+23*t)*hv

theorem lift23 (k : ℕ) :
    ∃ u : ℤ, 2^(11*23^k) = 1 + (23:ℤ)^(k+1)*u ∧ u%23 = 20 := by
  induction k with
  | zero => exact ⟨89,by norm_num,by decide⟩
  | succ k ih =>
    obtain ⟨u,hu,hmod⟩ := ih
    obtain ⟨S,v,hS,hv⟩ := geometric (23^k*u) 23
    norm_num at hv
    have he : S = 23 + 529*(S/529) := by omega
    refine ⟨u*(1+23*(S/529)),?_,?_⟩
    · rw [pow_succ (23:ℕ) k, ← mul_assoc,pow_mul,hu,
        show (23:ℤ)^(k+1)*u = 23*(23^k*u) by ring,hS]
      conv_lhs => rw [he]
      ring
    · rw [show u*(1+23*(S/529)) = u + 23*(u*(S/529)) by ring]
      omega

theorem strip (k m : ℕ) :
    ∃ v : ℤ, M (11*23^k*m) = 23^(k+1)*v ∧ (v:ZMod 23) = 20*(m:ZMod 23) := by
  obtain ⟨u,hu,hm⟩ := lift23 k
  obtain ⟨S,v,hS,hv⟩ := geometric (23^k*u) m
  have hlin : 2*S = 2*(m:ℤ)+23*((m:ℤ)*(m-1)*(23^k*u))+529*v := by linear_combination hv
  have he : S%23 = (m:ℤ)%23 := by omega
  refine ⟨u*S, ?_, ?_⟩
  · rw [M,pow_mul,hu,show (23:ℤ)^(k+1)*u = 23*(23^k*u) by ring,hS]
    ring
  · have ha : (u:ZMod 23) = 20 := by
      have h : ((u-20:ℤ):ZMod 23) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by norm_num; omega)
      push_cast at h
      exact sub_eq_zero.mp h
    have hb : (S:ZMod 23) = (m:ZMod 23) := by
      have h : ((S-m:ℤ):ZMod 23) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by norm_num; omega)
      push_cast at h
      exact sub_eq_zero.mp h
    rw [Int.cast_mul,ha,hb]

private theorem missing_power (x : ℤ) (h : missing x) (k : ℕ) : missing (23^k*x) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc,missing,(counts23 _).1,(counts23 _).2]
    exact ih

private theorem character : ∀ z : ZMod 23, z ≠ 0 →
    ((∃ v : ZMod 23, v^2 = z) ↔ ¬∃ v : ZMod 23, v^2 = 20*z) := by
  decide +kernel

theorem ramified_missing (k m : ℕ) (hm : (m:ZMod 23) ≠ 0)
    (hs : square23 m) : missing (M (11*23^k*m)) := by
  obtain ⟨v,hv,he⟩ := strip k m
  rw [hv]
  apply missing_power
  apply missing_of_nonsquare
  rw [he]
  exact (character m hm).mp hs

private theorem neg_flip : ∀ z : ZMod 23, z ≠ 0 →
    ((∃ v : ZMod 23, v^2 = z) ↔ ¬∃ v : ZMod 23, v^2 = -z) := by
  decide +kernel

theorem ramified_pair (k m r : ℕ) (hm : (m:ZMod 23) ≠ 0)
    (hr : (r:ZMod 23) = -(m:ZMod 23)) :
    missing (M (11*23^k*m)) ∨ missing (M (11*23^k*r)) := by
  by_cases h : square23 m
  · exact Or.inl (ramified_missing k m hm h)
  · right
    apply ramified_missing
    · rw [hr]
      exact neg_ne_zero.mpr hm
    · rw [hr]
      exact of_not_not (fun hn => h ((neg_flip m hm).mpr hn))

theorem actual_counts (n : ℕ)
    (hn : n%11 = 3 ∨ n%11 = 4 ∨ n%11 = 6 ∨ n%11 = 9 ∨ n%11 = 10) :
    reps A ((2:ℤ)^n-1) = 0 ∧ reps B ((2:ℤ)^n-1) = 0 :=
  blocked_missing n hn

theorem eleven : reps A 2047 = 0 ∧ reps B 2047 = 0 := by
  have h := ramified_missing 0 1 (by decide) ⟨1,by decide⟩
  norm_num [missing,M] at h
  exact h

#print axioms actual_counts
#print axioms eleven
#print axioms ramified_pair
#print axioms missing_of_nonsquare
#print axioms obstruction_iff
#print axioms blocked_missing
#print axioms paired_residue
#print axioms lift23
#print axioms strip
#print axioms ramified_missing
end E31.Orbit

