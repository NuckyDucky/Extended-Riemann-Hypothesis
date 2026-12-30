module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
## A three-way signed split

The vector (u, v, v) gives the numbers of choices with residues 0, 1 and 2.
A sign invisible to a row doubles each count. A visible sign translates
the vector by +1 and -1 and adds the results, giving (2v, u+v, u+v).
At fixed total size the latter operation strictly increases the sum of
the powers for 0 < p < 1, unless the incoming counts coincide.
-/
@[expose] public section
namespace PrimeOrb.Split

theorem strict_mid {p a b : ℝ} (hp : 0 < p) (hq : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    a ^ p + b ^ p < 2 * ((a+b)/2) ^ p := by
  have h := (Real.strictConcaveOn_rpow hp hq).2
    (show a ∈ Set.Ici 0 from ha) (show b ∈ Set.Ici 0 from hb)
    hne (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1:ℝ)/2*a+1/2*b = (a+b)/2 by ring] at h
  linarith only [h]

theorem mixing {p a b : ℝ} (hp : 0 < p) (hq : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    (2*a)^p + 2*(2*b)^p < (2*b)^p + 2*(a+b)^p := by
  have h := strict_mid hp hq (a := 2*a) (b := 2*b)
    (by linarith) (by linarith) (by intro e; apply hne; linarith)
  rw [show (2*a+2*b)/2 = a+b by ring] at h
  linarith only [h]

/-- The count at residue zero and the common count at either other residue. -/
noncomputable def visible (n : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (1,0) (fun _ r => (2*r.2,r.1+r.2)) n

theorem visible_step (m : ℕ) :
    visible (m+1) = (2*(visible m).2,(visible m).1+(visible m).2) := rfl

theorem different (m : ℕ) : (visible m).1 ≠ (visible m).2 := by
  induction m with
  | zero => decide
  | succ n ih =>
    simp only [visible_step]
    omega

/-- n already visible, u not visible. -/
noncomputable def split (n u : ℕ) : ℕ × ℕ :=
  (2^u*(visible n).1,2^u*(visible n).2)

theorem mass (n u : ℕ) : (split n u).1 + 2*(split n u).2 = 2^(n+u) := by
  have h : (visible n).1 + 2*(visible n).2 = 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      simp only [visible_step,pow_succ]
      omega
  simp only [split,pow_add,← h]
  ring

noncomputable def score (p : ℝ) (n u : ℕ) :=
  ((split n u).1 : ℝ)^p + 2*((split n u).2 : ℝ)^p

theorem see_more {p : ℝ} (hp : 0 < p) (hq : p < 1) (n u : ℕ) :
    score p n (u+1) < score p (n+1) u := by
  let a := (2:ℝ)^u * (visible n).1
  let b := (2:ℝ)^u * (visible n).2
  have h : a ≠ b := by
    intro he
    have hn : ((visible n).1:ℝ) = (visible n).2 :=
      mul_left_cancel₀ (show (2:ℝ)^u ≠ 0 by positivity) he
    exact different n (by exact_mod_cast hn)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have inc := mixing hp hq ha hb h
  unfold a b at inc
  simp only [score,split,visible_step,pow_succ]
  push_cast
  convert inc using 1 <;> ring_nf

/-- All choices with at most m visible signs are bounded by seeing m. -/
theorem most {p : ℝ} (hp : 0 < p) (hq : p < 1) (n d u : ℕ) :
    score p n (d+u) ≤ score p (n+d) u := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_add, Nat.add_succ, ← Nat.succ_add n d]
    exact (see_more hp hq n (d+u)).le.trans (ih (n+1))

theorem actual_counts :
    split 26 1 = (44739244,44739242) ∧
    split 27 0 = (44739242,44739243) := by
  decide

theorem last_sign {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    (44739244:ℝ)^p + 2*(44739242:ℝ)^p <
      (44739242:ℝ)^p + 2*(44739243:ℝ)^p := by
  have h := see_more hp hq 26 0
  change score p 26 1 < score p 27 0 at h
  rw [score,score,actual_counts.1,actual_counts.2] at h
  norm_num at h
  exact h

#print axioms strict_mid
#print axioms see_more
#print axioms most
#print axioms actual_counts
#print axioms last_sign
end PrimeOrb.Split
