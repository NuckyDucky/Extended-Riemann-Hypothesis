import GreenMixWorkflow

/-! From the four splitting classes of two quadratic characters and their
product to an exact test for the best extra mass on a common mask.
Degree and indicator identities on the support are explicit hypotheses. -/
noncomputable section
namespace GreenMix
open GreenTower GreenFixedCoverage GreenFixedCharge Finset Real
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def gain4 (d a b c e : ℝ) := d*(a-b-c-e+2*max (max b c) e)

theorem gain4_test {d : ℝ} (hd : 0 ≤ d) (a b c e r : ℝ) :
    r ≤ gain4 d a b c e ↔
      r ≤ 2*d*(a+b) - d*(a+b+c+e) ∨
      r ≤ 2*d*(a+c) - d*(a+b+c+e) ∨
      r ≤ 2*d*(a+e) - d*(a+b+c+e) := by
  have h : gain4 d a b c e = max (max (2*d*(a+b) - d*(a+b+c+e))
      (2*d*(a+c) - d*(a+b+c+e))) (2*d*(a+e) - d*(a+b+c+e)) := by
    unfold gain4
    have hmul (y : ℝ) : d*(a-b-c-e+2*y) = 2*d*(a+y) - d*(a+b+c+e) := by ring
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
      mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),← max_add_add_left,
      ← max_add_add_left,mul_max_of_nonneg _ _ hd,mul_max_of_nonneg _ _ hd,
      hmul,hmul,hmul]
  rw [h,le_max_iff,le_max_iff,or_assoc]

def classMass (M : ℕ) (w a : ℕ → ℝ) := ∑ n ∈ range M, w n * a n

structure Classes (X Y Z : Over F) (M : ℕ) (w a b c e : ℕ → ℝ) : Prop where
  degree : ∀ E ∈ ({X,Y,Z} : Finset (Over F)), (Module.finrank ℚ E.M : ℝ) =
    2*(Module.finrank ℚ F : ℝ)
  hits : ∀ n < M, w n ≠ 0 →
    hit F n = a n + b n + c n + e n ∧
    hit X.M n = a n + b n ∧ hit Y.M n = a n + c n ∧ hit Z.M n = a n + e n

private theorem weighted_eq {M : ℕ} {w x y : ℕ → ℝ}
    (h : ∀ n < M, w n ≠ 0 → x n = y n) : classMass M w x = classMass M w y := by
  apply sum_congr rfl
  intro n hn
  by_cases he : w n = 0
  · simp [he]
  rw [h n (mem_range.mp hn) he]

theorem class_test {X Y Z : Over F} {δ u : ℝ} {T : Finset ℕ} {a b c e : ℕ → ℝ}
    (hc : Classes X Y Z (top δ u) (W δ u T) a b c e) (r : ℝ) :
    let m := classMass (top δ u) (W δ u T)
    r ≤ gain4 (Module.finrank ℚ F : ℝ) (m a) (m b) (m c) (m e) ↔
      ∃ E ∈ ({X,Y,Z} : Finset (Over F)), r ≤ extra E δ u T := by
  let M := top δ u
  let w := W δ u T
  have hf : classMass M w (hit F) = classMass M w (fun n => a n+b n+c n+e n) :=
    weighted_eq fun n hn hw => (hc.hits n hn hw).1
  have hx : classMass M w (hit X.M) = classMass M w (fun n => a n+b n) :=
    weighted_eq fun n hn hw => (hc.hits n hn hw).2.1
  have hy : classMass M w (hit Y.M) = classMass M w (fun n => a n+c n) :=
    weighted_eq fun n hn hw => (hc.hits n hn hw).2.2.1
  have hz : classMass M w (hit Z.M) = classMass M w (fun n => a n+e n) :=
    weighted_eq fun n hn hw => (hc.hits n hn hw).2.2.2
  simp only [classMass,M,w,mul_add,sum_add_distrib] at hf hx hy hz
  dsimp only
  rw [gain4_test (Nat.cast_nonneg _)]
  simp only [exists_mem_insert,mem_singleton,exists_eq_left,extra,splitMass,
    hc.degree X (by simp),hc.degree Y (by simp),hc.degree Z (by simp),hf,hx,hy,hz,classMass]

#print axioms gain4_test
#print axioms class_test
end GreenMix
