import RayStops

/-! ## A lower estimate for the rounded score with finitely many jumps -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes Primes.Round
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {h : ℝ} {N : ℕ} (g : Mesh h N)
variable {ι : Type} (P : Finset ι) (x w : ι → ℝ) (K : Finset ℤ)
variable (f : ℝ → ℝ)

def lowScore (t : ℝ) : ℝ :=
  ∑ i, ∑ k ∈ K, f (g.left i k)*slice g P x w i k t

def inclusion (v : ℝ) : ℝ :=
  ∑ i, ∑ k ∈ K, if g.left i k ≤ v ∧ v < g.right i k then f (g.left i k) else 0

lemma lowScore_eq (t : ℝ) :
    lowScore g P x w K f t = ∑ p ∈ P, w p * inclusion g K f (x p - t) := by
  unfold lowScore inclusion slice
  simp only [mul_sum]
  rw [sum_comm (s := P)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := K)]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro k _
  simp only [mul_ite,mul_zero,zero_mul,mul_comm]

def Near (J : Finset ℝ) (δ v : ℝ) : Prop :=
  ∃ y ∈ J, |v-y| ≤ δ

def Top (J : Finset ℝ) (δ : ℝ) (v : ℝ) : ℝ :=
  ∑ y ∈ J, if |v-y| ≤ δ then 1 else 0

lemma top_nonneg (J : Finset ℝ) (δ v : ℝ) : 0 ≤ Top J δ v := by
  apply sum_nonneg
  intro i _
  split <;> norm_num

lemma top_one {J : Finset ℝ} {δ v : ℝ} (ne : Near J δ v) : 1 ≤ Top J δ v := by
  obtain ⟨y,hy,h⟩ := ne
  exact le_trans (by simp only [ite_eq_left h]; exact le_rfl :
    (1:ℝ) ≤ if |v-y| ≤ δ then (1:ℝ) else 0)
    (single_le_sum (f := fun y => if |v-y| ≤ δ then (1:ℝ) else 0)
      (fun y _ => by split <;> norm_num) hy)

variable {M : ℝ} {J : Finset ℝ}

lemma top_cost (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ≤ M)
    {δ : ℝ} (hgap : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2*δ < |x p - x q|)
    (t : ℝ) : ∑ p ∈ P, w p * Top J δ (x p - t) ≤ J.card * M := by
  simp only [Top,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y _ => sum_ite_le_unique hM (fun p hp _ => hw p hp) ?_
  intro p hp lp q hq lq
  by_contra ne
  apply (hgap p hp q hq ne).not_ge
  rw [abs_le] at lp lq ⊢
  constructor <;> linarith

def RegularTest (h R : ℝ) (K : Finset ℤ) (J : Finset ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ v, f v ∈ Set.Icc (0:ℝ) 1) ∧
  (∀ v, ∑ k ∈ K, f (v+k*h) ≤ 1) ∧
  (∀ v, f v ≠ 0 → |v| ≤ R) ∧
  (∀ v y δ : ℝ, |v-y| ≤ δ → ¬Near J δ v → f v ≤ f y+δ)

lemma include_bound {R δ : ℝ} (hf : RegularTest h R K J f)
    (hk : ∀ k : ℤ, -(R+h) ≤ k*h → k*h ≤ R → k ∈ K)
    (hd : 2*(h/N) ≤ δ) (v : ℝ) :
    f v ≤ inclusion g K f v + δ + Top J δ v := by
  have hh := g.period_pos
  have sn := g.size_pos
  have hd0 : 0 ≤ δ := le_trans (by positivity) hd
  have pos (i : Fin N) (k : ℤ) :
      0 ≤ if g.left i k ≤ v ∧ v < g.right i k then f (g.left i k) else 0 := by
    split <;> [exact (hf.1 _).1; exact le_rfl]
  have non : 0 ≤ inclusion g K f v :=
    sum_nonneg fun i _ => sum_nonneg fun k _ => pos i k
  have top := top_nonneg J δ v
  by_cases bad : Near J δ v
  · exact (hf.1 v).2.trans ((top_one bad).trans (le_add_of_nonneg_left (add_nonneg non hd0)))
  by_cases z : f v = 0
  · rw [z]; exact add_nonneg (add_nonneg non hd0) top
  obtain ⟨l,u⟩ := abs_le.mp (hf.2.2.1 v z)
  obtain ⟨i,k,a,b⟩ := half_cover g v
  obtain ⟨c,d⟩ := g.bounds i k
  have kin := hk k (by linarith) (by linarith)
  have dist : |v - g.left i k| ≤ δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr a)]
    linarith [(g.length i k).2]
  have one : f (g.left i k) ≤ inclusion g K f v := by
    unfold inclusion
    refine le_trans ?_ (single_le_sum (fun j _ => sum_nonneg fun l _ => pos j l) (mem_univ i))
    refine le_trans ?_ (single_le_sum (fun l _ => pos i l) kin)
    rw [ite_eq_left ⟨a,b⟩]
  exact (hf.2.2.2 v _ _ dist bad).trans ((add_le_add_left one _).trans (le_add_of_nonneg_right top))

theorem cost {R δ : ℝ} (hf : RegularTest h R K J f)
    (hk : ∀ k : ℤ, -(R+h) ≤ k*h → k*h ≤ R → k ∈ K)
    (hd : 2*(h/N) ≤ δ) (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc (0:ℝ) M)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2*δ < |x p - x q|) (t : ℝ) :
    ∑ p ∈ P, w p * f (x p-t) ≤ lowScore g P x w K f t + (∑ p ∈ P, w p)*δ+J.card*M := by
  rw [lowScore_eq,sum_mul]
  refine le_trans (b := ∑ p ∈ P, w p *
      (inclusion g K f (x p-t)+δ+Top J δ (x p-t))) ?_ ?_
  · exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (include_bound g K f hf hk hd _) (hw p hp).1
  simp only [mul_add,sum_add_distrib]
  exact add_le_add le_rfl (top_cost P x w hM (fun p hp => (hw p hp).2) hgap t)

#print axioms lowScore_eq
#print axioms top_cost
#print axioms include_bound
#print axioms cost
end OrbArithmetic.Sharp
