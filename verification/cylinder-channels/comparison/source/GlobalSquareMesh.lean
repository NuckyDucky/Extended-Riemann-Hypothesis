import SquareMesh
import SquareSeparation

/-!
# One prime label across the whole window

The same square cuts work in every admissible period simultaneously.
Only the upper bound on the sample and the period window enter the choice of mesh.
-/
namespace FieldTarget.GlobalSquareMesh
open Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open private node node_info from SquareMesh

def Unique {ι : Type*} {B : ℝ} {N : ℕ} (g : Mesh B N) (P : Finset ι)
    (x : ι → ℝ) (R δ : ℝ) : Prop :=
  ∀ (t : ℝ), ∀ p ∈ P, ∀ r ∈ P, ∀ (i j : Fin N) (k l : ℤ),
    |(k:ℝ)*B| ≤ R → |(l:ℝ)*B| ≤ R →
    |x p+t-g.left i k| ≤ δ → |x r+t-g.left j l| ≤ δ → p=r

theorem make {q : ℕ} {b U δ : ℝ} {N : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    (hn : 0 < (N : ℝ)) (hu : 0 < U)
    (gap : 2*δ < 1 / (U * ((9:ℝ)*N*q)^2 * b^2)) :
    ∃ g : Mesh (Real.log q) N, ∀ (P : Finset Nat.Primes) (X : ℝ),
    (∀ p ∈ P, q < p.val ∧ (p.val:ℝ) ≤ U) →
    Unique g P (fun p => Real.log p.val - Real.log X) (Real.log b) δ := by
  have hN : 0 < N := by exact_mod_cast hn
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hq2 : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hlog : 1/2 ≤ log q := by
    have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    exact le_trans (by norm_num at h2; linarith : (1:ℝ)/2 ≤ log 2) (log_le_log (by norm_num) hq2)
  have hb0 : 0 < log q := by linarith
  let d := log q / N
  let C := 8 * (N:ℝ)
  have hc : 0 < C := by unfold C; positivity
  have hd : 0 < d := by unfold d; positivity
  have hdel : 2/C ≤ d/2 := by unfold C d; field_simp; linarith
  let a (i : ℕ) := node C (i*d)
  let cut (i : ℕ) : ℝ := if i < N then 2 * (log (a i) - log C) else log q
  have pos (i : ℕ) : 0 < a i := (node_info hc (by positivity : 0 ≤ (i:ℝ)*d)).1
  have near (i : ℕ) (hi : i ≤ N) : i*d ≤ cut i ∧ cut i ≤ i*d+d/2 := by
    rcases hi.lt_or_eq with hi | hi
    · simp only [cut, ite_eq_left hi]
      obtain ⟨_,hl,h⟩ := node_info hc (by positivity : 0 ≤ (i:ℝ)*d)
      exact ⟨hl,h.trans (by linarith)⟩
    · subst i
      simp only [cut, lt_self_iff_false, ite_false]
      rw [show (N:ℝ)*d = log q by unfold d; field_simp]
      exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
  have width (i : Fin N) : cut (i.val+1) - cut i.val ∈ Set.Icc (d/2) (2*d) := by
    have x := near i i.isLt.le
    have y := near (i.val+1) i.isLt
    push_cast at y
    constructor <;> linarith
  have mon : Monotone cut := by
    apply monotone_nat_of_le_succ
    intro n
    by_cases h : n < N
    · have hh := (width ⟨n,h⟩).1
      exact sub_nonneg.mp ((by positivity : 0 ≤ d/2).trans hh)
    · simp [cut,h,show ¬ n+1 < N by omega]
  have hz : cut 0 = 0 := by
    have hC : ⌈C⌉₊ = 8*N := by
      rw [show C = ((8*N : ℕ):ℝ) by unfold C; push_cast; rfl, Nat.ceil_natCast]
    simp [cut,hN,a,node,hC,C]
  let g : Mesh (log q) N := ⟨hb0,hN,cut,hz,by simp [cut],mon,width⟩
  have upper (i : Fin N) : (a i.val:ℝ) ≤ (9:ℝ)*N*q := by
    have hix : (i.val:ℝ)*d ≤ log q := (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr i.isLt.le) hd.le).trans_eq (by unfold d; field_simp)
    have hex : exp (i.val*d/2) ≤ q := by
      rw [← Real.le_log_iff_exp_le hq0]
      linarith
    have hva := Nat.ceil_lt_add_one (mul_nonneg hc.le (exp_pos (i.val*d/2)).le)
    change (a i.val:ℝ) < _ at hva
    have huq : 1 ≤ (N:ℝ)*q := one_le_mul_of_one_le_of_one_le hn1 (by linarith)
    have hm := mul_le_mul_of_nonneg_left hex hc.le
    unfold C at hm hva
    linarith only [hm,hva,huq]
  refine ⟨g,?_⟩
  intro P X h t p hp r hr' i j k l hk hl hi hj
  by_contra hne
  have sep := SquareSeparation.separated hq hb hu (by positivity : 0 < (9:ℝ)*N*q) hc
    (h p hp).1 (h r hr').1 (h p hp).2 (h r hr').2 (pos i.val) (pos j.val)
    (upper i) (upper j) hk hl hne
  have left (u : Fin N) (m : ℤ) :
      g.left u m = 2*(log (a u.val)-log C) + m*log q := by
    simp [Mesh.left,g,cut,u.isLt]
  rw [left] at hi hj
  exact (gap.trans_le sep).not_ge (abs_le.mpr (by
    rw [abs_le] at hi hj
    constructor <;> linarith only [hi,hj]))

end FieldTarget.GlobalSquareMesh

#print axioms FieldTarget.GlobalSquareMesh.make
