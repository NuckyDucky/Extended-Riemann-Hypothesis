import XiPersistent
import XiDyadic

noncomputable section
namespace XiTent
open Finset NumberField XiDyadic
variable (K : Type) [Field K] [NumberField K]

lemma oscillation_S {n : ℕ} (hn : 2 ≤ n) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ x+n) (hb : y ≤ (n:ℝ)^4) :
    |S (XiReduced.a K 0) y - S (XiReduced.a K 0) x| ≤
      (2*n:ℝ) * ((Module.finrank ℚ K:ℝ) * (4 * Real.log n)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog := Real.log_nonneg hn'
  have hs : Icc 1 ⌊x⌋₊ ⊆ Icc 1 ⌊y⌋₊ :=
    fun _ h => mem_Icc.mpr ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2.trans (Nat.floor_mono hxy)⟩
  let B := Icc 1 ⌊y⌋₊ \ Icc 1 ⌊x⌋₊
  have hc : B.card ≤ 2*n := by
    have hh : (⌊y⌋₊:ℝ) < (⌊x⌋₊:ℝ) + 2*n := by
      linarith [Nat.floor_le (hx.trans hxy), Nat.lt_floor_add_one x]
    have h : ⌊y⌋₊ < ⌊x⌋₊ + 2*n := by exact_mod_cast hh
    unfold B
    rw [card_sdiff_of_subset hs, Nat.card_Icc, Nat.card_Icc]
    omega
  unfold S
  rw [← sum_sdiff_eq_sub hs, abs_of_nonneg (sum_nonneg (fun m _ => XiReduced.a_nonneg K 0 m))]
  calc
    _ ≤ ∑ _m ∈ B, (Module.finrank ℚ K:ℝ) * (4 * Real.log n) := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hm1,hm2⟩ := mem_Icc.mp (mem_sdiff.mp hm).1
      have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm1)
      have hm' : (m:ℝ) ≤ y := (Nat.le_floor_iff (hx.trans hxy)).mp hm2
      have hl := Real.log_le_log hp (hm'.trans hb)
      rw [Real.log_pow] at hl
      exact (XiReduced.a_le K 0 m).trans (mul_le_mul_of_nonneg_left
        (by norm_num at hl; exact hl) (by positivity))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem oscillation {n j : ℕ} (hn : 2 ≤ n) (hj : n ≤ j) (hj' : j < 2*n^2)
    {y : ℝ} (hy : y ∈ Set.Icc ((n:ℝ)*j) ((n:ℝ)*(↑(j+1:ℕ)))) :
    |XiDyadic.Δ (XiReduced.a K 0) y - XiDyadic.Δ (XiReduced.a K 0) ((n:ℝ)*j)| ≤
      (n:ℝ)*(1+ 16*(Module.finrank ℚ K:ℝ)*Real.log n) := by
  have hj0 : 0 < j := by omega
  have hx : 0 ≤ (n:ℝ)*j := by positivity
  obtain ⟨hl,hu⟩ := hy
  have hpow : n * (j+1) ≤ n^4 := by
    calc
      _ ≤ n * (2*n^2) := Nat.mul_le_mul_left _ hj'
      _ ≤ n * (n*n^2) := by gcongr
      _ = _ := by ring
  have hb : y ≤ (n:ℝ)^4 := hu.trans (by exact_mod_cast hpow)
  push_cast at hu
  have h₁ := oscillation_S K hn hx hl (by linarith) hb
  have h₂ := oscillation_S K hn (show 0 ≤ (n:ℝ)*j/2 by linarith) (show (n:ℝ)*j/2 ≤ y/2 by linarith)
    (by linarith) (by linarith)
  unfold XiDyadic.Δ
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

#print axioms oscillation
end XiTent
