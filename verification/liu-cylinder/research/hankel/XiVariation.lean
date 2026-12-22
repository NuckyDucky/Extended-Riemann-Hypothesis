import XiWindow
import CylinderPair
noncomputable section
namespace XiVariation
open FieldTarget.CylinderThesis.TurnPulse Finset

def P (a : ℕ → ℝ) (X : ℝ) :=
  (Real.log 2 / 2)*X - ∑ m ∈ Finset.Icc 1 ⌊2*X⌋₊, a m * tent (1/2) (X/m)

lemma step {x y n m : ℝ} (hx : 0 < x) (hm : 0 < m)
    (hxy : x ≤ y) (hy : y ≤ x+n) :
    tent (1/2) (x/m) - tent (1/2) (y/m) ≤ n/x := by
  have hn : 0 ≤ n := by linarith
  have h0 : 0 ≤ n/x := div_nonneg hn hx.le
  have hh : x/m ≤ y/m := div_le_div_of_nonneg_right hxy hm.le
  by_cases h : x ≤ 2*m
  · have hd : y/m - x/m ≤ 2*(n/x) := by
      rw [← sub_div]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (show y-x ≤ n by linarith) hx.le]
    unfold tent
    rw [sub_le_iff_le_add]
    apply max_le (by positivity)
    have ht := le_max_right (0:ℝ) (min (y/m-1/2) (1-1/2*(y/m)))
    rcases le_total (y/m-1/2) (1-1/2*(y/m)) with hl|hl
    · rw [min_eq_left hl] at ht ⊢
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right hl] at ht ⊢
      exact (min_le_right _ _).trans (by linarith)
  · have hi : 2 ≤ x/m := (le_div_iff₀ hm).mpr (by linarith)
    unfold tent
    have hl : min (x/m-1/2) (1-1/2*(x/m)) ≤ 0 := (min_le_right _ _).trans (by linarith)
    rw [max_eq_left hl]
    exact sub_le_self _ (le_max_left _ _) |>.trans h0

theorem variation (a : ℕ → ℝ) (d : ℝ) (hd : 0 ≤ d) (ha : ∀ m, 0 ≤ a m)
    (hb : ∀ m, a m ≤ d * Real.log m) (θ : ℝ) (ht : 1/2 < θ) (_ht' : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ Finset.Ico n (n^2),
      ∀ y ∈ Set.Icc ((n:ℝ)*k) ((n:ℝ)*k+n), P a y ≤ P a ((n:ℝ)*k) + C*y^θ := by
  let e := θ-1/2
  have he : 0 < e := sub_pos.mpr ht
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let D := d*(Real.log 2+1/e)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨Real.log 2 / 2 + 2*D, by positivity, ?_⟩
  intro n hn k hk y hy
  let x : ℝ := n*(k:ℝ)
  have hnk : (n:ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnx : (n:ℝ)^2 ≤ x := by unfold x; nlinarith
  have hx : 0 < x := by nlinarith
  obtain ⟨hxy,hyx⟩ : x ≤ y ∧ y ≤ x + n := hy
  have hy1 : 1 ≤ y := by nlinarith
  have hyp : 0 < y := by linarith
  have he1 : 1 ≤ y^e := Real.one_le_rpow hy1 he.le
  have hs : (n:ℝ) ≤ y^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (hnx.trans hxy)
  have hnθ : (n:ℝ)*y^e ≤ y^θ := by
    calc
      _ ≤ y^(1/2:ℝ)*y^e := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by rw [← Real.rpow_add hyp]; unfold e; ring_nf
  let S := Finset.Icc 1 ⌊2*x⌋₊
  let f := fun (t : ℝ) (m : ℕ) => a m * tent (1/2) (t/m)
  have hsub : S ⊆ Finset.Icc 1 ⌊2*y⌋₊ := by
    intro m hm
    obtain ⟨l,r⟩ := mem_Icc.mp hm
    exact mem_Icc.mpr ⟨l,r.trans (Nat.floor_mono (by linarith : 2*x ≤ 2*y))⟩
  have hsum := sum_le_sum_of_subset_of_nonneg (f := f y) hsub
    (fun m _ _ => mul_nonneg (ha m) (le_max_left _ _))
  have hdiff : ∑ m ∈ S, f x m - ∑ m ∈ S, f y m ≤ 2*D*y^θ := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _m ∈ S, D*y^e*(n/x) := by
        apply sum_le_sum
        intro m hm
        obtain ⟨l,r⟩ := mem_Icc.mp hm
        have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hm2 : (m:ℝ) ≤ 2*y := (Nat.le_floor_iff (by positivity : 0 ≤ 2*x)).mp r |>.trans (by linarith)
        have hlog := Real.log_le_log hp hm2
        rw [Real.log_mul (by norm_num) hyp.ne'] at hlog
        have hb' : a m ≤ D*y^e := by
          apply (hb m).trans
          unfold D
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hd
          have hi := Real.log_le_rpow_div hyp.le he
          rw [add_mul, one_div, inv_mul_eq_div]
          nlinarith [mul_le_mul_of_nonneg_left he1 hl]
        unfold f
        rw [← mul_sub]
        exact (mul_le_mul_of_nonneg_left (step hx hp hxy hyx) (ha m)).trans
          (mul_le_mul_of_nonneg_right hb' (by positivity))
      _ = (S.card:ℝ)*(D*y^e*(n/x)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2*x)*(D*y^e*(n/x)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa [S,Nat.card_Icc] using Nat.floor_le (by positivity : 0 ≤ 2*x)
      _ = 2*D*((n:ℝ)*y^e) := by field_simp
      _ ≤ _ := by rw [mul_assoc (2:ℝ) D]; nlinarith [mul_le_mul_of_nonneg_left hnθ hD]
  change Real.log 2/2*y - ∑ m ∈ Finset.Icc 1 ⌊2*y⌋₊, f y m ≤
    Real.log 2/2*x - ∑ m ∈ S, f x m + (Real.log 2/2+2*D)*y^θ
  have hlast : y-x ≤ y^θ := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hlast hl]
#print axioms variation
end XiVariation
