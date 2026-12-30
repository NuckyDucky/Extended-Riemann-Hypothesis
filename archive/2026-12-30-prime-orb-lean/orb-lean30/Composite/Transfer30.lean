import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.Calculus.MeanValue
import Composite30
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

namespace OrbComposite30
open Filter Topology

/-- Under the two input estimates from §95 the reading is bounded on
both sides precisely at one weight. The grid is any fixed s>0. -/
theorem grid (S S₁ : ℕ → ℝ) (τ Γ δ s E F : ℝ)
    (hg : 0 < Γ) (hd : δ < 1) (hs : 0 < s)
    (full : ∀ m : ℕ, |S₁ m + Γ * (1 - 2 * δ / 3) * (s*Real.log (m+1)) / 2| ≤ E)
    (sq : ∀ m : ℕ, |S m - S₁ m -
       (1-τ)*Γ*(1-2*δ/3)*(s*Real.log (m+1))| ≤ F) :
    (∃ C : ℝ, ∀ m, |S m| ≤ C) ↔ τ = 1/2 := by
  let k := (1/2-τ)*Γ*(1-2*δ/3)
  have h (m : ℕ) : |S m - k * (s*Real.log (m+1))| ≤ E+F :=
    drift _ _ _ _ _ _ _ _ (full m) (sq m)
  constructor
  · rintro ⟨C,hC⟩
    apply (unique Γ δ τ hg hd).mp
    change k = 0
    by_contra hk
    have hk' : 0 < |k| * s := mul_pos (abs_pos.mpr hk) hs
    obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp ((C+E+F)/(|k| * s)))
    have hl : (C+E+F)/(|k| * s) < Real.log (m+1) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr (by linarith)
    have hb : |k * (s*Real.log (m+1))| ≤ C + (E+F) := by
      have ht := abs_sub_le (k * (s*Real.log (m+1))) (S m) 0
      rw [sub_zero,sub_zero,abs_sub_comm] at ht
      exact ht.trans ((add_le_add (h m) (hC m)).trans_eq (add_comm _ _))
    have hlog : 0 ≤ Real.log ((m:ℝ)+1) := Real.log_nonneg (by simp)
    rw [abs_mul k, abs_mul s, abs_of_pos hs, abs_of_nonneg hlog] at hb
    have hp := (div_lt_iff₀ hk').mp hl
    linarith only [hp,hb]
  · intro he
    subst τ
    exact ⟨E+F,fun m => half _ _ _ _ _ _ _ (full m) (sq m)⟩

/-- §96. The upper integer test and the real absolute test are equivalent
given endpoint quadrature, within-cell control and the sampled implication. -/
theorem interpolate (C : ℝ → ℝ) (S : ℕ → ℝ) (Γ E F : ℝ) (hg : 0 < Γ)
    (sample : ∀ n : ℕ, |Γ * C (n+1) - S n| ≤ E)
    (cell : ∀ n : ℕ, ∀ x : ℝ, ↑n+1 ≤ x → x < ↑n+2 → |C x-C (n+1)| ≤ F)
    (upgrade : (∃ M, ∀ n, S n ≤ M) → ∃ B, ∀ n, |S n| ≤ B) :
    (∃ M, ∀ n : ℕ, C (n+1) ≤ M) ↔ ∃ B, ∀ x : ℝ, 1 ≤ x → |C x| ≤ B := by
  constructor
  · rintro ⟨M,hM⟩
    obtain ⟨B,hB⟩ := upgrade ⟨Γ*M+E,fun n => by
      linarith [(abs_le.mp (sample n)).1,mul_le_mul_of_nonneg_left (hM n) hg.le]⟩
    refine ⟨(E+B)/Γ+F,fun x hx => ?_⟩
    let n := ⌊x-1⌋₊
    have hlo : (n:ℝ) ≤ x-1 := Nat.floor_le (by linarith)
    have hhi : x-1 < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have h1 : |C (n+1)| ≤ (E+B)/Γ := by
      rw [le_div_iff₀ hg,mul_comm,← abs_of_pos hg,← abs_mul]
      have ht := abs_sub_le (Γ*C (n+1)) (S n) 0
      simp only [sub_zero] at ht
      exact ht.trans (add_le_add (sample n) (hB n))
    have ht := abs_sub_le (C x) (C (n+1)) 0
    simp only [sub_zero] at ht
    linarith [cell n x (by linarith) (by linarith)]
  · rintro ⟨B,hB⟩
    exact ⟨B,fun n => (le_abs_self _).trans (hB _ (by simp))⟩

/-- §104. From one accurate point and a local variation estimate,
recover a block of consecutive integers, allowing either side of ξ. -/
theorem run (X Y ξ r E L c : ℝ) (C : ℝ → ℝ)
    (hx : 0 ≤ X) (hr : 0 < r) (hw : 4*r ≤ Y-X)
    (ha : X ≤ ξ) (hb : ξ ≤ Y) (hl : 0 ≤ L)
    (close : |C ξ-c| ≤ E)
    (vary : ∀ x, X ≤ x → x ≤ Y → |C x-C ξ| ≤ L * |x-ξ|) :
    ∃ N : ℕ, ∀ j : ℕ, j < ⌊r⌋₊ →
      X ≤ ((N+j:ℕ):ℝ) ∧ ((N+j:ℕ):ℝ) ≤ Y ∧ |C ((N+j:ℕ):ℝ)-c| ≤ E+L*(2*r) := by
  obtain ⟨a,ha₁,ha₂,ha₃,ha₄⟩ : ∃ a, X ≤ a ∧ a + 2*r ≤ Y ∧ ξ-2*r ≤ a ∧ a ≤ ξ := by
    by_cases h : ξ+2*r ≤ Y
    · exact ⟨ξ,ha,h,by linarith,le_rfl⟩
    · exact ⟨ξ-2*r,by linarith,by linarith,le_rfl,by linarith⟩
  refine ⟨⌈a⌉₊, fun j hj => ?_⟩
  have hj' : (j:ℝ)+1 ≤ (⌊r⌋₊:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
  have hj'' := Nat.floor_le hr.le
  have hn := Nat.ceil_lt_add_one (hx.trans ha₁)
  have hm := Nat.le_ceil a
  let x : ℝ := ((⌈a⌉₊+j : ℕ):ℝ)
  have he : x = (⌈a⌉₊:ℝ) + j := by simp [x]
  have h₁ : X ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h₂ : x ≤ Y := by linarith
  have h₃ : |x-ξ| ≤ 2*r := by rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  refine ⟨h₁,h₂,?_⟩
  have ht := abs_sub_le (C x) (C ξ) c
  change |C x-c| ≤ _
  linarith [vary x h₁ h₂,mul_le_mul_of_nonneg_left h₃ hl]

/-- The derivative estimate belongs to P, while the perturbation of P
by a constant and a uniform error gives the asserted block for C. -/
theorem runs_from_derivative (X Y ξ r E F L c c₀ : ℝ) (C P : ℝ → ℝ)
    (hx : 0 ≤ X) (hr : 0 < r) (hw : 4*r ≤ Y-X)
    (ha : X ≤ ξ) (hb : ξ ≤ Y) (hl : 0 ≤ L)
    (close : |P ξ-c₀| ≤ E)
    (hd : ∀ x ∈ Set.Icc X Y, DifferentiableAt ℝ P x)
    (bound : ∀ x ∈ Set.Icc X Y, |deriv P x| ≤ L)
    (perturb : ∀ x ∈ Set.Icc X Y, |C x - c - (P x - c₀)| ≤ F) :
    ∃ N : ℕ, ∀ j : ℕ, j < ⌊r⌋₊ →
      X ≤ ((N+j:ℕ):ℝ) ∧ ((N+j:ℕ):ℝ) ≤ Y ∧ |C ((N+j:ℕ):ℝ)-c| ≤ E+L*(2*r)+F := by
  have hv (x : ℝ) (h₁ : X ≤ x) (h₂ : x ≤ Y) : |P x-P ξ| ≤ L * |x-ξ| := by
    have hh := (convex_Icc X Y).norm_image_sub_le_of_norm_deriv_le hd
      (C := L) (by simpa only [Real.norm_eq_abs] using bound) ⟨ha,hb⟩ ⟨h₁,h₂⟩
    simpa only [Real.norm_eq_abs] using hh
  obtain ⟨N,hN⟩ := run X Y ξ r E L c₀ P hx hr hw ha hb hl close hv
  refine ⟨N,fun j hj => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hN j hj
  refine ⟨h₁,h₂,?_⟩
  have hp := perturb _ ⟨h₁,h₂⟩
  rw [abs_le] at hp h₃ ⊢
  constructor <;> linarith

/-- §100.2, using only the cosine fixed point and its specified interval. -/
theorem dottie_upper (d : ℝ) (hd : 0 < d) (hu : d < 1) (h : Real.cos d = d) :
    d < 3/4 := by
  have hc := Real.cos_le_one_sub_sq_div_two_add_pow_four d
  rw [h] at hc
  have hh : d^2 ≤ 1 := by nlinarith
  have hp := mul_le_mul_of_nonneg_left hh (sq_nonneg d)
  by_contra! h'
  nlinarith

theorem first_five :
    (∑ n ∈ Finset.range 5, 1 / Real.sqrt ((n:ℝ)+1)) < 4 := by
  have hr (x : ℝ) (hx : 2 ≤ x) : 1 / Real.sqrt x ≤ 5/7 := by
    have h : 7/5 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    exact (div_le_iff₀ (by linarith : 0 < Real.sqrt x)).mpr (by linarith)
  have h₂ := hr 2 (by norm_num)
  have h₃ := hr 3 (by norm_num)
  have h₄ := hr 4 (by norm_num)
  have h₅ := hr 5 (by norm_num)
  norm_num [Finset.sum_range_succ] at h₂ h₃ h₄ h₅ ⊢
  linarith

theorem sign_from_series (z L C d : ℝ) (hz : z < 0) (hc : 0 < C)
    (hl : L ≤ ∑ n ∈ Finset.range 5, 1 / Real.sqrt ((n:ℝ)+1))
    (hd : 0 < d) (hu : d < 1) (h : Real.cos d = d) :
    ((z-1) - d/3 * (z*L-1) - d/3 * (C-1))/2 < -1/4 :=
  sign z L C d hz (hl.trans_lt first_five) hc hd (dottie_upper d hd hu h)

#print axioms dottie_upper
#print axioms first_five
#print axioms sign_from_series
#print axioms runs_from_derivative
#print axioms grid
#print axioms interpolate
#print axioms run
end OrbComposite30






