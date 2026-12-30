import GreenQuatGuardFlow

/-! Direct log mesh for the original prime tests. At each join, a pure
quaternion square measures the contrast and the signed sum is retained.
The approximation error is at most the mesh times total length divided
by the field degree, independently of the number or spacing of primes. -/
noncomputable section
namespace GreenQuatGuard
open MeasureTheory Real Finset Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

def turn (x : ℝ) : Quaternion ℝ := ⟨0,0,0,x⟩
def contrast (x : ℝ) := Real.sqrt (-((turn x)^2).re)
def fee (x y : ℝ) := max (contrast (x-y)-contrast (x+y)) 0 / 2

theorem contrast_eq (x : ℝ) : contrast x = |x| := by
  rw [contrast,pow_two,Quaternion.re_mul]
  simp [turn,← sq,Real.sqrt_sq_eq_abs]

theorem join_price (x y : ℝ) :
    max (x+y) 0 + fee x y = max x 0 + max y 0 := by
  rw [fee,contrast_eq,contrast_eq]
  simp only [max_def,abs_eq_max_neg]
  split_ifs <;> linarith

/-- Each leaf samples a single signed arithmetic excess at its right endpoint.
The recursive state is signed net and accumulated cancellation. -/
def read (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, a, b => ((b-a)*f b,0)
  | n+1, a, b =>
    let L := read f n a ((a+b)/2)
    let R := read f n ((a+b)/2) b
    (L.1+R.1,L.2+R.2+fee L.1 R.1)

def price (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :=
  max (read f n a b).1 0 + (read f n a b).2

theorem price_join (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    price f (n+1) a b = price f n a ((a+b)/2) + price f n ((a+b)/2) b := by
  simp only [price,read]
  linarith only [join_price (read f n a ((a+b)/2)).1 (read f n ((a+b)/2) b).1]

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)
variable {K : Type} [Field K] [NumberField K] (g : Gal(K/ℚ))

theorem enlarge {u b h η : ℝ} (h₀ : 0 ≤ η) (hu : u ≤ b) (hb : b-u ≤ η) :
    excess s g h u ≤ max (err s g (h+η) b) 0 + η / Module.finrank ℚ K := by
  have he : back (pool s) (primeWeight g⁻¹) (center s) 0 h u ≤
      back (pool s) (primeWeight g⁻¹) (center s) 0 (h+η) b := by
    refine sum_le_sum fun p _ => ?_
    unfold box
    rw [Set.indicator_apply]
    split
    next hm =>
      rw [Set.indicator_of_mem (show b ∈ Set.Icc (0+center s p) (h+η+center s p) from
        ⟨hm.1.trans hu, by linarith only [hm.2,hb]⟩)]
    next => exact box_nn (primeWeight_nonneg _ _) _ _ _
  unfold excess err
  apply max_le
  · refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
    rw [add_div]
    linarith
  · exact add_nonneg (le_max_right _ _) (by positivity)

theorem quadrature {a b h η : ℝ} (h₀ : 0 ≤ η) (hab : a ≤ b) (n : ℕ)
    (hw : b-a ≤ (2:ℝ)^n * η) :
    (∫ u in Set.Icc a b, excess s g h u) ≤
      price (err s g (h+η)) n a b + (b-a)*(η / Module.finrank ℚ K) := by
  have hmeas (a b : ℝ) : IntegrableOn (excess s g h) (Set.Icc a b) :=
    (err_meas s g _ (f := id) measurable_id h).pos_part
  induction n generalizing a b with
  | zero =>
    rw [pow_zero,one_mul] at hw
    have he := setIntegral_mono_on (hmeas a b)
      (g := fun _ => max (err s g (h+η) b) 0 + η / Module.finrank ℚ K)
      (integrableOn_const (by simp)) measurableSet_Icc
      (fun u hu => enlarge s g h₀ hu.2 (by linarith only [hw,hu.1]))
    rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul,mul_add,
        mul_max_of_nonneg _ _ (sub_nonneg.mpr hab),mul_zero] at he
    simpa only [price,read,add_zero] using he
  | succ n ih =>
    let m := (a+b)/2
    have hl : a ≤ m := by unfold m; linarith
    have hr : m ≤ b := by unfold m; linarith
    rw [pow_succ] at hw
    have hL := ih hl (by unfold m; linarith)
    have hR := ih hr (by unfold m; linarith)
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_iff_integrableOn_Icc_of_le hl |>.mpr (hmeas _ _))
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr |>.mpr (hmeas _ _)),
        intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hr,
        ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,price_join]
    unfold m at *
    linarith only [hL,hR]

/-- A finite signed prime sum. Its arguments do not involve either band. -/
def sample (b m : ℕ) (h u : ℝ) :=
  let D : {p : Nat.Primes | p.val ≤ ⌊Xval b m * (b:ℝ)^2⌋₊}.Finite :=
    (Set.finite_Iic _).preimage Nat.Primes.coe_nat_injective.injOn
  back D.toFinset (primeWeight g⁻¹) (fun p => log p.val - log (Xval b m)) 0 h u -
    h / Module.finrank ℚ K

/-- Every failure of a scale guard forces a large recursive price on
a fixed-width log mesh, with no dilation or core remaining. -/
theorem detect (hq : 1 < q) (hex : s.Excess g) (n : ℕ) {η : ℝ}
    (h₀ : 0 ≤ η) (hc : η ≤ P.c/4)
    (hw : 4*log s.b ≤ (2:ℝ)^n * η)
    (ht : log q * (4*log s.b * (η / Module.finrank ℚ K)) ≤
      (P.c^3/16) * log s.m * (s.b/s.m)) :
    (P.c^3/16) * log s.m * (s.b/s.m) ≤
      log q * price (sample g s.b s.m (P.c/2)) n (-2*log s.b) (2*log s.b) := by
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  have hb : 0 < log s.b := log_pos (by exact_mod_cast (show 1 < s.b from s.b_ge))
  have hm : 0 < log s.m := log_pos (by exact_mod_cast (show 1 < s.m from s.m_ge))
  have hcp := P.c_pos
  have he := integrated s g (h := P.c/2-η) (by linarith) (by linarith) hex
  have hi := quadrature s g (h := P.c/2-η) h₀
    (show -2*log s.b ≤ 2*log s.b by linarith) n (by linarith only [hw])
  rw [sub_add_cancel, show 2*log s.b - -2*log s.b = 4*log s.b by ring] at hi
  have hv := he.trans (mul_le_mul_of_nonneg_left hi hq'.le)
  have hh : P.c^2/8 ≤ (P.c-(P.c/2-η))*(P.c/2-η) :=
    le_trans (by apply le_of_eq; ring : P.c^2/8 ≤ P.c/2*(P.c/4))
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith))
  have hz := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (show 0 ≤ (s.b:ℝ)/s.m by positivity))
    (mul_pos hcp hm).le
  change _ ≤ log q * price (err s g (P.c/2)) n (-2*log s.b) (2*log s.b)
  linarith only [hz,hv,ht]

#print axioms detect
#print axioms contrast_eq
#print axioms join_price
#print axioms price_join
#print axioms enlarge
#print axioms quadrature
end GreenQuatGuard
