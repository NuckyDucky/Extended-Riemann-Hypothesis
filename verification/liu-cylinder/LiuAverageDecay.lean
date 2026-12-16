import LiuAverageZeta
import LiuAverageMesh
import LiuAverageRate

/-!
An unconditional exponential estimate for the rational Gaussian part
uses only a fixed disk at the pole. Its rate is proportional to δ².
The estimate for the combined field coefficients is separate.
-/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Real LiuPrime Finset

theorem local_exponents {δ r T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 < T) (hv : 4 ≤ beta δ*T)
    {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T) :
    let u := T-(i:ℝ)/T
    let v := beta δ*T
    let a := beta δ*r^2/16
    let D := beta δ*r^2/8*T
    v*r ≤ u ∧ -u*r + v/2*r^2 ≤ -D ∧
    u*a + v/2*a^2 - (v/2-1)*r^2 ≤ -D := by
  obtain ⟨hb,hb',_⟩ := mesh_width hd hδ
  have hvr := mul_le_mul_of_nonneg_left hr' (mul_pos hb ht).le
  have hsmall := mul_le_mul_of_nonneg_right (hb'.trans hδ) ht.le
  have hm := mul_le_mul_of_nonneg_right hδ ht.le
  have hu : beta δ*T*r ≤ T-(i:ℝ)/T := by linarith
  have hs : r^2 ≤ 1 := by nlinarith
  have ha : beta δ*r^2/16 ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hs hb.le]
  have ha' : 0 < beta δ*r^2/16 := by positivity
  have hx : 0 ≤ (i:ℝ)/T := by positivity
  dsimp only
  refine ⟨hu,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hu hr.le, mul_pos (mul_pos hb ht) (sq_pos_of_pos hr)]
  · have h1 := mul_le_mul_of_nonneg_right (sub_le_self T hx) ha'.le
    have h2 := mul_le_mul_of_nonneg_right (show beta δ*T ≤ T by linarith) (sq_nonneg (beta δ*r^2/16))
    have h3 := mul_le_mul_of_nonneg_left (show (beta δ*r^2/16)^2 ≤ beta δ*r^2/16 by
      rw [sq]; exact mul_le_of_le_one_right ha'.le ha) ht.le
    have h4 := mul_le_mul_of_nonneg_right hv (sq_nonneg r)
    linarith only [h1,h2,h3,h4,mul_pos ha' ht]

theorem local_rate {r δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (hr : 0 < r) (hr' : r ≤ 1)
    {c : ℕ → ℝ} (hpos : ∀ m, 0 ≤ c m)
    (hc : ∀ a : ℝ, 0 < a → Summable (lineMass c a))
    (he : ∀ a : ℝ, 0 < a → a ≤ r → extendsOn c r a r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ P : Finset ℕ, (∑ m ∈ P, c m * gaussian (beta δ*T) (log m-(T-(i:ℝ)/T))) ≤
        1 + C*exp (-(beta δ*r^2/8*T)) := by
  have hb := (mesh_width hd hδ).1
  have hb' := (mesh_width hd hδ).2.1
  let a := beta δ*r^2/16
  have ha : 0 < a := by unfold a; positivity
  have har : a ≤ r := by
    have hs : r^2 ≤ r := by nlinarith
    unfold a
    linarith [mul_le_mul_of_nonneg_right (hb'.trans hδ) (sq_nonneg r)]
  obtain ⟨B,hB,hf⟩ := rectangle_bound hr ha hr (hc a ha) (he a ha har)
  refine ⟨B/(2*π),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4/beta δ)] with T hT
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hv : 4 ≤ beta δ*T := by rwa [mul_comm,← div_le_iff₀ hb]
  intro i hi P
  obtain ⟨hu,hl,hh⟩ := local_exponents hd hδ hr hr' ht hv hi
  have hx := hf _ _ (beta δ*r^2/8*T) hv hu hl hh
  have ht' := finite_upper (T-(i:ℝ)/T) (mul_pos hb ht) hpos ha (hc a ha) P
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2*π by positivity)).mp
  refine ht'.trans ((add_le_add le_rfl hx).trans (le_of_eq ?_))
  field_simp

theorem total_le_rational (P : Finset Nat.Primes) (δ T : ℝ) (i : ℕ) :
    LiuDifference.total P (LiuDifference.term δ T i) ≤
      ∑ m ∈ P.image (fun p => p.val), rational m *
        gaussian (beta δ*T) (log m-(T-(i:ℝ)/T)) := by
  rw [sum_image (s:=P) (g:=fun p : Nat.Primes => p.val)
    (fun p _ q _ he => Subtype.ext he)]
  apply sum_le_sum
  intro p _
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hlog := log_natCast_nonneg p.val
  rw [LiuDifference.term,rational,ArithmeticFunction.vonMangoldt_apply_prime p.property,beta]
  apply mul_le_mul_of_nonneg_right _ (by unfold gaussian; positivity)
  have hh : ((p.val:ℝ)-1)/p.val^2 ≤ 1/(p.val:ℝ) := by
    field_simp
    linarith
  simpa only [one_div,inv_mul_eq_div] using mul_le_mul_of_nonneg_right hh hlog

/-- The same fixed r works for all sufficiently small δ. Each error constant
is independent of T, i and the finite choice of primes. -/
theorem total_exponential :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/16 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
        ∀ P : Finset Nat.Primes, LiuDifference.total P (LiuDifference.term δ T i) ≤
          1 + C * exp (-(beta δ*r^2/8*T)) := by
  obtain ⟨r,hr,hr',he⟩ := rational_local
  refine ⟨r, hr, hr', ?_⟩
  intro δ hd hδ
  obtain ⟨C,hC,h⟩ := local_rate hd hδ hr hr' rational_nonneg
    (fun _ ha => rational_summable ha) he
  refine ⟨C,hC,h.mono ?_⟩
  intro T ht i hi P
  exact (total_le_rational P δ T i).trans (ht i hi _)

theorem rate_comparison {r δ : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hd : 0 < δ) (hδ : δ ≤ 1/16) :
    0 < beta δ*r^2/8 ∧ beta δ*r^2/8 < rate δ := by
  obtain ⟨hb,hb',_⟩ := mesh_width hd hδ
  refine ⟨by positivity,?_⟩
  unfold rate
  linarith [mul_le_mul_of_nonneg_left (show r^2 ≤ 1 by nlinarith) hb.le]

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.total_exponential
#print axioms FieldTarget.LiuAverage.rate_comparison
