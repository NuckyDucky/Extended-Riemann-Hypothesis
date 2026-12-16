import LiuAverageField
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
Use the prime-power weights of lean/SuperZeta/FieldWeights.lean.
For a real nonprincipal Dirichlet character its m-th power on p is
its value at p^m. We keep these powers in the convergent series.
-/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Topology Real Metric LiuPrime
open ArithmeticFunction hiding log
open Complex hiding exp log
open DirichletCharacter

def twist (b : ℝ) (s : ℕ → ℝ) (n : ℕ) := (1+b*s n) * rational n

theorem twist_bounds {b : ℝ} (hb : |b| ≤ 1) {s : ℕ → ℝ} (hs : ∀ n, |s n| ≤ 1)
    (n : ℕ) : 0 ≤ twist b s n ∧ twist b s n ≤ 2 * rational n := by
  have h : |b*s n| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hb (hs n) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨hl,hu⟩ := abs_le.mp h
  exact ⟨mul_nonneg (by linarith) (rational_nonneg n),
    mul_le_mul_of_nonneg_right (by linarith) (rational_nonneg n)⟩

theorem twist_summable {b : ℝ} (hb : |b| ≤ 1) {s : ℕ → ℝ} (hs : ∀ n, |s n| ≤ 1)
    {a : ℝ} (ha : 0 < a) : Summable (lineMass (twist b s) a) := by
  refine Summable.of_nonneg_of_le (fun m => by unfold lineMass; positivity) ?_
    ((rational_summable ha).mul_left 2)
  intro m
  obtain ⟨h0,h2⟩ := twist_bounds hb hs m
  simp only [lineMass, abs_of_nonneg h0,abs_of_nonneg (rational_nonneg m),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (exp_pos _).le

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℕ → ℝ}

theorem twist_regular (b : ℝ) (hχ : ∀ n : ℕ, (s n:ℂ) = χ n)
    {z : ℂ} (hz : 0 < z.re) :
    regular (twist b s) z = regular rational z +
      b * (-deriv (LFunction χ) (1+z) / LFunction χ (1+z)) := by
  let f (n : ℕ) := (vonMangoldt n:ℂ)
  let g := (fun n : ℕ => χ n) * f
  have ht (m : ℕ) : summand (twist b s) z m =
      LSeries.term f (1+z) m + b * LSeries.term g (1+z) m := by
    have h : LSeries.term g (1+z) m = χ m * LSeries.term f (1+z) m := by
      by_cases hn : m = 0
      · simp [hn]
      unfold g
      rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,Pi.mul_apply,mul_div_assoc]
    rw [h,show LSeries.term f (1+z) m = summand rational z m from (rational_term m z).symm]
    unfold summand twist
    rw [ofReal_mul,ofReal_add,ofReal_one,ofReal_mul,hχ]
    ring
  have hh : 1 < (1+z).re := by simp [hz]
  have hf : Summable (LSeries.term f (1+z)) := LSeriesSummable_vonMangoldt hh
  have hg : Summable (LSeries.term g (1+z)) := LSeriesSummable_twist_vonMangoldt χ hh
  have H : series (twist b s) z = series rational z + b * LSeries g (1+z) := by
    simp only [series,ht, hf.tsum_add (hg.mul_left (b:ℂ)),hg.tsum_mul_left, rational_term,LSeries]
    rfl
  have hw : LSeries g (1+z) = -deriv (LFunction χ) (1+z) / LFunction χ (1+z) := by
    rw [deriv_LFunction_eq_deriv_LSeries χ hh,LFunction_eq_LSeries χ hh]
    exact LSeries_twist_vonMangoldt_eq χ hh
  rw [regular,H,hw,regular]
  ring

theorem twist_extends (b : ℝ) (hχ : ∀ n : ℕ, (s n:ℂ) = χ n) (hne : χ ≠ 1)
    {r a H : ℝ} (ha : 0 < a) (hr : extendsOn rational r a H)
    (hl : ∀ z ∈ rectangle r a H, LFunction χ (1+z) ≠ 0) :
    extendsOn (twist b s) r a H := by
  obtain ⟨F,hF,he⟩ := hr
  refine ⟨fun z => F z + b * (-deriv (LFunction χ) (1+z) / LFunction χ (1+z)), ?_,?_⟩
  · have hd : Differentiable ℂ (fun z : ℂ => 1+z) := by fun_prop
    have hL := differentiable_LFunction hne
    exact hF.add ((((hL.deriv.comp hd).neg.differentiableOn).div
      (hL.comp hd).differentiableOn hl).const_mul _)
  · intro t ht
    simp only [he t ht,twist_regular b hχ (show 0 < (point a t).re by simp [point,ha])]

theorem twist_local (hχ : ∀ n : ℕ, (s n:ℂ) = χ n) (hne : χ ≠ 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ b a, 0 < a → a ≤ r → extendsOn (twist b s) r a r := by
  have hz : poleRemoved 1 ≠ 0 := by simp [poleRemoved]
  have hn := ((entire_removed 1).continuousAt.eventually_ne hz).and
    (((differentiable_LFunction hne) 1).continuousAt.eventually_ne
      (LFunction_apply_one_ne_zero hne))
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp hn
  let r := min 1 (d/4)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  refine ⟨r,hr,min_le_left _ _,?_⟩
  intro b a ha har
  have hh (z : ℂ) (hz : z ∈ rectangle r a r) :
      poleRemoved (1+z) ≠ 0 ∧ LFunction χ (1+z) ≠ 0 := by
    apply hb
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    have hx : |z.re| ≤ r := abs_le.mpr ⟨hz.1.1,hz.1.2.trans har⟩
    have hy : |z.im| ≤ r := abs_le.mpr hz.2
    have hh : r ≤ d/4 := min_le_right _ _
    exact (Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith)
  exact twist_extends b hχ hne ha (rational_extends ha (fun z h => (hh z h).1))
    (fun z h => (hh z h).2)

theorem twist_exponential (hχ : ∀ n : ℕ, (s n:ℂ) = χ n) (hne : χ ≠ 1)
    (hs : ∀ n, |s n| ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ b : ℝ, |b| ≤ 1 → ∀ δ : ℝ, 0 < δ → δ ≤ 1/16 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
        ∀ P : Finset ℕ, (∑ m ∈ P, twist b s m * gaussian (beta δ*T) (log m-(T-(i:ℝ)/T))) ≤
          1 + C*Real.exp (-(beta δ*r^2/8*T)) := by
  obtain ⟨r,hr,hr',he⟩ := twist_local hχ hne
  exact ⟨r,hr,hr',fun b hb δ hd hδ => local_rate hd hδ hr hr'
    (fun m => (twist_bounds hb hs m).1) (fun _ ha => twist_summable hb hs ha) (he b)⟩

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.twist_exponential
