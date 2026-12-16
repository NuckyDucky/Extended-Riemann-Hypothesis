import Spire
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The analytic contract used by the interval replay. -/
noncomputable section
open Function Set
open scoped NNReal
namespace Dottie

def lift (K : ℂ) (n : ℕ) (z : ℂ) := (ray^[n] (K,z)).2

def stretch (K : ℂ) : ℕ → ℂ → ℝ
  | 0, _ => 0
  | n+1, z => Real.log ‖K‖ + z.re + stretch (-K) n (K*Complex.exp z)

theorem tag (K z : ℂ) (n : ℕ) :
    (ray^[n] (K,z)).1 = if n%2 = 0 then K else -K := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    simp only [ray,ih]
    split_ifs <;> first | rfl | exact neg_neg _ | omega

theorem growth (K : ℂ) (hk : K ≠ 0) (n : ℕ) (z : ℂ) :
    HasDerivAt (lift K n) (deriv (lift K n) z) z ∧
      ‖deriv (lift K n) z‖ = Real.exp (stretch K n z) := by
  induction n generalizing K z with
  | zero =>
    have h : HasDerivAt (lift K 0) 1 z := hasDerivAt_id' z
    rw [h.deriv, stretch]
    exact ⟨h, by simp⟩
  | succ n ih =>
    have eq : lift K (n+1) = lift (-K) n ∘ fun w => K * Complex.exp w := by
      funext w
      simp only [lift,iterate_succ_apply,comp_apply,ray]
    obtain ⟨hd,he⟩ := ih (-K) (neg_ne_zero.mpr hk) (K * Complex.exp z)
    have h := hd.comp z ((Complex.hasDerivAt_exp z).const_mul K)
    rw [eq,h.deriv]
    refine ⟨h,?_⟩
    simp only [norm_mul, he, Complex.norm_exp, stretch, Real.exp_add,
      Real.exp_log (norm_pos_iff.mpr hk)]
    ring

structure Test (K : ℂ) (D : Set ℂ) (n : ℕ) : Prop where
  positive : 0 < n
  returns : ∀ z ∈ D, lift K n z ∈ D
  first : ∀ z ∈ D, ∀ i, 0 < i → i < n → lift K i z ∉ D
  margin : ∃ b : ℝ, b < 0 ∧ ∀ z ∈ D, stretch K n z ≤ b

theorem Test.arc {K : ℂ} {D : Set ℂ} {n : ℕ} (t : Test K D n)
    (hk : K ≠ 0) (hc : Convex ℝ D) :
    Arc ray (box K D ∪ box (-K) D) (box K D)
      (if n%2 = 0 then box K D else box (-K) D) n := by
  refine ⟨t.positive,?_,?_,?_⟩
  · rintro ⟨u,z⟩ ⟨hu,hz⟩
    change u = K at hu
    subst u
    split <;> rename_i h <;>
      exact ⟨by rw [tag]; simp [h], t.returns z hz⟩
  · rintro ⟨u,z⟩ ⟨hu,hz⟩ i hi hn hm
    change u = K at hu
    subst u
    exact t.first z hz i hi hn (hm.elim (fun h => h.2) (fun h => h.2))
  obtain ⟨b,hb,hs⟩ := t.margin
  let M : ℝ≥0 := ⟨Real.exp b,(Real.exp_pos _).le⟩
  have hl : LipschitzOnWith M (lift K n) D := by
    apply hc.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun z _ => (growth K hk n z).1.hasDerivWithinAt)
    intro z hz
    change ‖deriv (lift K n) z‖ ≤ Real.exp b
    rw [(growth K hk n z).2]
    exact Real.exp_le_exp.mpr (hs z hz)
  refine ⟨M,show Real.exp b < 1 from Real.exp_lt_one_iff.mpr hb,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  rintro ⟨u,z⟩ ⟨hu,hz⟩ ⟨v,w⟩ ⟨hv,hw⟩
  change u = K at hu
  change v = K at hv
  subst u v
  simpa only [Prod.dist_eq, tag, dist_self, max_eq_right (dist_nonneg),lift] using
    hl.dist_le_mul z hz w hw

theorem tests_imply_evidence {L : ℂ} {D : Set ℂ} {a b : ℕ}
    (hl : L ≠ 0) (hc : IsClosed D) (hv : Convex ℝ D) (h0 : 0 ∈ D)
    (p : Test L D a) (q : Test (-L) D b) : Evidence L D a b := by
  refine ⟨hl,hc,h0,p.arc hl hv,?_⟩
  simpa only [neg_neg,union_comm (box (-L) D)] using q.arc (neg_ne_zero.mpr hl) hv

set_option maxRecDepth 4096 in
theorem huge (a : ℝ) (ha : 700 ≤ a) :
    a + 1000000 + 24596 < Real.exp a / 10^100 := by
  have h : (2:ℝ)^700 ≤ Real.exp 700 := by
    have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 700
    rw [← Real.exp_nat_mul] at h3
    norm_num at h3
    exact h3
  have h4 : (10:ℝ)^109 ≤ Real.exp 700 := by
    apply le_trans _ h
    have hn : (10:ℕ)^109 ≤ 2^700 := by decide +kernel
    exact_mod_cast hn
  have h5 : (10:ℝ)^109 * (a-700+1) ≤ Real.exp a := calc
    _ ≤ Real.exp 700 * Real.exp (a-700) :=
      mul_le_mul h4 (Real.add_one_le_exp _) (by linarith) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,show (700:ℝ)+(a-700)=a by ring]
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<10^100)]
  exact lt_of_lt_of_le (by linarith) h5

set_option maxRecDepth 4096 in
theorem huge_projection {K E : ℂ} (ha : 700 ≤ E.re)
    (hd : direction K E ≤ -(1/10^100)) :
    (K*Complex.exp E).re < -(E.re+1000000+24596) := by
  rw [projection]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le)
  linarith [huge E.re ha]

/-- Convert the last negative exponent into a strict cap entry, with no tower. -/
theorem small_step {K E : ℂ} {p : ℕ} (hk : ‖K‖ ≤ 8)
    (he : E.re < -(p:ℝ)-20) :
    ‖K * Complex.exp E‖ < (2:ℝ)^12 / 2^p := by
  rw [norm_mul,Complex.norm_exp,lt_div_iff₀ (by positivity),mul_assoc]
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 p
  rw [← Real.exp_nat_mul,mul_one] at h
  have t : Real.exp E.re * 2^p ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith
  exact lt_of_le_of_lt (mul_le_mul hk t (by positivity) (by norm_num)) (by norm_num)

/-- The shortcut checks both the cap bound and the derivative budget. -/
theorem shortcut {K E : ℂ} {s : ℝ} {p : ℕ}
    (hp : p ≤ 24576) (hk : ‖K‖ ≤ 8) (ha : 700 ≤ E.re)
    (hd : direction K E ≤ -(1/10^100)) (hs : s + 2*Real.log ‖K‖ < 1000000) :
    ‖(ray (ray (K,E))).2‖ < (2:ℝ)^12 / 2^p ∧ s + stretch K 2 E < 0 := by
  have h := huge_projection ha hd
  have h' : (p:ℝ) ≤ 24576 := by exact_mod_cast hp
  constructor
  · exact small_step (K:=-K) (E:=K*Complex.exp E) (by simpa using hk) (by linarith)
  · simp only [stretch,norm_neg]
    linarith

/-- Uniform inflation of the center derivative on a closed disk of radius d. -/
theorem disk_gain {d : ℝ} (hd : 0 ≤ d) (hs : d ≤ 1/2) {v z K : ℂ} (hz : ‖z - v‖ ≤ d) :
    ‖K * Complex.exp z‖ ≤ ‖K * Complex.exp v‖ * (1 + 2*d) := by
  have h : Real.exp d ≤ 1 + 2*d := by
    have m := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d)) (by linarith : 0 ≤ 1+2*d)
    have one : 1 ≤ (1+2*d) * Real.exp (-d) :=
      le_trans (by nlinarith [mul_nonneg hd (show 0 ≤ 1-2*d by linarith)]) m
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at one
    exact one
  have hle : z.re ≤ v.re + d := by
    have h' := (Complex.re_le_norm (z-v)).trans hz
    rw [Complex.sub_re] at h'
    linarith
  rw [norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg K)
  apply (Real.exp_le_exp.mpr hle).trans
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

theorem conclusion {L : ℂ} {D : Set ℂ} {a b : ℕ}
    (hl : L ≠ 0) (hc : IsClosed D) (hv : Convex ℝ D) (h0 : 0 ∈ D)
    (p : Test L D a) (q : Test (-L) D b) :
    ∃ z, minimalPeriod (SuperZeta.Reciprocal.step L) z = clock a b ∧
      ∃ N r : ℕ, 0 < r ∧ Filter.Tendsto (fun k : ℕ =>
        SuperZeta.Reciprocal.capOrbit L (N+r*k)) Filter.atTop (nhds z) :=
  spire_capture (tests_imply_evidence hl hc hv h0 p q)
end Dottie
