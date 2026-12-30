import RowApplications
import Orders
import Mean
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Filter Topology Finset Real OrbChain30 OrbMean30.Cells
noncomputable section
namespace OrbOverlap30

def D (M : ℕ) := Ico M (4*M)
def W (k : ℕ) : ℝ := 1/k
def z (s : ℝ) (k : ℕ) := (k:ℝ)^(s/2)
def δ (s : ℝ) (k : ℕ) := s*Real.log (1+1/(k:ℝ))
def X (s : ℝ) (k : ℕ) := 2*(z s (k+1)-z s k)/δ s k
def A (s : ℝ) := (2:ℝ)^(s/2)
def B (s : ℝ) (y : ℕ → ℝ) (m : ℕ) :=
  (∑ k ∈ Ico (2*m) (4*m), δ s k*y k) - A s*(∑ k ∈ Ico m (2*m), δ s k*y k)
def Q (s : ℝ) (y : ℕ → ℝ) (M : ℕ) := (∑ m ∈ Ico M (2*M), |B s y m|)/M
def variance (s : ℝ) (y : ℕ → ℝ) (M : ℕ) := V W (X s) y (D M)

theorem width {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) :
    0 < δ s k ∧ δ s k ≤ s/k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold δ
  constructor
  · exact mul_pos hs (Real.log_pos (by simp; positivity))
  · rw [div_eq_mul_one_div s k]
    apply mul_le_mul_of_nonneg_left _ hs.le
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+1/(k:ℝ) by positivity)]

theorem Xbounds {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) :
    z s k ≤ X s k ∧ X s k ≤ z s (k+1) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hd := (width hs hk).1
  have hz : 0 < z s k := by unfold z; positivity
  have hz' : 0 < z s (k+1) := by unfold z; positivity
  have h : z s (k+1) = z s k*Real.exp (δ s k/2) := by
    unfold z δ
    rw [show s*Real.log (1+1/(k:ℝ))/2 = Real.log (1+1/(k:ℝ))*(s/2) by ring,
      ← Real.rpow_def_of_pos (show 0 < 1+1/(k:ℝ) by positivity),
      ← Real.mul_rpow hk'.le (by positivity),Nat.cast_add,Nat.cast_one]
    congr 1; field_simp
  have h' : z s k = z s (k+1)*Real.exp (-(δ s k/2)) := by
    rw [h,Real.exp_neg,mul_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne',mul_one]
  rw [X,le_div_iff₀ hd,div_le_iff₀ hd]
  constructor
  · linarith only [h,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (δ s k/2)) hz.le]
  · linarith only [h',mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(δ s k/2))) hz'.le]

theorem zsq {s : ℝ} (k : ℕ) : z s k ^ 2 = (k:ℝ)^s := by
  rw [z,← Real.rpow_two,← Real.rpow_mul (by positivity : (0:ℝ) ≤ k),show s/2*2 = s by ring]

theorem mass_comparison {s : ℝ} (hs : 0 < s) {M : ℕ} (hm : 0 < M) :
    0 < H W (X s) (D (2*M)) ∧
    H W (X s) (D (2*M)) ≤ 6*4^s * H W (X s) (D M ∩ D (2*M)) := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  have lower : (2*(M:ℝ))^s/2 ≤ H W (X s) (D M ∩ D (2*M)) := by
    have hi : D M ∩ D (2*M) = Ico (2*M) (4*M) := by ext k; simp [D]; omega
    rw [hi]
    calc
      _ = ∑ _k ∈ Ico (2*M) (4*M), (1/(4*M:ℝ))*(2*M:ℝ)^s := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 4*M-2*M = 2*M by omega]
        push_cast
        field_simp
        norm_num
      _ ≤ _ := by
        apply sum_le_sum
        intro k hk
        obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
        have hk0 : 0 < k := by omega
        have hv := (Xbounds hs hk0).1
        have hz : 0 ≤ z s k := by unfold z; positivity
        apply mul_le_mul _ _ (by positivity) (by unfold W; positivity)
        · unfold W
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk2.le)
        · refine le_trans ?_ (pow_le_pow_left₀ hz hv 2)
          rw [zsq]
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk1) hs.le
  have upper : H W (X s) (D (2*M)) ≤ 3*(8*M:ℝ)^s := by
    calc
      _ ≤ ∑ _k ∈ D (2*M), (1/(2*M:ℝ))*(8*M:ℝ)^s := by
        apply sum_le_sum
        intro k hk
        obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
        have hk0 : 0 < k := by omega
        have hv := Xbounds hs hk0
        have hz : 0 ≤ z s k := by unfold z; positivity
        apply mul_le_mul _ _ (sq_nonneg _) (by positivity)
        · unfold W
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk1)
        · refine (pow_le_pow_left₀ (hz.trans hv.1) hv.2 2).trans ?_
          rw [zsq]
          exact Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast (show k+1 ≤ 8*M by omega)) hs.le
      _ = _ := by
        rw [D,sum_const,nsmul_eq_mul,Nat.card_Ico,show 4*(2*M)-2*M = 6*M by omega]
        push_cast
        field_simp
        <;> ring
  have hsub : H W (X s) (D M ∩ D (2*M)) ≤ H W (X s) (D (2*M)) :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ => by unfold W; positivity
  refine ⟨lt_of_lt_of_le (by positivity) (lower.trans hsub),upper.trans ?_⟩
  rw [show (8:ℝ)*M = 4*(2*M) by ring,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left lower (show (0:ℝ) ≤ 4^s by positivity)]

def coef (s : ℝ) (m k : ℕ) :=
  (if k ∈ Ico (2*m) (4*m) then δ s k else 0) -
  (if k ∈ Ico m (2*m) then A s*δ s k else 0)

theorem as_sum (s : ℝ) (y : ℕ → ℝ) {M m : ℕ} (hm : m ∈ Ico M (2*M)) :
    ∑ k ∈ D M ∪ D (2*M), coef s m k*y k = B s y m := by
  obtain ⟨hm1,hm2⟩ := mem_Ico.mp hm
  have h1 : (D M ∪ D (2*M)).filter (fun k => k ∈ Ico (2*m) (4*m)) = Ico (2*m) (4*m) := by
    ext k; simp only [mem_filter,D,mem_union,mem_Ico]; omega
  have h2 : (D M ∪ D (2*M)).filter (fun k => k ∈ Ico m (2*m)) = Ico m (2*m) := by
    ext k; simp only [mem_filter,D,mem_union,mem_Ico]; omega
  simp only [coef,sub_mul,ite_mul,zero_mul,sum_sub_distrib,← sum_filter,h1,h2,B,mul_sum,mul_assoc]

theorem cancel_X {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 0 < m) : B s (X s) m = 0 := by
  have hz (k) : z s (2*k) = A s*z s k := by
    unfold z A
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)]
  have tel (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
      ∑ k ∈ Ico a b, δ s k*X s k = 2*(z s b-z s a) := by
    have h : ∑ k ∈ Ico a b, δ s k*X s k =
        ∑ k ∈ Ico a b, 2*(z s (k+1)-z s k) := by
      apply sum_congr rfl
      intro k hk
      rw [X,mul_div_cancel₀ _ (width hs (ha.trans_le (mem_Ico.mp hk).1)).1.ne']
    rw [h,← mul_sum,sum_Ico_eq_sub _ hab,sum_range_sub,sum_range_sub]
    ring
  unfold B
  rw [tel _ _ (by omega) (by omega),tel _ _ hm (by omega),
    show 4*m = 2*(2*m) by omega,hz,hz]
  ring

theorem charge {M : ℕ} (hm : 0 < M) {s : ℝ} (hs : 0 < s) (m : ℕ) :
    (∑ k ∈ D M ∪ D (2*M), coef s m k ^ 2/W k) ≤ 7*((1+A s)*s)^2 := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  have hA : 0 < A s := by unfold A; positivity
  have he : D M ∪ D (2*M) = Ico M (8*M) := by
    ext; simp only [D,mem_union,mem_Ico]; omega
  rw [he]
  calc
    _ ≤ ∑ _k ∈ Ico M (8*M), ((1+A s)*s)^2/M := by
      apply sum_le_sum
      intro k hk
      have hl := (mem_Ico.mp hk).1
      have hk0 := hm.trans_le hl
      have hkr : (0:ℝ) < k := by exact_mod_cast hk0
      obtain ⟨hd,hu⟩ := width hs hk0
      have hh : |coef s m k| ≤ (1+A s)*(s/k) := by
        unfold coef
        have ht := mul_le_mul_of_nonneg_left hu hA.le
        split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs] at h2
      refine (div_le_div_of_nonneg_right h2 (by unfold W; positivity)).trans ?_
      rw [show ((1+A s)*(s/k))^2/W k = ((1+A s)*s)^2/k by unfold W; field_simp]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hp (by exact_mod_cast hl)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 8*M-M = 7*M by omega]
      push_cast
      field_simp

theorem maximum {M : ℕ} (hm : 0 < M) {s : ℝ} (hs : 0 < s) (y : ℕ → ℝ) :
    ∃ m ∈ Ico M (2*M), (∀ i ∈ Ico M (2*M), |B s y i| ≤ |B s y m|) ∧
    Q s y M ≤ |B s y m| ∧
    |B s y m| ≤ √(7*((1+A s)*s)^2*(1+2*(6*4^s))) * √(variance s y M + variance s y (2*M)) := by
  obtain ⟨m,hmem,hmax⟩ := exists_max_image (Ico M (2*M)) (fun i => |B s y i|)
    ⟨M,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  refine ⟨m,hmem,hmax,?_,?_⟩
  · rw [Q,div_le_iff₀ hp]
    refine (sum_le_sum hmax).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*M-M = M by omega,mul_comm]
  obtain ⟨ht,hk⟩ := mass_comparison hs hm
  have hw : ∀ i, 0 ≤ W i := fun i => by unfold W; positivity
  have hc : ∑ k ∈ D M ∪ D (2*M), coef s m k*X s k = 0 :=
    (as_sum s _ hmem).trans (cancel_X hs (hm.trans_le (mem_Ico.mp hmem).1))
  have hpos : ∀ i ∈ D M ∪ D (2*M), 0 < W i := by
    intro i hi
    simp only [mem_union,D,mem_Ico] at hi
    have h : 0 < i := by omega
    unfold W; positivity
  have h := window W (X s) y hw _ _ ht _ (by positivity) hk (coef s m) hpos hc
  rw [as_sum s y hmem] at h
  have hn (n : ℕ) : 0 ≤ variance s y n := by
    unfold variance V loss
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hn1 := hn M
  have hn2 := hn (2*M)
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right (charge hm hs m)
    (mul_nonneg (by positivity) (add_nonneg hn1 hn2)))
#print axioms Xbounds
#print axioms mass_comparison
#print axioms cancel_X
#print axioms charge
#print axioms maximum

namespace Primitive
def sqpos (x : ℝ) := (max 0 x)^2

theorem sqpos_deriv (x : ℝ) : HasDerivAt sqpos (2*max 0 x) x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [max_eq_left h.le,mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    simp [sqpos,max_eq_left (le_of_lt hy)]
  · subst x
    rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field,max_self,mul_zero]
    have ht : Tendsto (fun y : ℝ => max 0 y) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ => max 0 y) := by fun_prop
      simpa only [max_self] using ((hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    refine ht.congr' ?_
    filter_upwards with y
    rcases le_total y 0 with hy|hy
    · simp [sqpos,max_eq_left hy]
    · simp [sqpos,max_eq_right hy,sq]
  · rw [max_eq_right h.le]
    have hd : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      convert (hasDerivAt_id' x).pow 2 using 1 <;> first | rfl | norm_num
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    simp [sqpos,max_eq_right (le_of_lt hy)]

def G (a b t : ℝ) := 2*Real.exp (-t/2)*sqpos (a*Real.exp (t/2)-b)

theorem G_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    HasDerivAt (G a b) (Real.exp (-t/2)*max 0 (a^2*Real.exp t-b^2)) t := by
  have hv : HasDerivAt (fun u : ℝ => Real.exp (u/2)) (Real.exp (t/2)*(1/2)) t :=
    ((hasDerivAt_id' t).div_const 2).exp
  have hw : HasDerivAt (fun u : ℝ => Real.exp (-u/2)) (Real.exp (-t/2)*(-1/2)) t :=
    ((hasDerivAt_id' t).neg.div_const 2).exp
  have h := (hw.const_mul 2).mul ((sqpos_deriv _).comp t ((hv.const_mul a).sub_const b))
  unfold G
  convert h using 1
  · rfl
  have he : Real.exp t = Real.exp (t/2)^2 := by rw [sq,← Real.exp_add,add_halves]
  change Real.exp (-t/2)*max 0 (a^2*Real.exp t-b^2) = _
  rw [show a^2*Real.exp t-b^2 = (a*Real.exp (t/2)-b)*(a*Real.exp (t/2)+b) by
    nth_rw 1 [he]; ring]
  have hp : 0 < a*Real.exp (t/2)+b := by positivity
  unfold sqpos
  simp only [Function.comp_apply]
  rcases le_total (a*Real.exp (t/2)-b) 0 with h0|h0
  · rw [max_eq_left h0,max_eq_left (mul_nonpos_of_nonpos_of_nonneg h0 hp.le)]
    ring
  · rw [max_eq_right h0,max_eq_right (mul_nonneg h0 hp.le)]
    ring

def primitive (p t : ℝ) :=
  G (√((15/16)/p)) 1 t - (1+15/16)*G (1/√p) 1 t + G (1/√p) (√(15/16)) t

theorem tent_parts (u : ℝ) :
    OrbMean30.tent u = max 0 (15/16*u-1) - (1+15/16)*max 0 (u-1) + max 0 (u-15/16) := by
  unfold OrbMean30.tent OrbMean30.r
  rcases le_total u (15/16) with hu|hu
  · rw [min_eq_left (by linarith),max_eq_left (by linarith),max_eq_left (by linarith),
      max_eq_left (by linarith)]
    ring
  rw [max_eq_right (sub_nonneg.mpr hu)]
  rcases le_total u 1 with h|h
  · rw [min_eq_left (by linarith),max_eq_right (by linarith),max_eq_left (by linarith),
      max_eq_left (by linarith)]
    ring
  rw [min_eq_right (by linarith),max_eq_right (sub_nonneg.mpr h)]
  rcases le_total (15/16*u) 1 with h0|h0
  · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
    ring

theorem primitive_deriv {p : ℝ} (hp : 0 < p) (t : ℝ) :
    HasDerivAt (primitive p) (Real.exp (-t/2)*OrbMean30.tent (Real.exp t/p)) t := by
  have h1 := G_deriv (a := √((15/16)/p)) (b := 1) (by positivity) one_pos t
  have h2 := G_deriv (a := 1/√p) (b := 1) (by positivity) one_pos t
  have h3 := G_deriv (a := 1/√p) (b := √(15/16)) (by positivity) (by positivity) t
  unfold primitive
  convert (h1.sub (h2.const_mul (1+15/16))).add h3 using 1
  rw [tent_parts,Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (by positivity),one_pow,
      show (15/16)/p*Real.exp t = 15/16*(Real.exp t/p) by ring,
      show 1/p*Real.exp t = Real.exp t/p by ring]
  ring
#print axioms G_deriv
#print axioms primitive_deriv
end Primitive


/-- The sampling estimate in Cells-sparse, allowing arbitrary tags and
isolating the two independent errors from replacing and sampling B. -/
theorem sampled (F G : ℝ → ℝ) (u : ℕ → ℝ) (t : ℝ) {h L d : ℝ} {n : ℕ}
    (hn : 0 < n) (hh : 0 < h) (hl : 0 ≤ L) (hc : Continuous F)
    (approx : ∀ x ∈ Set.Icc t (t+h), |F x-G x| ≤ d)
    (lip : ∀ x ∈ Set.Icc t (t+h), ∀ y ∈ Set.Icc t (t+h), |F x-F y| ≤ L*|x-y|)
    (tags : ∀ j < n, u j ∈ Set.Icc (t+j*(h/n)) (t+(j+1:ℝ)*(h/n))) :
    |(∫ x in t..t+h, |F x|) - h*((∑ j ∈ range n, |G (u j)|)/n)| ≤
      h*(d+L*(h/n)) := by
  let a := fun j : ℕ => t+(j:ℝ)*(h/n)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ha : Monotone a := by intro i j hij; unfold a; gcongr
  have ha0 : a 0 = t := by simp [a]
  have han : a n = t+h := by unfold a; rw [mul_div_cancel₀ _ hp.ne']
  have hstep (j : ℕ) : a (j+1)-a j = h/n := by unfold a; push_cast; ring
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a)
    (f := fun x => |F x|) (n := n) (μ := MeasureTheory.volume)
    (fun k _ => hc.abs.intervalIntegrable _ _)
  rw [ha0,han] at hsum
  rw [← hsum,show h*((∑ j ∈ range n, |G (u j)|)/n) =
    ∑ j ∈ range n, (h/n)*|G (u j)| by rw [← mul_sum]; ring,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range n, (d+L*(h/n))*(h/n) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have ht : u j ∈ Set.Icc (a j) (a (j+1)) := by simpa [a] using tags j hj'
      have hsub : Set.Icc (a j) (a (j+1)) ⊆ Set.Icc t (t+h) :=
        Set.Icc_subset_Icc (ha0.symm.le.trans (ha (Nat.zero_le j))) ((ha hj').trans han.le)
      have hint : (∫ x in a j..a (j+1), |F x|-|G (u j)|) =
          (∫ x in a j..a (j+1), |F x|) - (h/n)*|G (u j)| := by
        rw [intervalIntegral.integral_sub (hc.abs.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,hstep]
      rw [← hint,← Real.norm_eq_abs]
      have H := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a j) (b := a (j+1)) (f := fun x => |F x|-|G (u j)|) (C := d+L*(h/n))
        (by
          intro x hx
          rw [Set.uIoc_of_le (ha (Nat.le_succ j))] at hx
          have hx' : x ∈ Set.Icc (a j) (a (j+1)) := ⟨hx.1.le,hx.2⟩
          have hd : |x-u j| ≤ h/n := abs_le.mpr ⟨by linarith [hx'.1,ht.2,hstep j],
            by linarith [hx'.2,ht.1,hstep j]⟩
          rw [Real.norm_eq_abs]
          refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
          have h1 := (lip x (hsub hx') (u j) (hsub ht)).trans (mul_le_mul_of_nonneg_left hd hl)
          have h2 := approx (u j) (hsub ht)
          rw [abs_le]
          constructor <;> linarith [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2])
      rwa [hstep,abs_of_pos (by positivity : 0 < h/n)] at H
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]; field_simp
#print axioms sampled

end OrbOverlap30

namespace OrbReverse30
/-- Common-slope fourth commutator, before midpoint specialization. -/
theorem swap_lists (a b : List Block) :
    (prod a * prod b).coeff 4 - (prod b * prod a).coeff 4 =
      axis (2*√3*((P a-N a)*(P b+N b)-(P a+N a)*(P b-N b))) := by
  obtain ⟨h0,h1,h2,_⟩ := data a
  obtain ⟨k0,k1,k2,_⟩ := data b
  rw [four h0 k0 h1 k1, four k0 h0 k1 h1, h2, k2]
  ext <;> simp [form,axis] <;> ring
#print axioms swap_lists
end OrbReverse30

namespace OrbOverlap30
def time (s : ℝ) (m : ℕ) := s*Real.log m
def Y (s : ℝ) (g : ℝ → ℝ) (m : ℕ) :=
  (∫ t in time s m..time s (m+1), g t)/δ s m

theorem time_diff {m : ℕ} (hm : 0 < m) (s : ℝ) :
    time s (m+1)-time s m = δ s m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  unfold time δ
  rw [← mul_sub, ← Real.log_div (by positivity) hp.ne',Nat.cast_add,Nat.cast_one,
    add_div,div_self hp.ne']

theorem integral_X {m : ℕ} (hm : 0 < m) (s : ℝ) :
    (∫ t in time s m..time s (m+1), Real.exp (t/2)) = 2*(z s (m+1)-z s m) := by
  have hd (x : ℝ) : HasDerivAt (fun t => 2*Real.exp (t/2)) (Real.exp (x/2)) x := by
    convert (((hasDerivAt_id' x).div_const 2).exp.const_mul 2) using 1
    ring
  have he (k : ℕ) (hk : 0 < k) : Real.exp (time s k/2) = z s k := by
    rw [time,z,Real.rpow_def_of_pos (by positivity)]
    congr 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun x : ℝ => Real.exp (x/2)) by fun_prop).intervalIntegrable _ _),
    he _ hm,he _ (by omega),mul_sub]

theorem cell_upper {s c α C : ℝ} (hs : 0 < s) (ha : 0 ≤ α) (hC : 0 ≤ C)
    {g : ℝ → ℝ} (hg : Continuous g)
    (bound : ∀ t, 0 ≤ t → |g t-c*Real.exp (t/2)| ≤ C*Real.exp (α*t))
    {M : ℕ} (hm : 0 < M) :
    variance s (Y s g) M ≤ loss W (X s) (Y s g) (D M) c ∧
    loss W (X s) (Y s g) (D M) c ≤ 3*(C*(4*M:ℝ)^(s*α))^2 := by
  have hM : (0:ℝ) < M := by exact_mod_cast hm
  have hpos : 0 < H W (X s) (D M) := by
    apply sum_pos
    · intro k hk
      have hk0 := hm.trans_le (mem_Ico.mp hk).1
      have hx := (show 0 < z s k by unfold z; positivity).trans_le (Xbounds hs hk0).1
      unfold W; positivity
    · exact ⟨M,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  constructor
  · rw [square _ _ _ _ hpos c]
    exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ ∑ _k ∈ D M, (1/(M:ℝ))*(C*(4*M:ℝ)^(s*α))^2 := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
      have hk0 := hm.trans_le hk1
      have hd := (width hs hk0).1
      have htime := time_diff hk0 s
      have he : time s (k+1) ≤ s*Real.log (4*M:ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
          (by exact_mod_cast (show k+1 ≤ 4*M by omega))) hs.le
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := time s k) (b := time s (k+1)) (f := fun t => g t-c*Real.exp (t/2))
        (C := C*(4*M:ℝ)^(s*α)) (by
          intro t ht
          rw [Set.uIoc_of_le (sub_nonneg.mp (htime.symm ▸ hd.le))] at ht
          have ht0 : 0 ≤ time s k := mul_nonneg hs.le (Real.log_nonneg
            (by exact_mod_cast (show 1 ≤ k by omega)))
          rw [Real.norm_eq_abs,Real.rpow_def_of_pos (by positivity)]
          refine (bound t (ht0.trans ht.1.le)).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr ?_) hC)
          linarith only [mul_le_mul_of_nonneg_left (ht.2.trans he) ha])
      rw [Real.norm_eq_abs,htime,abs_of_pos hd,intervalIntegral.integral_sub
        (hg.intervalIntegrable _ _) ((show Continuous (fun t : ℝ => c*Real.exp (t/2))
          by fun_prop).intervalIntegrable _ _),intervalIntegral.integral_const_mul,integral_X hk0] at hb
      have hdiff : |Y s g k-c*X s k| ≤ C*(4*M:ℝ)^(s*α) := by
        rw [Y,X,← mul_div_assoc,← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd]
        exact hb
      refine mul_le_mul (one_div_le_one_div_of_le hM (by exact_mod_cast hk1)) ?_
        (sq_nonneg _) (by positivity)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    _ = _ := by
      rw [D,sum_const,nsmul_eq_mul,Nat.card_Ico,show 4*M-M = 3*M by omega]
      push_cast
      field_simp
#print axioms integral_X
#print axioms cell_upper
end OrbOverlap30
namespace OrbOverlap30
/-- The last summand in Cells-crossbound is bounded uniformly through s=12. -/
theorem tail_le {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 < s) (hu : s ≤ 12) :
    δ s m ^ 4 * (if 2 ≤ s then (m:ℝ)^(s/2-2) else 1) ≤ s^4 := by
  have hp : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have h : (if 2 ≤ s then (m:ℝ)^(s/2-2) else 1) ≤ (m:ℝ)^4 := by
    split
    · exact (Real.rpow_le_rpow_of_exponent_le hp (show s/2-2 ≤ ((4:ℕ):ℝ) by push_cast; linarith)).trans_eq (Real.rpow_natCast _ _)
    · exact one_le_pow₀ hp
  have hd := width hs hm
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hd.1.le 4)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hd.1.le hm0.le) ((le_div_iff₀ hm0).mp hd.2) 4
#print axioms tail_le
end OrbOverlap30

namespace OrbCount30
open OrbWeights30 OrbRows30
variable {ι : Type*} [DecidableEq ι] (w z : ι → ℝ) (S : ℕ → Finset ι)

/-- Uniform overlap and coverage between consecutive successful starts
permit the transfer without testing the joint statistic. -/
theorem strong_gaps (hw : ∀ i, 0 ≤ w i) (hm : ∀ᶠ n in atTop, 0 < mass (S n) w)
    {p : ℕ → Prop} (hun : ∀ q, ∃ n, q < n ∧ p n) {A : ℝ} (ha : 0 ≤ A)
    (cover : ∀ᶠ m in atTop, ∀ q n, m ≤ q → q < n → Successive p m n →
      n ≤ m^2 ∧ S q ⊆ S m ∪ S n ∧ mass (S m) w ≤ A*mass (S m ∩ S n) w) :
    subpower (fun n => V w z (S n)) ↔ subOn p (fun n => V w z (S n)) := by
  constructor
  · intro h ε he
    obtain ⟨C,hc,hf⟩ := h ε he
    exact ⟨C,hc,hf.mono fun _ h _ => h⟩
  intro h ε he
  obtain ⟨C,hc,hc'⟩ := h (ε/2) (by positivity)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hm.and (hc'.and cover))
  refine ⟨(1+2*A)*(C+C),by positivity,?_⟩
  filter_upwards [bracket hun (k+1)] with q hq
  obtain ⟨m,n,hk',hmq,hqn,hpm,hpn,hnext,_⟩ := hq
  have suc : Successive p m n := ⟨by omega,hpm,hpn,hnext⟩
  obtain ⟨hn,hsub,hfrac⟩ := (hk m (by omega)).2.2 q n hmq hqn suc
  have hv := overlap_count w z hw (S m) (S n) (S q) (hk q (by omega)).1
    (hk m (by omega)).1 hsub ha hfrac
  have hm' := ((hk m (by omega)).2.1 hpm).trans
    (mul_le_mul_of_nonneg_left (power_pair (by omega : 1 ≤ m) hmq
      (by nlinarith [show 1 ≤ m by omega] : m ≤ m^2) he) hc.le)
  have hn' := ((hk n (by omega)).2.1 hpn).trans
    (mul_le_mul_of_nonneg_left (power_pair (by omega : 1 ≤ m) hmq hn he) hc.le)
  rw [mul_assoc,add_mul C C]
  exact hv.trans (mul_le_mul_of_nonneg_left (add_le_add hm' hn') (by positivity))
#print axioms strong_gaps
end OrbCount30

