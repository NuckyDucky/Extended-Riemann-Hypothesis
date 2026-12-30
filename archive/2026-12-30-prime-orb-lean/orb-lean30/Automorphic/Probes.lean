import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Polynomial Filter Set
open scoped BigOperators Topology
noncomputable section
namespace OrbProbe
set_option maxHeartbeats 600000

def rootPoly {m : ℕ} (s : Finset (Fin m)) (z : Fin m → ℂ) :=
  ∏ j ∈ s, (X-C (z j) : Polynomial ℂ)

theorem continuous_coeff {m : ℕ} (s : Finset (Fin m)) (k : ℕ) :
    Continuous (fun z : Fin m → ℂ => (rootPoly s z).coeff k) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [rootPoly,continuous_const]
  | @insert i s hi ih =>
    have he (z : Fin m → ℂ) : rootPoly (insert i s) z = rootPoly s z * (X-C (z i)) := by
      rw [rootPoly,Finset.prod_insert hi,mul_comm];rfl
    simp_rw [he]
    cases k with
    | zero =>
      simp only [mul_sub,coeff_sub,coeff_mul_X_zero,coeff_mul_C]
      exact continuous_const.sub ((ih 0).mul (continuous_apply i))
    | succ k =>
      simp_rw [coeff_mul_X_sub_C]
      exact (ih _).sub ((ih _).mul (continuous_apply i))

def readRoot {m : ℕ} (A : ℕ → ℂ) (z : Fin m → ℂ) (k : Fin m) :=
  ∑ j ∈ Finset.range (m+1), (rootPoly Finset.univ z).coeff j * A (m^2+k.val-j)

/-- The root sequence is ordered only as a parametrization. Repetitions
are allowed and any nonempty compact root set, including a finite mesh, works. -/
theorem min_block (m : ℕ) (hm : 0 < m) (D : Set ℂ) (hd : IsCompact D) (hne : D.Nonempty)
    (A : ℕ → ℂ) :
    ∃ (z : Fin m → ℂ) (k : Fin m), (∀ i, z i ∈ D) ∧
      (∀ j, ‖readRoot A z j‖ ≤ ‖readRoot A z k‖) ∧
      ∀ w : Fin m → ℂ, (∀ i, w i ∈ D) → ∃ j, ‖readRoot A z k‖ ≤ ‖readRoot A w j‖ := by
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  let f (i : Fin m) (z : Fin m → ℂ) := ‖readRoot A z i‖
  let V (z : Fin m → ℂ) := Finset.univ.sup' hs (fun i => f i z)
  have hc : Continuous V := by
    refine Continuous.finset_sup'_apply (f:=f) hs ?_
    intro i _
    unfold f readRoot
    exact (continuous_finsetSum _ (fun j _ => (continuous_coeff (m:=m) Finset.univ j).mul continuous_const)).norm
  have hreal (z : Fin m → ℂ) : ∃ k, V z = f k z := by
    obtain ⟨k,_,h⟩ := Finset.exists_mem_eq_sup' hs (fun i => f i z)
    exact ⟨k,h⟩
  let S := Set.univ.pi (fun _ : Fin m => D)
  have hS : IsCompact S := isCompact_univ_pi (fun _ => hd)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨z,hz,hmin⟩ := hS.exists_isMinOn ⟨fun _ => x,fun _ _ => hx⟩ hc.continuousOn
  obtain ⟨k,hk⟩ := hreal z
  refine ⟨z,k,fun i => hz i (mem_univ _),?_,?_⟩
  · intro j
    exact (Finset.le_sup' (fun i => f i z) (Finset.mem_univ j)).trans_eq hk
  intro w hw
  obtain ⟨j,hj⟩ := hreal w
  exact ⟨j,hk.symm.trans_le ((hmin (show w ∈ S from fun i _ => hw i)).trans_eq hj)⟩
#print axioms min_block

def Box (d : ℕ) := {z : ℂ | |z.re| ≤ d ∧ |z.im| ≤ d}
theorem norm_box {d : ℕ} {z : ℂ} (hz : z ∈ Box d) : ‖z‖ ≤ Real.sqrt 2 * d := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hz.1 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hz.2 2
  rw [sq_abs] at h1 h2
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith
theorem compact_box (d : ℕ) : IsCompact (Box d) := by
  have hs : IsClosed (Box d) :=
    (isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  refine (isCompact_closedBall (0:ℂ) (Real.sqrt 2*d)).of_isClosed_subset hs ?_
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact norm_box hz

def feasible (d : ℕ) (w : ℂ) := {q : Fin (d+1) → ℂ | (∀ j, q j ∈ Box d) ∧
  ∑ j, q j*w^j.val = 1}

theorem compact_feasible (d : ℕ) (w : ℂ) : IsCompact (feasible d w) := by
  have hc : Continuous (fun q : Fin (d+1) → ℂ => ∑ j, q j*w^j.val) := by fun_prop
  have he : feasible d w = Set.univ.pi (fun _ : Fin (d+1) => Box d) ∩
      {q | ∑ j, q j*w^j.val = 1} := by ext q;simp [feasible,Set.mem_pi]
  rw [he]
  exact (isCompact_univ_pi fun _ => compact_box d).inter_right (isClosed_eq hc continuous_const)

theorem feasible_nonempty (d : ℕ) (hd : 1 ≤ d) (w : ℂ) : (feasible d w).Nonempty := by
  refine ⟨fun i => if i = 0 then 1 else 0,?_,?_⟩
  · intro j
    change (if j = 0 then (1:ℂ) else 0) ∈ Box d
    split
    · have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
      exact ⟨by simpa using hd',by simp⟩
    simp [Box]
  simp
#print axioms compact_feasible
#print axioms feasible_nonempty

def res {d : ℕ} (K : ℕ) (A : ℕ → ℂ) (q : Fin (d+1) → ℂ) (i : Fin d) :=
  ∑ j, q j * A (K+i.val-j.val)
def side (z : ℂ) := max |z.re| |z.im|
def Obj {d : ℕ} (hd : 1 ≤ d) (K : ℕ) (A : ℕ → ℂ) (q : Fin (d+1) → ℂ) :=
  Finset.univ.sup' (show (Finset.univ : Finset (Fin d)).Nonempty from
    ⟨⟨0,hd⟩,Finset.mem_univ _⟩) (fun i => side (res K A q i))

theorem minimum (d : ℕ) (hd : 1 ≤ d) (K : ℕ) (A : ℕ → ℂ) (w : ℂ) :
    ∃ q ∈ feasible d w, IsMinOn (Obj hd K A) (feasible d w) q := by
  have hc : Continuous (Obj hd K A) := by
    apply Continuous.finset_sup'_apply (f:=fun i q => side (res K A q i))
    intro i _
    have h : Continuous (fun q : Fin (d+1) → ℂ => res K A q i) := by unfold res;fun_prop
    exact (Complex.continuous_re.comp h).abs.max (Complex.continuous_im.comp h).abs
  exact (compact_feasible d w).exists_isMinOn (feasible_nonempty d hd w) hc.continuousOn
#print axioms minimum

def Err (d : ℕ) (ε : ℝ) := Real.sqrt 2 * d * (d+1:ℝ) * ε

theorem res_le {d : ℕ} (K : ℕ) (A B : ℕ → ℂ) (ε : ℝ) (_he : 0 ≤ ε)
    (h : ∀ i, K-d ≤ i → i < K+d → ‖A i-B i‖ ≤ ε) {w : ℂ}
    {q : Fin (d+1) → ℂ} (hq : q ∈ feasible d w) (i : Fin d) :
    ‖res K A q i - res K B q i‖ ≤ Err d ε := by
  unfold res
  rw [←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin (d+1), Real.sqrt 2 * d * ε := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub,norm_mul]
      exact mul_le_mul (norm_box (hq.1 j)) (h (K+i.val-j.val) (by omega) (by omega)) (norm_nonneg _) (by positivity)
    _ = _ := by simp [Err];ring

theorem side_le {z w : ℂ} {r : ℝ} (h : ‖z-w‖ ≤ r) : side z ≤ side w + r := by
  have hr := (Complex.abs_re_le_norm (z-w)).trans h
  have hi := (Complex.abs_im_le_norm (z-w)).trans h
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  have h1 : |z.re| ≤ |w.re|+r := by linarith [abs_sub_abs_le_abs_sub z.re w.re]
  have h2 : |z.im| ≤ |w.im|+r := by linarith [abs_sub_abs_le_abs_sub z.im w.im]
  unfold side
  exact max_le (h1.trans (add_le_add_left (le_max_left _ _) _))
    (h2.trans (add_le_add_left (le_max_right _ _) _))

theorem obj_le {d : ℕ} (hd : 1 ≤ d) (K : ℕ) (A B : ℕ → ℂ) (ε : ℝ) (he : 0 ≤ ε)
    (h : ∀ i, K-d ≤ i → i < K+d → ‖A i-B i‖ ≤ ε) {w : ℂ}
    {q : Fin (d+1) → ℂ} (hq : q ∈ feasible d w) :
    Obj hd K A q ≤ Obj hd K B q + Err d ε := by
  apply Finset.sup'_le
  intro i hi
  exact (side_le (res_le K A B ε he h hq i)).trans
    (add_le_add_left (Finset.le_sup' (fun j => side (res K B q j)) hi) _)

def best {d : ℕ} (hd : 1 ≤ d) (K : ℕ) (A : ℕ → ℂ) (w : ℂ) :=
  Obj hd K A (minimum d hd K A w).choose
def score {d : ℕ} (hd : 1 ≤ d) (K : ℕ) (A : ℕ → ℂ) (W : Finset ℂ) :=
  if h : W.Nonempty then W.sup' h (best hd K A) else 0

theorem score_le {d : ℕ} (hd : 1 ≤ d) (K : ℕ) (A B : ℕ → ℂ) (ε : ℝ) (he : 0 ≤ ε)
    (h : ∀ i, K-d ≤ i → i < K+d → ‖A i-B i‖ ≤ ε) (W : Finset ℂ) :
    score hd K A W ≤ score hd K B W + Err d ε := by
  by_cases hw : W.Nonempty
  · rw [score,dite_eq_left hw,score,dite_eq_left hw]
    apply Finset.sup'_le
    intro w hW
    have hf := (minimum d hd K B w).choose_spec.1
    have hmin := (minimum d hd K A w).choose_spec.2 hf
    exact hmin.trans ((obj_le hd K A B ε he h hf).trans
      (add_le_add_left (Finset.le_sup' (best hd K B) hW) _))
  rw [score,dite_eq_right hw,score,dite_eq_right hw,zero_add]
  unfold Err;positivity

/-- The maximum over the same finite probes of the minimum residual
changes by at most the coefficient-box budget times the input error. -/
theorem rounding {d : ℕ} (hd : 1 ≤ d) (K : ℕ) (A B : ℕ → ℂ) (ε : ℝ) (he : 0 ≤ ε)
    (h : ∀ i, K-d ≤ i → i < K+d → ‖A i-B i‖ ≤ ε) (W : Finset ℂ) :
    |score hd K A W - score hd K B W| ≤ Real.sqrt 2 * d * (d+1:ℝ) * ε := by
  have hh : ∀ i, K-d ≤ i → i < K+d → ‖B i-A i‖ ≤ ε := by
    intro i hi hj
    rw [norm_sub_rev];exact h i hi hj
  change _ ≤ Err d ε
  exact abs_le.mpr ⟨by linarith [score_le hd K B A ε he hh W],by linarith [score_le hd K A B ε he h W]⟩
#print axioms rounding
end OrbProbe

namespace OrbProbe
open Real
theorem nonneg {d : ℕ} (hd : 1 ≤ d) (K : ℕ) (A : ℕ → ℂ) (W : Finset ℂ) :
    0 ≤ score hd K A W := by
  unfold score
  split
  · rename_i hw
    obtain ⟨w,h⟩ := hw
    apply le_trans _ (Finset.le_sup' (best hd K A) h)
    let i : Fin d := ⟨0,hd⟩
    unfold best Obj
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
    exact (abs_nonneg _).trans (le_max_left _ _)
  exact le_rfl

theorem rounding_small (d m : ℕ) (hd : d ≤ m) (hm : 3 ≤ m) :
    Real.sqrt 2 * d * (d+1:ℝ) * (1/2^(m^2)) ≤ 1 := by
  have h1 : (d:ℝ)+1 ≤ 2^m := by
    have h : d+1 ≤ 2^m := Nat.succ_le_of_lt (hd.trans_lt Nat.lt_two_pow_self)
    exact_mod_cast h
  have h2 : 1 + m + m ≤ m^2 := by nlinarith
  have h3 : Real.sqrt 2 ≤ 2 := by exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  calc
    _ ≤ (2:ℝ) * 2^m * 2^m := by gcongr;linarith
    _ = (2:ℝ)^(1+m+m) := by rw [pow_add,pow_add,pow_one]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) h2

def exponent (X : ℕ → ℝ) (m : ℕ) := Real.log (1+X m)/(m:ℝ)^2
theorem exponent_le {X Y : ℕ → ℝ} (m : ℕ) (hx : 0 ≤ X m) (hy : 0 ≤ Y m)
    (h : X m ≤ Y m+1) : exponent X m ≤ exponent Y m+Real.log 2/(m:ℝ)^2 := by
  have hl := Real.log_le_log (show 0 < 1+X m by linarith)
    (show 1+X m ≤ (1+Y m)*2 by linarith)
  rw [Real.log_mul (by positivity) (by norm_num)] at hl
  unfold exponent
  rw [←add_div]
  exact div_le_div_of_nonneg_right hl (sq_nonneg _)

theorem exponent_transfer (X Y : ℕ → ℝ) {r : ℝ}
    (h : ∀ᶠ m in atTop, 0 ≤ X m ∧ 0 ≤ Y m ∧ |X m-Y m| ≤ 1)
    (hx : Tendsto (exponent X) atTop (𝓝 r)) : Tendsto (exponent Y) atTop (𝓝 r) := by
  have hz : Tendsto (fun m : ℕ => Real.log 2/(m:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have h1 := hx.sub hz
  have h2 := hx.add hz
  rw [sub_zero] at h1
  rw [add_zero] at h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
  · filter_upwards [h] with m hm
    exact sub_le_iff_le_add.mpr (exponent_le m hm.1 hm.2.1
      (by linarith [(abs_le.mp hm.2.2).2]))
  filter_upwards [h] with m hm
  exact exponent_le m hm.2.1 hm.1 (by linarith [(abs_le.mp hm.2.2).1])

theorem rounded_limit (d : ℕ → ℕ) (W : ℕ → Finset ℂ)
    (A B : ℕ → ℕ → ℂ) (hd : ∀ m, 1 ≤ d m) (hd' : ∀ᶠ m in atTop, d m ≤ m)
    (h : ∀ᶠ m in atTop, ∀ i, m^2-d m ≤ i → i < m^2+d m →
      ‖A m i-B m i‖ ≤ 1/2^(m^2)) (ρ : ℝ)
    (hA : Tendsto (exponent (fun m => score (hd m) (m^2) (A m) (W m)))
      atTop (𝓝 (-Real.log ρ))) :
    Tendsto (exponent (fun m => score (hd m) (m^2) (B m) (W m))) atTop (𝓝 (-Real.log ρ)) := by
  refine exponent_transfer _ _ ?_ hA
  filter_upwards [hd',h,eventually_ge_atTop 3] with m hm he hp
  exact ⟨nonneg _ _ _ _,nonneg _ _ _ _,
    (rounding (hd m) (m^2) (A m) (B m) _ (by positivity) he (W m)).trans
    (rounding_small _ _ hm hp)⟩
#print axioms rounded_limit
end OrbProbe
namespace OrbProbe
def zT (T : ℝ) (s : ℂ) := (s-T)/(s+T-1)
def D (T : ℝ) := Metric.closedBall (↑(1/(2*T):ℝ) : ℂ) (1-1/(2*T))
def right (Z : Set ℂ) := {s ∈ Z | 1/2 < s.re ∧ s.re < 1}
def radii (T : ℝ) (Z : Set ℂ) := insert (1:ℝ) ((fun s => ‖zT T s‖) '' right Z)
def rho (T : ℝ) (Z : Set ℂ) := sInf (radii T Z)
def CL (Z : Set ℂ) := ∀ s ∈ Z, 0 < s.re → s.re < 1 → s.re = 1/2

theorem denom {T : ℝ} (ht : 3 ≤ T) (s : ℂ) (hs : 1/2 < s.re) :
    s+T-1 ≠ 0 := by
  intro e
  have he := congrArg Complex.re e
  simp at he
  linarith

theorem disk {T : ℝ} (ht : 3 ≤ T) (s : ℂ) (hs : 1/2 < s.re) : ‖zT T s‖ < 1 := by
  rw [zT,norm_div,div_lt_one (norm_pos_iff.mpr (denom ht s hs)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.one_re,Complex.one_im]
  nlinarith [mul_pos (show 0 < 2*T-1 by linarith) (show 0 < 2*s.re-1 by linarith)]

theorem allowed {T : ℝ} (ht : 3 ≤ T) (s : ℂ) (hs : 1/2 < s.re) :
    zT T s ∈ D T ↔ 1 ≤ s.re := by
  have hp : 0 < T := by linarith
  have hp' : (T:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hd := denom ht s hs
  have hr : 0 < 1-1/(2*T) := by
    rw [sub_pos,div_lt_iff₀ (by positivity)];linarith
  have he : zT T s-↑(1/(2*T):ℝ) = ↑(1-1/(2*T):ℝ)*((s-1-T)/(s+T-1)) := by
    unfold zT;push_cast;field_simp;ring
  rw [D,Metric.mem_closedBall,dist_eq_norm,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,mul_le_iff_le_one_right hr,norm_div,div_le_one (norm_pos_iff.mpr hd),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.one_re,Complex.one_im]
  constructor
  · intro h
    by_contra! he'
    nlinarith [mul_pos hp (sub_pos.mpr he')]
  intro h
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h)]

theorem rho_le (T : ℝ) (Z : Set ℂ) {r : ℝ} (hr : r ∈ radii T Z) : rho T Z ≤ r := by
  apply csInf_le _ hr
  refine ⟨0,?_⟩
  rintro _ (rfl|⟨s,_,rfl⟩)
  · norm_num
  exact norm_nonneg _

/-- Reflection is required only for zeros in the open critical strip. -/
theorem radius_iff {T : ℝ} (ht : 3 ≤ T) (Z : Set ℂ)
    (href : ∀ s ∈ Z, 0 < s.re → s.re < 1 → ∃ t ∈ Z, t.re = 1-s.re) :
    rho T Z = 1 ↔ CL Z := by
  constructor
  · intro h
    have hnone (u : ℂ) (hu : u ∈ Z) (hu' : u.re < 1) : u.re ≤ 1/2 := by
      by_contra! hgt
      have hr := rho_le T Z (r:=‖zT T u‖) (Or.inr ⟨u,⟨hu,hgt,hu'⟩,rfl⟩)
      rw [h] at hr
      exact (disk ht u hgt).not_ge hr
    intro s hs h0 h1
    obtain ⟨t,ht',he⟩ := href s hs h0 h1
    linarith [hnone s hs h1,hnone t ht' (by linarith)]
  intro h
  refine le_antisymm (rho_le T Z (Or.inl rfl)) ?_
  apply le_csInf ⟨1,Or.inl rfl⟩
  rintro _ (rfl|⟨s,hs,rfl⟩)
  · exact le_rfl
  exact False.elim (hs.2.1.ne' (h s hs.1 (by linarith [hs.2.1]) hs.2.2))

#print axioms allowed
#print axioms radius_iff
end OrbProbe
namespace OrbProbe
/-- Local finiteness is needed only inside strict subdisks. -/
theorem radius_attained {T : ℝ} (Z : Set ℂ)
    (hfin : ∀ r : ℝ, r < 1 → (radii T Z ∩ Set.Iic r).Finite) :
    rho T Z ∈ radii T Z := by
  let R := radii T Z
  by_cases h : ∃ r ∈ R, r < 1
  · obtain ⟨r,hr,hlt⟩ := h
    obtain ⟨x,hx,hmin⟩ := (hfin r hlt).isCompact.exists_isMinOn
      ⟨r,hr,Set.mem_Iic.mpr le_rfl⟩ (continuous_id.continuousOn)
    have hleast : IsLeast R x := by
      refine ⟨hx.1,?_⟩
      intro y hy
      rcases le_total y r with h|h
      · exact hmin (show y ∈ radii T Z ∩ Set.Iic r from ⟨hy,Set.mem_Iic.mpr h⟩)
      exact (show x ≤ r from hx.2).trans h
    change sInf R ∈ R
    rw [hleast.csInf_eq]
    exact hleast.1
  have hleast : IsLeast R 1 := ⟨Or.inl rfl,fun r hr => not_lt.mp fun h' => h ⟨r,hr,h'⟩⟩
  change sInf R ∈ R
  rw [hleast.csInf_eq]
  exact hleast.1

theorem radius_pos {T : ℝ} (ht : 3 ≤ T) (Z : Set ℂ)
    (hfin : ∀ r : ℝ, r < 1 → (radii T Z ∩ Set.Iic r).Finite) :
    0 < rho T Z ∧ rho T Z ≤ 1 ∧
    (rho T Z < 1 → ∃ s ∈ right Z, zT T s ∉ D T ∧ ‖zT T s‖ = rho T Z) := by
  have h := radius_attained Z hfin
  refine ⟨?_,rho_le T Z (Or.inl rfl),?_⟩
  · rcases h with h|⟨s,hs,e⟩
    · rw [h];norm_num
    rw [← e]
    apply norm_pos_iff.mpr
    apply div_ne_zero _ (denom ht s hs.2.1)
    intro e'
    have hT := congrArg Complex.re (sub_eq_zero.mp e')
    rw [Complex.ofReal_re] at hT
    linarith [hs.2.2]
  intro hlt
  rcases h with h|⟨s,hs,e⟩
  · exact False.elim (hlt.ne h)
  exact ⟨s,hs,fun hu => hs.2.2.not_ge ((allowed ht s hs.2.1).mp hu),e⟩
#print axioms radius_pos
end OrbProbe


namespace OrbProbe
theorem powers_bound {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖z^n-w^n‖ ≤ (n:ℝ)*‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show z^n*z-w^n*w=(z^n-w^n)*z+w^n*(z-w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hz).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw))

/-- The derivative estimate follows directly by telescoping powers.
The constant 4 covers even d=1; d≥4 keeps half the normalized value. -/
theorem nearby {d : ℕ} (hd : 4 ≤ d) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hzw : ‖z-w‖ ≤ 2/(d:ℝ)^5)
    {q : Fin (d+1) → ℂ} (hq : q ∈ feasible d w) :
    1/2 ≤ ‖∑ j, q j * z^j.val‖ := by
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have he : ‖(∑ j, q j*z^j.val)-1‖ ≤ 1/2 := by
    have hq' := hq.2
    rw [← hq',← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin (d+1), 2*(d:ℝ)*(d*(2/(d:ℝ)^5)) := by
        apply Finset.sum_le_sum
        intro j _
        rw [←mul_sub,norm_mul]
        have h1 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
        have h2 : (j.val:ℝ) ≤ d := by exact_mod_cast (show j.val ≤ d by omega)
        have h3 := (norm_box (hq.1 j)).trans (mul_le_mul_of_nonneg_right h1 hp.le)
        have h4 := (powers_bound hz hw j.val).trans
          (mul_le_mul h2 hzw (norm_nonneg _) hp.le)
        exact mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right (show (16:ℝ) ≤ (d:ℝ)^2 by nlinarith) hp.le]
  have h := norm_sub_norm_le (1:ℂ) (∑ j, q j*z^j.val)
  rw [norm_one,norm_sub_rev] at h
  linarith
#print axioms nearby
end OrbProbe
namespace OrbBox
open Real MeasureTheory
def boxH (x : ℝ) := ∫ y in Ioc (1/2:ℝ) (3/2), Real.exp (x*y)

theorem continuous_boxH : Continuous boxH := by
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun x y : ℝ => Real.exp (x*y)) (by unfold Function.uncurry;fun_prop)
    (1/2) (3/2)
  simpa only [boxH,intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 3/2)] using! h

theorem mono_boxH : Monotone boxH := by
  have hi (x : ℝ) : IntegrableOn (fun y : ℝ => Real.exp (x*y)) (Ioc (1/2:ℝ) (3/2)) :=
    (show Continuous (fun y => Real.exp (x*y)) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  intro x x' h
  apply setIntegral_mono_on (hi x) (hi x') measurableSet_Ioc
  intro y hy
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by linarith [hy.1]))

theorem boxH_zero : boxH 0 = 1 := by
  simp [boxH,Real.volume_real_Ioc];norm_num

def cell := Ioc (1/2:ℝ) (3/2)
theorem centered (b : ℝ) : boxH b / Real.exp b =
    ∫ t in cell, Real.cosh (b*(t-1)) := by
  let f (t : ℝ) := Real.exp (b*(t-1))
  have hf : Continuous f := by unfold f;fun_prop
  have hg : Continuous (fun t => f (2-t)) := hf.comp (by fun_prop)
  have h1 : IntegrableOn f cell := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun t => f (2-t)) cell := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : (∫ t in cell, f (2-t)) = ∫ t in cell, f t := by
    have h := intervalIntegral.integral_comp_sub_left (a:=1/2) (b:=3/2) f 2
    rw [show (2:ℝ)-3/2=1/2 by norm_num,show (2:ℝ)-1/2=3/2 by norm_num,
      intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_of_le (by norm_num)] at h
    exact h
  have h3 : boxH b / Real.exp b = ∫ t in cell, f t := by
    rw [boxH,←integral_div]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    change Real.exp (b*t)/Real.exp b = Real.exp (b*(t-1))
    rw [←Real.exp_sub,show b*t-b=b*(t-1) by ring]
  have h4 (t : ℝ) : Real.cosh (b*(t-1)) = (f t + f (2-t))/2 := by
    unfold f
    rw [Real.cosh_eq,show b*(2-t-1)= -(b*(t-1)) by ring]
  simp_rw [h4]
  rw [integral_div,integral_add h1 h2,he,h3]
  ring

theorem attenuation (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    boxH (β-1/2) / boxH (1/2) ≤ Real.exp (-(1-β)) := by
  have hi (b : ℝ) : IntegrableOn (fun y : ℝ => Real.cosh (b*(y-1))) cell :=
    (show Continuous (fun y => Real.cosh (b*(y-1))) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have he : boxH (β-1/2) / Real.exp (β-1/2) ≤ boxH (1/2) / Real.exp (1/2) := by
    rw [centered,centered]
    apply setIntegral_mono_on (hi _) (hi _) measurableSet_Ioc
    intro t _
    rw [Real.cosh_le_cosh,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (by rw [abs_of_pos (by norm_num : (0:ℝ)<1/2),abs_le];constructor <;> linarith) (abs_nonneg _)
  have hp : 0 < boxH (1/2) := (show 0 < boxH 0 by rw [boxH_zero];norm_num).trans_le
    (mono_boxH (by norm_num))
  rw [show -(1-β)=β-1/2-1/2 by ring,Real.exp_sub,div_le_div_iff₀ hp (Real.exp_pos _),mul_comm _ (boxH _)]
  exact (div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).mp he
#print axioms attenuation
end OrbBox

namespace OrbBox
open MeasureTheory Real
abbrev cauchy := (volume : Measure ℝ).withDensity
  (fun t : ℝ => ENNReal.ofReal ((Real.pi*(1+t^2))⁻¹))

theorem cauchy_integral (F : ℝ → ℂ) (s : Lp ℂ 2 cauchy) (he : s =ᵐ[cauchy] F) :
    ‖s‖^2 = ∫ t, ‖F t‖^2 * (Real.pi*(1+t^2))⁻¹ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  have h : (∫ t, ‖s t‖^2 ∂cauchy) = ∫ t, ‖F t‖^2 ∂cauchy := by
    apply integral_congr_ae
    filter_upwards [he] with t ht
    rw [ht]
  rw [h]
  unfold cauchy
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_comm]
#print axioms cauchy_integral
end OrbBox
namespace OrbGrowth
open Real MeasureTheory
def U (P : ℝ → ℂ) (x : ℝ) := 2 * ∫ t in Ioc 0 x, ‖P t‖^2
def stopped (P : ℝ → ℂ) (k : ℕ) := U P (Real.log ((2:ℝ)^(2^k:ℕ))) / 4^k
theorem stopped_bound (P : ℝ → ℂ)
    (hi : ∀ x : ℝ, 0 ≤ x → IntegrableOn (fun t => ‖P t‖^2) (Ioc 0 x))
    (hs : Summable (stopped P)) (y : ℝ) (hy : 0 ≤ y) :
    U P y ≤ (∑' k, stopped P k) * (1 + 2*(y/Real.log 2))^2 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hex : ∃ k : ℕ, y/Real.log 2 ≤ (2:ℝ)^k := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (y/Real.log 2) (by norm_num : (1:ℝ) < 2)
    exact ⟨k,hk.le⟩
  let k := Nat.find hex
  have hk : y ≤ Real.log ((2:ℝ)^(2^k:ℕ)) := by
    rw [Real.log_pow,Nat.cast_pow,Nat.cast_ofNat]
    exact (div_le_iff₀ hp).mp (Nat.find_spec hex)
  have hu : (2:ℝ)^k ≤ 1+2*(y/Real.log 2) := by
    by_cases e : k=0
    · rw [e,pow_zero]
      exact le_add_of_nonneg_right (by positivity)
    have he : k-1 < k := by omega
    have he' : (2:ℝ)^(k-1) < y/Real.log 2 := lt_of_not_ge (Nat.find_min hex he)
    rw [show (2:ℝ)^k=2^(k-1)*2 by rw [←pow_succ,show k-1+1=k by omega]]
    linarith
  have hn (j : ℕ) : 0 ≤ stopped P j := by
    unfold stopped U
    exact div_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)) (by positivity)
  have hU : U P y ≤ U P (Real.log ((2:ℝ)^(2^k:ℕ))) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    exact setIntegral_mono_set (hi _ (hy.trans hk)) (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ h => ⟨h.1,h.2.trans hk⟩)
  have hs' := hs.le_tsum k (fun j _ => hn j)
  unfold stopped at hs'
  refine hU.trans (((div_le_iff₀ (by positivity)).mp hs').trans ?_)
  apply mul_le_mul_of_nonneg_left _ (tsum_nonneg hn)
  rw [show (4:ℝ)^k=(2^k:ℝ)^2 by rw [←pow_mul,mul_comm, pow_mul];norm_num]
  exact pow_le_pow_left₀ (by positivity) hu _
#print axioms stopped_bound
end OrbGrowth


namespace OrbBox
open Real MeasureTheory Function
open scoped ENNReal

def mode (t y : ℝ) := Complex.exp (↑(-t*y : ℝ)*Complex.I)
def signal (μ : Measure ℝ) (a : ℝ → ℂ) (t : ℝ) := ∫ y, mode t y * a y ∂μ

theorem finite_cauchy : IsFiniteMeasure cauchy := by
  have hi : Integrable (fun t : ℝ => (Real.pi*(1+t^2))⁻¹) := by
    simpa [mul_inv_rev,mul_comm] using! integrable_inv_one_add_sq.mul_const Real.pi⁻¹
  apply isFiniteMeasure_withDensity
  exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (ae_of_all _ fun t => by change 0 ≤ (Real.pi*(1+t^2))⁻¹;positivity)).mpr hi

theorem signal_mem (μ : Measure ℝ) [SFinite μ] (a : ℝ → ℂ)
    (ha : Measurable a) (hi : Integrable a μ) : MemLp (signal μ a) 2 cauchy := by
  have : IsFiniteMeasure cauchy := finite_cauchy
  have hm : Measurable (fun p : ℝ × ℝ => mode p.1 p.2*a p.2) := by unfold mode;fun_prop
  refine MemLp.of_bound (hm.stronglyMeasurable.integral_prod_right' (ν:=μ)).aestronglyMeasurable
    (∫ y, ‖a y‖ ∂μ) (ae_of_all _ fun t => ?_)
  change ‖signal μ a t‖ ≤ _
  unfold signal
  refine (norm_integral_le_integral_norm _).trans ?_
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi.norm
    (ae_of_all _ fun y => by
      change ‖mode t y*a y‖ ≤ ‖a y‖
      rw [norm_mul,mode,Complex.norm_exp_ofReal_mul_I,one_mul])

theorem signal_norm (μ : Measure ℝ) [SFinite μ] (a : ℝ → ℂ)
    (ha : Measurable a) (hi : Integrable a μ) :
    ‖(signal_mem μ a ha hi).toLp (signal μ a)‖^2 =
      ∫ t, ‖signal μ a t‖^2 * (Real.pi*(1+t^2))⁻¹ :=
  cauchy_integral _ _ (signal_mem μ a ha hi).coeFn_toLp
#print axioms signal_norm
end OrbBox

