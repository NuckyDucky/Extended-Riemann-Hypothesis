import GaussianLogDerivativeDisk
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OrbLambert30
open Complex Filter Metric Set
noncomputable section

/-- A missing value would give a bounded entire logarithmic derivative.
At -1 this derivative vanishes whereas at 0 it cannot vanish. -/
theorem onto (x : ℂ) : ∃ z : ℂ, z * exp z = x := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  by_contra! hn
  let f (z : ℂ) := z * exp z - x
  have nz : ∀ z, f z ≠ 0 := fun z => sub_ne_zero.mpr (hn z)
  have df (z : ℂ) : HasDerivAt f (1 * exp z + z * exp z) z :=
    ((hasDerivAt_id' z).mul (Complex.hasDerivAt_exp z)).sub_const x
  have an : Differentiable ℂ f := fun z => (df z).differentiableAt
  have dh : Differentiable ℂ (logDeriv f) := by
    have he : Differentiable ℂ exp := fun z => (Complex.hasDerivAt_exp z).differentiableAt
    have h : deriv f = fun z => 1 * exp z + z * exp z := funext fun z => (df z).deriv
    unfold logDeriv
    rw [h]
    exact (((differentiable_const _).mul he).add (differentiable_id.mul he)).div an nz
  let a := Real.log (1+‖x‖) - Real.log ‖x‖ + 1
  have bound (u : ℂ) : ‖logDeriv f u‖ ≤ 4*(6+|a|) := by
    let r := 1+‖u‖
    have r1 : 1 ≤ r := by unfold r; simp
    have rp : 0 < r := by linarith
    have up (z : ℂ) (hz : z ∈ ball (0:ℂ) (3*r)) :
        ‖f z‖ ≤ (1+‖x‖)*Real.exp (6*r) := by
      rw [mem_ball,dist_zero_right] at hz
      have b := (Complex.re_le_norm z).trans hz.le
      have c : ‖z‖ ≤ Real.exp (3*r) := by linarith [Real.add_one_le_exp (3*r)]
      have d : 1 ≤ Real.exp (6*r) := Real.one_le_exp (by positivity)
      calc
        _ ≤ ‖z * exp z‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ Real.exp (3*r) * Real.exp (3*r) + ‖x‖ := by
          rw [norm_mul, Complex.norm_exp]
          exact add_le_add_left (mul_le_mul c (Real.exp_le_exp.mpr b) (by positivity) (by positivity)) _
        _ ≤ _ := by
          rw [← Real.exp_add, show 3*r+3*r=6*r by ring]
          nlinarith [mul_le_mul_of_nonneg_left d (norm_nonneg x)]
    have h := AlpogeSuperZeta.logDeriv_le_disk_buffer (f:=f) (r:=r) rp rp.le
      (show r+r<3*r by linarith) (norm_pos_iff.mpr hx) (by simp [f]) an.differentiableOn
      (fun z _ => nz z) up (show ‖u‖ ≤ r by unfold r; linarith)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h
    refine h.trans ?_
    calc
      _ = 4 * (6*r + a) / r := by unfold a; field_simp; ring
      _ ≤ _ := by
        apply (div_le_iff₀ rp).mpr
        nlinarith [le_abs_self a, mul_le_mul_of_nonneg_left r1 (abs_nonneg a)]
  have hb : Bornology.IsBounded (range (logDeriv f)) := by
    apply (isBounded_closedBall (x := (0:ℂ)) (r := 4*(6+|a|))).subset
    rintro _ ⟨u,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact bound u
  have h := dh.apply_eq_apply_of_bounded hb 0 (-1)
  rw [logDeriv_apply, logDeriv_apply, (df 0).deriv, (df (-1)).deriv] at h
  simp [f,hx] at h

theorem enumerate (x : ℂ) : ∃ W : ℤ → ℂ, (∀ i, W i * exp (W i) = x) ∧
    ∀ z : ℂ, z * exp z = x → ∃ i, W i = z := by
  by_cases hx : x = 0
  · subst x
    refine ⟨fun _ => 0, by simp, fun z hz => ⟨0, ?_⟩⟩
    exact ((mul_eq_zero.mp hz).resolve_right (exp_ne_zero z)).symm
  let s := {z : ℂ | z * exp z = x}
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => z * exp z) univ :=
    analyticOnNhd_id.mul analyticOnNhd_cexp
  have hp : sᶜ ∈ codiscrete ℂ := by
    rcases ha.eqOn_or_eventually_ne_of_preconnected
      (analyticOnNhd_const (v := x)) isPreconnected_univ with h|h
    · have hh : (0:ℂ)*exp 0 = x := h (mem_univ 0)
      exact False.elim (hx (by simpa using hh.symm))
    · exact h
  have hc : s.Countable := IsLindelof.of_coe.countable_of_isDiscrete
    (compl_mem_codiscrete_iff.mp hp).2
  obtain ⟨g,hg⟩ := hc.exists_surjective (show s.Nonempty from onto x)
  refine ⟨fun i => g i.toNat, fun i => (g i.toNat).property, fun z hz => ?_⟩
  obtain ⟨n,hn⟩ := hg ⟨z,hz⟩
  exact ⟨n, by simp [hn]⟩

def Pair (L U V : ℂ) := L * Complex.exp V = U ∧ -L * Complex.exp U = V

theorem forward {L U V : ℂ} (hl : L ≠ 0) (pair : Pair L U V) :
    let x := U * Complex.exp U
    x ≠ 0 ∧ V * Complex.exp V = -x ∧ L = -(U*V)/x := by
  have hu : U ≠ 0 := pair.1 ▸ mul_ne_zero hl (Complex.exp_ne_zero V)
  have hx := mul_ne_zero hu (Complex.exp_ne_zero U)
  refine ⟨hx, ?_, (eq_div_iff hx).mpr ?_⟩
  · linear_combination -Complex.exp U * pair.1 + -Complex.exp V * pair.2
  · linear_combination -U * pair.2

theorem backward {x U V : ℂ} (hx : x ≠ 0) (u : U * Complex.exp U = x)
    (v : V * Complex.exp V = -x) : Pair (-(U*V)/x) U V := by
  constructor
  · rw [div_mul_eq_mul_div, div_eq_iff hx]
    linear_combination -U * v
  · rw [← neg_div, div_mul_eq_mul_div, div_eq_iff hx]
    linear_combination V * u

theorem locus {μ L U V : ℂ} (hm : μ ≠ 0) (hl : L ≠ 0)
    (u : U * Complex.exp U = -μ/L) (v : V * Complex.exp V = μ/L) :
    Pair L U V ∧ -(L^2)*Complex.exp U*Complex.exp V = μ ↔ U*V = μ := by
  have fact : Pair L U V → -(L^2)*Complex.exp U*Complex.exp V = U*V := by
    intro p
    linear_combination (-L*Complex.exp U)*p.1 + U*p.2
  constructor
  · rintro ⟨p,h⟩
    exact (fact p).symm.trans h
  · intro prod
    have p := backward (div_ne_zero (neg_ne_zero.mpr hm) hl) u (by rw [v, neg_div, neg_neg] : V * Complex.exp V = -(-μ/L))
    rw [prod, show -μ/(-μ/L)=L by field_simp] at p
    exact ⟨p, (fact p).trans prod⟩

def g (L P : ℂ) := exp (L * exp (-L * P))

theorem multiplier {L U V : ℂ} (h : Pair L U V) :
    deriv (g L) (exp U) = U*V := by
  have d := (((hasDerivAt_id' (exp U)).const_mul (-L)).cexp.const_mul L).cexp
  change HasDerivAt (g L) _ _ at d
  rw [d.deriv,h.2,h.1]
  linear_combination (-L*exp U)*h.1 + U*h.2

def Atlas (W : ℤ → ℂ → ℂ) := ∀ x : ℂ,
  (∀ i, W i x * exp (W i x) = x) ∧ ∀ z : ℂ, z * exp z = x → ∃ i, W i x = z

theorem atlas_exists : ∃ W, Atlas W := by
  choose w hw using enumerate
  exact ⟨fun i x => w x i, hw⟩

variable {W : ℤ → ℂ → ℂ}

theorem cover (w : Atlas W) {L U V : ℂ} (hl : L ≠ 0) (p : Pair L U V) :
    ∃ x : ℂ, x ≠ 0 ∧ ∃ i j : ℤ, W i x = U ∧ W j (-x) = V ∧
      deriv (g L) (exp U) = U*V ∧ L = -(U*V)/x := by
  obtain ⟨hx,hv,he⟩ := forward hl p
  obtain ⟨i,hi⟩ := (w _).2 U rfl
  obtain ⟨j,hj⟩ := (w _).2 V hv
  exact ⟨_,hx,i,j,hi,hj,multiplier p,he⟩

theorem chart (w : Atlas W) {x : ℂ} (hx : x ≠ 0) (i j : ℤ) :
    let U := W i x
    let V := W j (-x)
    let L := -(U*V)/x
    L ≠ 0 ∧ Pair L U V ∧ deriv (g L) (exp U) = U*V := by
  have u := (w x).1 i
  have v := (w (-x)).1 j
  have p := backward hx u v
  have hu := left_ne_zero_of_mul (u.symm ▸ hx : W i x * exp (W i x) ≠ 0)
  have hv := left_ne_zero_of_mul (v.symm ▸ neg_ne_zero.mpr hx : W j (-x) * exp (W j (-x)) ≠ 0)
  exact ⟨div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hu hv)) hx,p,multiplier p⟩

theorem branch_locus {μ L : ℂ} (hm : μ ≠ 0) (hl : L ≠ 0) (i j : ℤ)
    (wi : ∀ x ≠ 0, W i x * exp (W i x) = x)
    (wj : ∀ x ≠ 0, W j x * exp (W j x) = x) :
    (∃ U V, Pair L U V ∧ W i (U*exp U) = U ∧ W j (V*exp V) = V ∧
      deriv (g L) (exp U) = μ) ↔ W i (-μ/L) * W j (μ/L) = μ := by
  have u := wi _ (div_ne_zero (neg_ne_zero.mpr hm) hl)
  have v := wj _ (div_ne_zero hm hl)
  constructor
  · rintro ⟨U,V,p,hi,hj,d⟩
    rw [multiplier p] at d
    obtain ⟨hx,hv,he⟩ := forward hl p
    have h1 : -μ/L = U*exp U := (div_eq_iff hl).mpr (by
      rw [mul_comm,← d]; exact ((eq_div_iff hx).mp he).symm)
    have h2 : μ/L = V*exp V := by rw [hv,← h1,neg_div,neg_neg]
    rw [h1,h2,hi,hj,d]
  · intro h
    have p := ((locus hm hl u v).mpr h).1
    exact ⟨_,_,p,by rw [u],by rw [v],(multiplier p).trans h⟩

#print axioms onto
#print axioms enumerate
#print axioms multiplier
#print axioms atlas_exists
#print axioms cover
#print axioms chart
#print axioms branch_locus
end
end OrbLambert30
