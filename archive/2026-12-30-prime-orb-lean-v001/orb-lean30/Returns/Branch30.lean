import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace OrbBranch30
open Filter Asymptotics
open scoped Topology ContDiff
abbrev Param := ℝ × ℝ

/-- Eliminate the periodic point at a regular return. Coordinates in Param
are E, θ. R is the periodic-point residual and J the unreduced objective. -/
theorem eliminate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (n : ℕ∞ω) (hn : n ≠ 0) (R : Param × X → X) (J : Param × X → ℝ)
    (u : Param × X) (hr : R u = 0) (cr : ContDiffAt ℝ n R u)
    (cj : ContDiffAt ℝ n J u)
    (inv : (fderiv ℝ R u ∘L .inr ℝ Param X).IsInvertible) :
    ∃ s : Param → X, s u.1 = u.2 ∧ ContDiffAt ℝ n s u.1 ∧
      (∀ᶠ p in 𝓝 u.1, R (p,s p) = 0) ∧
      (∀ᶠ w in 𝓝 u, R w = 0 ↔ s w.1 = w.2) ∧
      ContDiffAt ℝ n (fun p => J (p,s p)) u.1 ∧
      ∀ {ι : Type} {l : Filter ι} (w : ι → Param × X),
        Tendsto w l (𝓝 u) → (∀ᶠ i in l, R (w i) = 0) →
        (∀ᶠ i in l, J (w i) = J ((w i).1,s (w i).1)) := by
  let s := cr.implicitFunction hn inv
  have hs : s u.1 = u.2 := cr.implicitFunction_apply_self hn inv
  have cs : ContDiffAt ℝ n s u.1 := cr.contDiffAt_implicitFunction hn inv
  have eq : ∀ᶠ w in 𝓝 u, R w = 0 ↔ s w.1 = w.2 := by
    simpa only [hr] using cr.eventually_apply_eq_iff_implicitFunction hn inv
  refine ⟨s, hs, cs, ?_, eq, ?_, ?_⟩
  · simpa only [hr] using cr.eventually_apply_implicitFunction hn inv
  · have hJ : ContDiffAt ℝ n J (u.1,s u.1) := by rw [hs]; exact cj
    exact hJ.comp u.1 (contDiffAt_id.prodMk cs)
  · intro ι l w hw hwR
    filter_upwards [hw.eventually eq, hwR] with i hi hz
    rw [hi.mp hz]

/-- Uniform second-order bound obtained from the mean value inequality. -/
theorem taylor (f : Param → ℝ) (hf : ContDiffAt ℝ 2 f 0) :
    ∃ C > 0, ∀ᶠ z in 𝓝 (0:Param),
      ‖f z - f 0 - fderiv ℝ f 0 z‖ ≤ C * ‖z‖^2 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := hf.fderiv_right (by norm_num)
  obtain ⟨C,hC,hb⟩ := isBigO_iff'.mp h1.differentiableAt_one.isBigO_sub
  obtain ⟨r,hr,br⟩ := Metric.eventually_nhds_iff.mp (hb.and (hf.eventually (by simp)))
  refine ⟨C,hC, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:Param) hr] with z hz
  have hz' : ‖z‖ < r := by simpa using hz
  have aux (w : Param) (hw : w ∈ Metric.closedBall (0:Param) ‖z‖) :
      DifferentiableAt ℝ f w ∧ ‖fderiv ℝ f w - fderiv ℝ f 0‖ ≤ C * ‖z‖ := by
    have hw' : ‖w‖ ≤ ‖z‖ := by simpa using hw
    obtain ⟨bd,cd⟩ := br (y := w) (by simpa using hw'.trans_lt hz')
    refine ⟨cd.differentiableAt (by norm_num), ?_⟩
    simpa using bd.trans (mul_le_mul_of_nonneg_left (show ‖w-0‖ ≤ ‖z‖ by simpa) hC.le)
  have h := (convex_closedBall (0:Param) ‖z‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun w hw => (aux w hw).1) (fun w hw => (aux w hw).2)
    (Metric.mem_closedBall_self (norm_nonneg _)) (show z ∈ Metric.closedBall (0:Param) ‖z‖ by simp)
  simpa [pow_two,mul_assoc] using h

theorem invertible (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : L.IsInvertible := by
  have eq (x : ℝ) : L x = x * L 1 := by simpa using (map_smul L x (1:ℝ))
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · apply ContinuousLinearMap.ext
    intro x
    change L ((L 1)⁻¹ * x) = x
    rw [eq]
    field_simp
  · apply ContinuousLinearMap.ext
    intro x
    change (L 1)⁻¹ * L x = x
    rw [eq x]
    field_simp

noncomputable section
abbrev Triple := Param × ℝ
open ContinuousLinearMap
def P : Triple →L[ℝ] Param :=
  ((fst ℝ ℝ ℝ) ∘L (fst ℝ Param ℝ)).prod (snd ℝ Param ℝ)
def Q : Triple →L[ℝ] ℝ := (snd ℝ ℝ ℝ) ∘L (fst ℝ Param ℝ)

def stationary (A B : Param → ℝ) (w : Triple) : ℝ := A (P w) + Q w * B (P w)

theorem equation (A B : Param → ℝ) (θ : ℝ)
    (a : ContDiffAt ℝ 2 A (0,θ)) (b : ContDiffAt ℝ 2 B (0,θ)) :
    ContDiffAt ℝ 2 (stationary A B) ((0:Param),θ) ∧
    ∀ v : Triple, fderiv ℝ (stationary A B) ((0:Param),θ) v =
      fderiv ℝ A (0,θ) (v.1.1,v.2) + v.1.2 * B (0,θ) := by
  let u : Triple := (0,θ)
  change ContDiffAt ℝ 2 A (P u) at a
  change ContDiffAt ℝ 2 B (P u) at b
  constructor
  · exact (a.comp u P.contDiff.contDiffAt).add
      (Q.contDiff.contDiffAt.mul (b.comp u P.contDiff.contDiffAt))
  · intro v
    have da := (a.differentiableAt (by norm_num)).hasFDerivAt.comp u P.hasFDerivAt
    have db := (b.differentiableAt (by norm_num)).hasFDerivAt.comp u P.hasFDerivAt
    have d := da.add (Q.hasFDerivAt.mul db)
    change fderiv ℝ ((A ∘ P) + (⇑Q) * (B ∘ P)) u v = _
    rw [d.fderiv]
    change fderiv ℝ A (0,θ) (v.1.1,v.2) + ((0:ℝ) * _ + B (0,θ) * v.1.2) = _
    rw [zero_mul, zero_add, mul_comm (B (0,θ))]

/-- The second parameter is independent. Set it to zero for the frozen
return or to v³/π for the moving return. -/
theorem branch_bound (A B : Param → ℝ) (θ : ℝ)
    (a : ContDiffAt ℝ 2 A (0,θ)) (b : ContDiffAt ℝ 2 B (0,θ))
    (ha : A (0,θ) = 0) (hH : fderiv ℝ A (0,θ) (0,1) ≠ 0) :
    ∃ C > 0, ∀ᶠ w : Triple in 𝓝 ((0:Param),θ), stationary A B w = 0 →
      ‖w.2 - θ + (w.1.1 * fderiv ℝ A (0,θ) (1,0) + w.1.2 * B (0,θ)) /
        fderiv ℝ A (0,θ) (0,1)‖ ≤ C * ‖w.1‖^2 := by
  let u : Triple := (0,θ)
  let D := fderiv ℝ (stationary A B) u
  let L := D ∘L inr ℝ Param ℝ
  let K := D ∘L inl ℝ Param ℝ
  obtain ⟨c,der⟩ := equation A B θ a b
  have hl : L 1 = fderiv ℝ A (0,θ) (0,1) := by
    change D (0,1) = _
    exact (der (0,1)).trans (by simp)
  have hi := invertible L (hl ▸ hH)
  let s := c.implicitFunction (by norm_num) hi
  have hs : s 0 = θ := c.implicitFunction_apply_self (by norm_num) hi
  have ds : fderiv ℝ s 0 = -L.inverse ∘L K :=
    (c.hasStrictFDerivAt_implicitFunction (by norm_num) hi).hasFDerivAt.fderiv
  have dz (z : Param) : fderiv ℝ s 0 z =
      -((z.1 * fderiv ℝ A (0,θ) (1,0) + z.2 * B (0,θ)) / fderiv ℝ A (0,θ) (0,1)) := by
    rw [ds]
    change -(L.inverse (K z)) = _
    congr 1
    rw [eq_div_iff hH, ← hl]
    have hk : K z = z.1 * fderiv ℝ A (0,θ) (1,0) + z.2 * B (0,θ) := by
      change D (z,0) = _
      refine (der (z,0)).trans ?_
      rw [show (z.1,(0:ℝ)) = z.1 • ((1,0):Param) by apply Prod.ext <;> simp, map_smul, smul_eq_mul]
    have e (x : ℝ) : x * L 1 = L x := by simpa using (map_smul L x (1:ℝ)).symm
    rw [e, hi.self_apply_inverse, hk]
  have base : stationary A B u = 0 := by
    change A (0,θ) + 0 * B (0,θ) = 0
    simp [ha]
  obtain ⟨C,hC,bd⟩ := taylor s (c.contDiffAt_implicitFunction (by norm_num) hi)
  refine ⟨C,hC, ?_⟩
  have tend : Tendsto (fun w : Triple => w.1) (𝓝 u) (𝓝 (0:Param)) := continuousAt_fst
  filter_upwards [tend.eventually bd, c.eventually_apply_eq_iff_implicitFunction (by norm_num) hi] with w hw he
  intro h
  have eq : s w.1 = w.2 := he.mp (h.trans base.symm)
  rw [eq, hs, dz, sub_neg_eq_add] at hw
  exact hw
end

noncomputable section
open Real
def A (J : Param → ℝ) (u : Param) := fderiv ℝ J u (0,1)
def B (J : Param → ℝ) (u : Param) := fderiv ℝ J u (1,0)
def H (J : Param → ℝ) (θ : ℝ) := fderiv ℝ (A J) (0,θ) (0,1)
def W (J : Param → ℝ) (θ : ℝ) := fderiv ℝ (A J) (0,θ) (1,0)

/-- No Taylor data required beyond C³ regularity of J. -/
theorem moving_v {ι : Type} {l : Filter ι} (J : Param → ℝ) (θ : ℝ)
    (cj : ContDiffAt ℝ 3 J (0,θ)) (zero : A J (0,θ) = 0) (pos : 0 < H J θ)
    (v x : ι → ℝ) (hv : Tendsto v l (𝓝 0)) (hx : Tendsto x l (𝓝 θ))
    (station : ∀ᶠ i in l, A J (v i ^ 2,x i) + v i ^ 3 / π * B J (v i ^ 2,x i) = 0) :
    (fun i => x i - θ + W J θ / H J θ * v i ^ 2 +
      B J (0,θ) / (π * H J θ) * v i ^ 3) =O[l] (fun i => v i ^ 4) := by
  have dc : ContDiffAt ℝ 2 (fderiv ℝ J) (0,θ) := cj.fderiv_right (by norm_num)
  have ca : ContDiffAt ℝ 2 (A J) (0,θ) := dc.clm_apply contDiffAt_const
  have cb : ContDiffAt ℝ 2 (B J) (0,θ) := dc.clm_apply contDiffAt_const
  obtain ⟨C,hC,hb⟩ := branch_bound _ _ θ ca cb zero pos.ne'
  have tv : Tendsto (fun i => v i ^ 2) l (𝓝 0) := by simpa using hv.pow 2
  have tz : Tendsto (fun i => v i ^ 3 / π) l (𝓝 0) := by simpa using (hv.pow 3).div_const π
  have tt : Tendsto (fun i => ((v i ^ 2,v i ^ 3 / π),x i)) l (𝓝 ((0:Param),θ)) :=
    (tv.prodMk_nhds tz).prodMk_nhds hx
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [tt.eventually hb, station, hv.norm.eventually (gt_mem_nhds (by simpa using pi_pos : ‖(0:ℝ)‖ < π))] with i hi hs hv'
  have bd := hi hs
  have sm : ‖v i ^ 3 / π‖ ≤ ‖v i ^ 2‖ := by
    rw [norm_div, Real.norm_of_nonneg pi_pos.le, div_le_iff₀ pi_pos, pow_succ, norm_mul]
    exact mul_le_mul_of_nonneg_left hv'.le (norm_nonneg _)
  have ne : ‖(v i ^ 2,v i ^ 3 / π)‖^2 = ‖v i ^ 4‖ := by
    rw [Prod.norm_def, max_eq_left sm, norm_pow, norm_pow, ← pow_mul]
  change ‖x i - θ + (v i ^ 2 * W J θ + (v i ^ 3 / π)*B J (0,θ))/H J θ‖ ≤
    C * ‖(v i ^ 2,v i ^ 3 / π)‖^2 at bd
  rw [ne] at bd
  have he : x i - θ + W J θ / H J θ * v i ^ 2 +
      B J (0,θ) / (π * H J θ) * v i ^ 3 =
      x i - θ + (v i ^ 2 * W J θ + (v i ^ 3 / π)*B J (0,θ))/H J θ := by
    have hp := Real.pi_pos
    field_simp
    ring
  rw [he]
  exact bd
/-- Purely local clock terms are separated from the moving-phase term.
The change v=t+O(t³) and the local clock expansion are the inputs
from the preceding sections. -/
theorem shift {ι : Type} {l : Filter ι} (J : Param → ℝ) (θ b₁ b₃ : ℝ)
    (cj : ContDiffAt ℝ 3 J (0,θ)) (zero : A J (0,θ) = 0) (pos : 0 < H J θ)
    (v t x δ : ι → ℝ) (ht : Tendsto t l (𝓝 0)) (hx : Tendsto x l (𝓝 θ))
    (dv : (fun i => v i - t i) =O[l] (fun i => t i ^ 3))
    (clock : (fun i => δ i - x i - (b₁*t i+b₃*t i^3)) =O[l] (fun i => t i^4))
    (station : ∀ᶠ i in l, A J (v i ^ 2,x i) + v i ^ 3 / π * B J (v i ^ 2,x i) = 0) :
    (fun i => δ i - (θ + b₁*t i - W J θ / H J θ * t i ^ 2 +
      (b₃ - B J (0,θ)/(π*H J θ)) * t i ^ 3)) =O[l] (fun i => t i ^ 4) := by
  have small : ∀ᶠ i in l, ‖t i‖ ≤ 1 := ht.norm.eventually_le_const (by simp)
  have pow (m n : ℕ) (h : n ≤ m) :
      (fun i => t i ^ m) =O[l] (fun i => t i ^ n) := by
    apply IsBigO.of_bound'
    filter_upwards [small] with i hi
    rw [norm_pow,norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) hi h
  have self := isBigO_refl t l
  have vt : v =O[l] t := by
    have h := (dv.trans (pow 3 1 (by decide))).congr_right (g₂ := t) (fun i => pow_one _)
    exact (h.add self).congr_left fun i => sub_add_cancel _ _
  have d2 : (fun i => v i ^ 2 - t i ^ 2) =O[l] (fun i => t i^4) :=
    (dv.mul (vt.add self)).congr (fun i => by ring) (fun i => by ring)
  have q : (fun i => v i ^ 2 + v i * t i + t i ^ 2) =O[l] (fun i => t i^2) :=
    ((vt.pow 2).add ((vt.mul self).congr_right (fun i => (pow_two (t i)).symm))).add (self.pow 2)
  have d3 : (fun i => v i ^ 3 - t i ^ 3) =O[l] (fun i => t i^4) := by
    have h : (fun i => v i ^ 3 - t i ^ 3) =O[l] (fun i => t i^5) :=
      (dv.mul q).congr (fun i => by ring) (fun i => by ring)
    exact h.trans (pow 5 4 (by decide))
  have h := (moving_v J θ cj zero pos v x (vt.trans_tendsto ht) hx station).trans (vt.pow 4)
  exact (((h.add clock).sub (d2.const_mul_left (W J θ/H J θ))).sub
    (d3.const_mul_left (B J (0,θ)/(π*H J θ)))).congr_left (fun i => by ring)

/-- In either clock, the coordinate t is 2π/(p-shift). -/
private theorem speed (p θ : ℝ) (h : p-θ ≠ 0) :
    HasDerivAt (fun y => 2*π/(p-y)) ((2*π/(p-θ))^2/(2*π)) θ := by
  have r := (hasDerivAt_const θ (2*π)).fun_div ((hasDerivAt_id' θ).const_sub p) h
  convert r using 1
  have hp := Real.pi_pos
  field_simp
  ring

/-- Chain rule and Fermat at a fixed period, with coordinates (E,θ). -/
private theorem critical (p θ : ℝ) (h : p-θ ≠ 0)
    (J : ℝ × ℝ → ℝ) (D : ℝ × ℝ →L[ℝ] ℝ)
    (diff : HasFDerivAt J D ((2*π/(p-θ))^2, θ))
    (loc : IsLocalMin (fun y => J ((2*π/(p-y))^2, y)) θ) :
    D (0,1) + (2*π/(p-θ))^3/π * D (1,0) = 0 := by
  have e : HasDerivAt (fun y => (2*π/(p-y))^2) ((2*π/(p-θ))^3/π) θ := by
    convert (speed p θ h).pow 2 using 1
    norm_num
    have hp := Real.pi_pos
    field_simp
  have r := loc.hasDerivAt_eq_zero (diff.comp_hasDerivAt_of_eq θ (e.prodMk (hasDerivAt_id' θ)) rfl)
  have eq (z : ℝ) : D (z,1) = D (0,1)+z*D (1,0) := by
    rw [show (z, (1:ℝ)) = ((0,1) : ℝ × ℝ) + z • ((1,0) : ℝ × ℝ) by simp, map_add, map_smul, smul_eq_mul]
  exact (eq _).symm.trans r


/-- The first coordinate change follows already from a bounded linear
clock correction. No separate estimate on the phase is required. -/
theorem coordinate {ι : Type} {l : Filter ι} (v t : ι → ℝ)
    (ht : Tendsto t l (𝓝 0)) (nz : ∀ᶠ i in l, v i ≠ 0 ∧ t i ≠ 0)
    (clock : (fun i => 2*π/v i - 2*π/t i) =O[l] t) :
    v =O[l] t ∧ (fun i => v i - t i) =O[l] (fun i => t i ^ 3) := by
  have hp := Real.pi_pos
  have ratio : Tendsto (fun i => t i/v i) l (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add
      ((ht.mul (clock.trans_tendsto ht)).div_const (2*π))
    rw [zero_mul, zero_div, add_zero] at h
    apply h.congr'
    filter_upwards [nz] with i hi
    obtain ⟨hv,ht'⟩ := hi
    field_simp
    ring
  have vt : v =O[l] t := isBigO_of_div_tendsto_nhds_of_ne_zero ratio one_ne_zero
  refine ⟨vt, ?_⟩
  apply (((vt.mul (isBigO_refl t l)).mul clock).const_mul_left (-1/(2*π))).congr'
  · filter_upwards [nz] with i hi
    obtain ⟨hv,ht'⟩ := hi
    field_simp
    ring
  · exact Eventually.of_forall (fun i => by ring)

/-- Moving minimum (421) for a C³ reduced return along any family of
fixed-period chambers approaching the nondegenerate limiting phase. -/
theorem minimum {ι : Type} {l : Filter ι} (J : Param → ℝ) (θ b₁ b₃ : ℝ)
    (cj : ContDiffAt ℝ 3 J (0,θ)) (zero : A J (0,θ) = 0) (pos : 0 < H J θ)
    (p t x : ι → ℝ) (ht : Tendsto t l (𝓝 0)) (hx : Tendsto x l (𝓝 θ))
    (nz : ∀ᶠ i in l, p i - x i ≠ 0 ∧ t i ≠ 0)
    (clock : (fun i => 2*π/(2*π/(p i-x i)) - 2*π/t i - (b₁*t i+b₃*t i^3)) =O[l] (fun i => t i^4))
    (loc : ∀ᶠ i in l, IsLocalMin (fun y => J ((2*π/(p i-y))^2,y)) (x i)) :
    (fun i => p i - 2*π/t i - (θ + b₁*t i - W J θ / H J θ * t i ^ 2 +
      (b₃ - B J (0,θ)/(π*H J θ)) * t i ^ 3)) =O[l] (fun i => t i ^ 4) := by
  let v i := 2*π/(p i-x i)
  have hp := Real.pi_pos
  have small : ∀ n : ℕ, 1 < n → (fun i => t i ^ n) =O[l] t := by
    intro n hn
    simpa [Function.comp_def] using! ((isLittleO_pow_pow (𝕜 := ℝ) hn).isBigO.comp_tendsto ht)
  have cc : (fun i => 2*π/v i - 2*π/t i) =O[l] t := by
    have leading := ((isBigO_refl t l).const_mul_left b₁).add ((small 3 (by decide)).const_mul_left b₃)
    exact ((clock.trans (small 4 (by decide))).add leading).congr_left (fun i => sub_add_cancel _ _)
  obtain ⟨vt,dv⟩ := coordinate v t ht (nz.mono fun i hi =>
    ⟨div_ne_zero (by positivity) hi.1, hi.2⟩) cc
  apply shift J θ b₁ b₃ cj zero pos v t x (fun i => p i - 2*π/t i) ht hx dv
  · apply clock.congr_left
    intro i
    rw [div_div_cancel₀ (by positivity : 2*π ≠ 0)]
    ring
  · have tv : Tendsto (fun i => v i ^ 2) l (𝓝 0) := by simpa using (vt.trans_tendsto ht).pow 2
    filter_upwards [loc, nz, (tv.prodMk_nhds hx).eventually (cj.eventually (by simp))] with i hi hn hc
    exact critical (p i) (x i) hn.1 J _ (hc.differentiableAt (by norm_num)).hasFDerivAt hi

#print axioms coordinate
#print axioms minimum

#print axioms shift

end
#print axioms moving_v

#print axioms equation
#print axioms branch_bound
#print axioms eliminate
#print axioms taylor
#print axioms invertible
/-- Stability for a regular periodic-point residual. With the same
parameters on both inputs, a residual error of any order transfers
to a point error of that order. Only strict differentiability at the
limiting point is needed. -/
theorem stability {Y X ι : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {l : Filter ι}
    {R : Y × X → X} {D : Y × X →L[ℝ] X} {u : Y × X}
    (diff : HasStrictFDerivAt R D u)
    (inv : (D ∘L .inr ℝ Y X).IsInvertible)
    (p : ι → Y) (x y : ι → X)
    (hp : Tendsto p l (𝓝 u.1)) (hx : Tendsto x l (𝓝 u.2)) (hy : Tendsto y l (𝓝 u.2)) :
    (fun i => x i - y i) =O[l] (fun i => R (p i,x i) - R (p i,y i)) := by
  let L := D ∘L ContinuousLinearMap.inr ℝ Y X
  let z i := x i - y i
  have lo : Tendsto (fun i => ((p i,x i),(p i,y i))) l (𝓝 (u,u)) :=
    (hp.prodMk_nhds hx).prodMk_nhds (hp.prodMk_nhds hy)
  have ib : z =O[l] (fun i => L (z i)) := by
    apply IsBigO.of_bound ‖L.inverse‖
    exact Eventually.of_forall fun i =>
      (congrArg norm (inv.inverse_apply_self (z i))).symm.le.trans (L.inverse.le_opNorm _)
  have ib' : (fun i => (p i,x i) - (p i,y i)) =O[l] (fun i => L (z i)) := by
    apply IsBigO.trans _ ib
    apply IsBigO.of_bound'
    exact Eventually.of_forall fun i => by simp [Prod.norm_def,z]
  have he : (fun i => R (p i,x i) - R (p i,y i)) ~[l] (fun i => L (z i)) := by
    have h := (diff.isLittleO.comp_tendsto lo).trans_isBigO ib'
    change (fun i => R (p i,x i) - R (p i,y i) - D ((p i,x i) - (p i,y i))) =o[l]
      (fun i => L (z i)) at h
    have sub (i : ι) : (p i,x i) - (p i,y i) = ((0:Y),z i) := by
      apply Prod.ext <;> simp [z]
    simp only [sub] at h
    exact h
  exact ib.trans he.isBigO_symm

#print axioms stability

noncomputable section
open Real

/-- An actual branch only needs to solve the smooth truncation to
O(v⁴). The truncation may be J₀(θ) + E J₁(θ). -/
theorem truncated {ι : Type} {l : Filter ι} (J : Param → ℝ) (θ b₁ b₃ : ℝ)
    (cj : ContDiffAt ℝ 3 J (0,θ)) (zero : A J (0,θ) = 0) (pos : 0 < H J θ)
    (v t x δ : ι → ℝ) (ht : Tendsto t l (𝓝 0)) (hx : Tendsto x l (𝓝 θ))
    (vt : v =O[l] t) (dv : (fun i => v i - t i) =O[l] (fun i => t i ^ 3))
    (clock : (fun i => δ i - x i - (b₁*t i+b₃*t i^3)) =O[l] (fun i => t i^4))
    (err : (fun i => A J (v i ^ 2,x i) + v i ^ 3 / π * B J (v i ^ 2,x i)) =O[l]
      (fun i => v i ^ 4)) :
    (fun i => δ i - (θ + b₁*t i - W J θ / H J θ * t i ^ 2 +
      (b₃ - B J (0,θ)/(π*H J θ)) * t i ^ 3)) =O[l] (fun i => t i ^ 4) := by
  let R := stationary (A J) (B J)
  let u : Triple := (0,θ)
  let p i : Param := (v i ^ 2, v i ^ 3 / π)
  have hv := vt.trans_tendsto ht
  have tv : Tendsto (fun i => v i ^ 2) l (𝓝 0) := by simpa using hv.pow 2
  have tz : Tendsto (fun i => v i ^ 3 / π) l (𝓝 0) := by simpa using (hv.pow 3).div_const π
  have tp : Tendsto p l (𝓝 u.1) := tv.prodMk_nhds tz
  have dc : ContDiffAt ℝ 2 (fderiv ℝ J) (0,θ) := cj.fderiv_right (by norm_num)
  obtain ⟨c,d⟩ := equation (A J) (B J) θ (dc.clm_apply contDiffAt_const)
    (dc.clm_apply contDiffAt_const)
  have inv : (fderiv ℝ R u ∘L ContinuousLinearMap.inr ℝ Param ℝ).IsInvertible := by
    apply invertible
    change fderiv ℝ (stationary (A J) (B J)) ((0:Param),θ) (0,1) ≠ 0
    rw [d]
    simpa [H] using pos.ne'
  let s := c.implicitFunction (by norm_num) inv
  have hs : s 0 = θ := c.implicitFunction_apply_self (by norm_num) inv
  have ts : Tendsto (fun i => s (p i)) l (𝓝 θ) := by
    rw [← hs]
    exact (c.contDiffAt_implicitFunction (by norm_num) inv).continuousAt.tendsto.comp tp
  have hR : R u = 0 := by change A J (0,θ) + 0 * B J (0,θ) = 0; simp [zero]
  have he : ∀ᶠ i in l, R (p i,s (p i)) = 0 :=
    (tp.eventually (c.eventually_apply_implicitFunction (by norm_num) inv)).mono
      (fun i hi => hi.trans hR)
  have diff : HasStrictFDerivAt R (fderiv ℝ R u) u := c.hasStrictFDerivAt_fderiv (by norm_num)
  have out := stability diff inv p x (fun i => s (p i)) tp hx ts
  have he' : (fun i => x i - s (p i)) =O[l] (fun i => t i ^ 4) := by
    apply out.trans
    apply (err.trans (vt.pow 4)).congr'
    · filter_upwards [he] with i hi
      rw [hi, sub_zero]
      rfl
    · exact EventuallyEq.rfl
  apply shift J θ b₁ b₃ cj zero pos v t (fun i => s (p i)) δ ht ts dv
  · exact (clock.add he').congr_left fun i => by ring
  · exact he
theorem frozen {ι : Type} {l : Filter ι} (J : Param → ℝ) (θ : ℝ)
    (cj : ContDiffAt ℝ 3 J (0,θ)) (zero : A J (0,θ) = 0) (pos : 0 < H J θ)
    (E x : ι → ℝ) (he : Tendsto E l (𝓝 0)) (hx : Tendsto x l (𝓝 θ))
    (stat : ∀ᶠ i in l, A J (E i,x i) = 0) :
    (fun i => x i - θ + W J θ/H J θ*E i) =O[l] (fun i => E i ^ 2) := by
  have dc : ContDiffAt ℝ 2 (fderiv ℝ J) (0,θ) := cj.fderiv_right (by norm_num)
  obtain ⟨C,hC,hb⟩ := branch_bound (A J) (B J) θ (dc.clm_apply contDiffAt_const)
    (dc.clm_apply contDiffAt_const) zero pos.ne'
  have tt : Tendsto (fun i => ((E i,(0:ℝ)),x i)) l (𝓝 ((0:Param),θ)) :=
    (he.prodMk_nhds tendsto_const_nhds).prodMk_nhds hx
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [tt.eventually hb, stat] with i hi hs
  have h := hi (by change A J (E i,x i) + 0 * B J (E i,x i) = 0; simp [hs])
  change ‖x i-θ+(E i * W J θ+0*B J (0,θ))/H J θ‖ ≤ C * ‖(E i,(0:ℝ))‖^2 at h
  rw [zero_mul,add_zero,mul_comm (E i),mul_div_right_comm] at h
  simpa [norm_pow,Prod.norm_def] using h

#print axioms frozen

/-- The true objectives may vary with the period. Only the first
derivatives at the selected points are compared to the C³ truncation.
The E derivative needs just O(v) since it receives the v³ factor. -/
theorem actual {ι : Type} {l : Filter ι} (J : Param → ℝ) (θ b₁ b₃ : ℝ)
    (cj : ContDiffAt ℝ 3 J (0,θ)) (zero : A J (0,θ) = 0) (pos : 0 < H J θ)
    (p t x : ι → ℝ) (ht : Tendsto t l (𝓝 0)) (hx : Tendsto x l (𝓝 θ))
    (nz : ∀ᶠ i in l, p i - x i ≠ 0 ∧ t i ≠ 0)
    (clock : (fun i => p i - x i - 2*π/t i - (b₁*t i+b₃*t i^3)) =O[l] (fun i => t i^4))
    (obj : ι → Param → ℝ)
    (loc : ∀ᶠ i in l, IsLocalMin (fun y => obj i ((2*π/(p i-y))^2,y)) (x i))
    (diff : ∀ᶠ i in l, DifferentiableAt ℝ (obj i) ((2*π/(p i-x i))^2,x i))
    (aerr : (fun i => A J ((2*π/(p i-x i))^2,x i) - A (obj i) ((2*π/(p i-x i))^2,x i))
      =O[l] (fun i => (2*π/(p i-x i))^4))
    (berr : (fun i => B J ((2*π/(p i-x i))^2,x i) - B (obj i) ((2*π/(p i-x i))^2,x i))
      =O[l] (fun i => 2*π/(p i-x i))) :
    (fun i => p i - 2*π/t i - (θ + b₁*t i - W J θ / H J θ * t i ^ 2 +
      (b₃ - B J (0,θ)/(π*H J θ)) * t i ^ 3)) =O[l] (fun i => t i ^ 4) := by
  let v i := 2*π/(p i-x i)
  have hp := Real.pi_pos
  have small : ∀ n : ℕ, 1 < n → (fun i => t i ^ n) =O[l] t := by
    intro n hn
    simpa [Function.comp_def] using! ((isLittleO_pow_pow (𝕜 := ℝ) hn).isBigO.comp_tendsto ht)
  have cc : (fun i => 2*π/v i - 2*π/t i) =O[l] t := by
    have leading := ((isBigO_refl t l).const_mul_left b₁).add ((small 3 (by decide)).const_mul_left b₃)
    apply ((clock.trans (small 4 (by decide))).add leading).congr_left
    intro i
    unfold v
    rw [div_div_cancel₀ (by positivity : 2*π ≠ 0),sub_add_cancel]
  obtain ⟨vt,dv⟩ := coordinate v t ht (nz.mono fun i hi =>
    ⟨div_ne_zero (by positivity) hi.1, hi.2⟩) cc
  apply truncated J θ b₁ b₃ cj zero pos v t x (fun i => p i - 2*π/t i) ht hx vt dv
  · exact clock.congr_left fun i => by ring
  · have patch := ((((isBigO_refl v l).pow 3).mul berr).const_mul_left π⁻¹).congr_right
      (g₂ := fun i => v i ^ 4) (fun i => by change v i ^ 3 * v i = _; ring)
    apply (aerr.add patch).congr'
    · filter_upwards [loc,diff,nz] with i hi hd hn
      have h : A (obj i) (v i^2,x i) + v i^3/π * B (obj i) (v i^2,x i) = 0 :=
        critical (p i) (x i) hn.1 _ _ hd.hasFDerivAt hi
      change (A J (v i^2,x i) - A (obj i) (v i^2,x i)) +
        π⁻¹ * (v i^3 * (B J (v i^2,x i) - B (obj i) (v i^2,x i))) = _
      rw [div_eq_mul_inv] at h
      rw [div_eq_mul_inv]
      linear_combination -h
    · exact EventuallyEq.rfl

#print axioms actual

#print axioms truncated
end

/-- Truncated periodic residual: even when the selected points solve
a perturbed equation, a residual estimate to any order carries over
to both their displacement and a smooth observable evaluated there. -/
theorem periodic_approx {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {l : Filter ι} {R : Param × X → X} {J : Param × X → ℝ}
    {u : Param × X} (base : R u = 0) (cr : ContDiffAt ℝ 1 R u) (cj : ContDiffAt ℝ 1 J u)
    (inv : (fderiv ℝ R u ∘L .inr ℝ Param X).IsInvertible)
    (p : ι → Param) (x : ι → X) (g : ι → ℝ)
    (hp : Tendsto p l (𝓝 u.1)) (hx : Tendsto x l (𝓝 u.2))
    (err : (fun i => R (p i,x i)) =O[l] g) :
    ∃ s : Param → X, s u.1 = u.2 ∧ ContDiffAt ℝ 1 s u.1 ∧
      (∀ᶠ z in 𝓝 u.1, R (z,s z) = 0) ∧
      (fun i => x i - s (p i)) =O[l] g ∧
      (fun i => J (p i,x i) - J (p i,s (p i))) =O[l] g := by
  let s := cr.implicitFunction one_ne_zero inv
  have hs : s u.1 = u.2 := cr.implicitFunction_apply_self one_ne_zero inv
  have cs : ContDiffAt ℝ 1 s u.1 := cr.contDiffAt_implicitFunction one_ne_zero inv
  have exactR : ∀ᶠ z in 𝓝 u.1, R (z,s z) = 0 := by
    simpa only [base] using cr.eventually_apply_implicitFunction one_ne_zero inv
  have ts : Tendsto (fun i => s (p i)) l (𝓝 u.2) := by
    rw [← hs]
    exact cs.continuousAt.tendsto.comp hp
  have displacement : (fun i => x i - s (p i)) =O[l] g := by
    apply (stability (cr.hasStrictFDerivAt_fderiv one_ne_zero) inv p x _ hp hx ts).trans
    apply err.congr'
    · filter_upwards [hp.eventually exactR] with i hi
      rw [hi, sub_zero]
    · exact EventuallyEq.rfl
  refine ⟨s,hs,cs,exactR,displacement,?_⟩
  have tend : Tendsto (fun i => ((p i,x i),(p i,s (p i)))) l (𝓝 (u,u)) :=
    (hp.prodMk_nhds hx).prodMk_nhds (hp.prodMk_nhds ts)
  apply ((cj.hasStrictFDerivAt_fderiv one_ne_zero).isBigO_sub.comp_tendsto tend).trans
  apply IsBigO.trans _ displacement
  apply IsBigO.of_bound'
  exact Eventually.of_forall fun i => by simp [Prod.norm_def]

#print axioms periodic_approx

noncomputable section
open Real
/-- Identify every coefficient in (421) using the first two rows of
the H1 expansion. No analyticity at E=0 of the original return is used. -/
theorem jet (j k : ℝ → ℝ) (θ : ℝ)
    (cj : ContDiffAt ℝ 3 j θ) (ck : ContDiffAt ℝ 3 k θ) :
    let J := fun u : Param => j u.2 + u.1 * k u.2
    ContDiffAt ℝ 3 J (0,θ) ∧ A J (0,θ) = deriv j θ ∧ B J (0,θ) = k θ ∧
      H J θ = deriv (deriv j) θ ∧ W J θ = deriv k θ ∧
      (∀ᶠ z in 𝓝 ((0:ℝ),θ), A J z = deriv j z.2 + z.1 * deriv k z.2 ∧ B J z = k z.2) := by
  let J := fun u : Param => j u.2 + u.1 * k u.2
  have c : ContDiffAt ℝ 3 J (0,θ) :=
    (cj.comp (0,θ) contDiffAt_snd).add (contDiffAt_fst.mul (ck.comp (0,θ) contDiffAt_snd))
  have partials : ∀ᶠ z in 𝓝 ((0:ℝ),θ),
      A J z = deriv j z.2 + z.1 * deriv k z.2 ∧ B J z = k z.2 := by
    have ts : Tendsto (fun z : Param => z.2) (𝓝 ((0:ℝ),θ)) (𝓝 θ) := continuousAt_snd
    filter_upwards [ts.eventually (cj.eventually (by simp)), ts.eventually (ck.eventually (by simp)),
      c.eventually (by simp)] with z hj hk h
    have d := (h.differentiableAt (by norm_num)).hasFDerivAt
    have y : HasDerivAt (fun y => j y + z.1 * k y) (A J z) z.2 :=
      d.comp_hasDerivAt_of_eq z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)) rfl
    have e : HasDerivAt (fun e => j z.2 + e * k z.2) (B J z) z.1 :=
      d.comp_hasDerivAt_of_eq z.1 ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)) rfl
    constructor
    · exact y.unique (((hj.differentiableAt (by norm_num)).hasDerivAt).add
        ((hk.differentiableAt (by norm_num)).hasDerivAt.const_mul z.1))
    · simpa using e.unique (((hasDerivAt_id' z.1).mul_const (k z.2)).const_add (j z.2))
  have ca : ContDiffAt ℝ 2 (A J) (0,θ) :=
    (c.fderiv_right (by norm_num : (2:ℕ∞ω)+1 ≤ 3)).clm_apply contDiffAt_const
  have da := (ca.differentiableAt (by norm_num)).hasFDerivAt
  have y : HasDerivAt (fun y => A J (0,y)) (H J θ) θ :=
    da.comp_hasDerivAt_of_eq θ ((hasDerivAt_const θ (0:ℝ)).prodMk (hasDerivAt_id' θ)) rfl
  have e : HasDerivAt (fun r => A J (r,θ)) (W J θ) 0 :=
    da.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 θ)) rfl
  have eq : (fun y => A J (0,y)) =ᶠ[𝓝 θ] deriv j := by
    have t : Tendsto (fun y => ((0:ℝ),y)) (𝓝 θ) (𝓝 (0,θ)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [t.eventually partials] with z hz
    simpa using hz.1
  have eq' : (fun r => A J (r,θ)) =ᶠ[𝓝 (0:ℝ)] (fun r => deriv j θ + r * deriv k θ) := by
    have t : Tendsto (fun r => (r,θ)) (𝓝 (0:ℝ)) (𝓝 (0,θ)) := tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (t.eventually partials).mono (fun z hz => hz.1)
  exact ⟨c, by simpa using partials.self_of_nhds.1, partials.self_of_nhds.2,
    y.deriv.symm.trans eq.deriv_eq,
    e.deriv.symm.trans (eq'.deriv_eq.trans (by simpa using
      (((hasDerivAt_id' (0:ℝ)).mul_const (deriv k θ)).const_add (deriv j θ)).deriv)), partials⟩

#print axioms jet

/-- Equation (421) in the notation of the two H1 coefficients j=J₀,
k=J₁. Only derivative errors at the selected interior minima are needed. -/
theorem paper {ι : Type} {l : Filter ι} (j k : ℝ → ℝ) (θ b₁ b₃ : ℝ)
    (cj : ContDiffAt ℝ 3 j θ) (ck : ContDiffAt ℝ 3 k θ)
    (zero : deriv j θ = 0) (pos : 0 < deriv (deriv j) θ)
    (p t x : ι → ℝ) (ht : Tendsto t l (𝓝 0)) (hx : Tendsto x l (𝓝 θ))
    (nz : ∀ᶠ i in l, p i - x i ≠ 0 ∧ t i ≠ 0)
    (clock : (fun i => p i - x i - 2*π/t i - (b₁*t i+b₃*t i^3)) =O[l] (fun i => t i^4))
    (obj : ι → Param → ℝ)
    (loc : ∀ᶠ i in l, IsLocalMin (fun y => obj i ((2*π/(p i-y))^2,y)) (x i))
    (diff : ∀ᶠ i in l, DifferentiableAt ℝ (obj i) ((2*π/(p i-x i))^2,x i))
    (aerr : (fun i => A (obj i) ((2*π/(p i-x i))^2,x i) -
      (deriv j (x i) + (2*π/(p i-x i))^2 * deriv k (x i))) =O[l] (fun i => (2*π/(p i-x i))^4))
    (berr : (fun i => B (obj i) ((2*π/(p i-x i))^2,x i) - k (x i))
      =O[l] (fun i => 2*π/(p i-x i))) :
    (fun i => p i - 2*π/t i - (θ + b₁*t i - deriv k θ / deriv (deriv j) θ * t i ^ 2 +
      (b₃ - k θ/(π*deriv (deriv j) θ)) * t i ^ 3)) =O[l] (fun i => t i ^ 4) := by
  let J := fun u : Param => j u.2 + u.1 * k u.2
  obtain ⟨c,a,b,h,w,_⟩ := jet j k θ cj ck
  rw [← w, ← h, ← b]
  apply actual J θ b₁ b₃ c (a.trans zero) (h.symm ▸ pos) p t x ht hx nz clock obj loc diff
  · apply (aerr.neg_left).congr'
    · filter_upwards [hx.eventually (cj.eventually (by simp)), hx.eventually (ck.eventually (by simp))]
        with i hi hk
      let e := (2*π/(p i-x i))^2
      have cd : ContDiffAt ℝ 3 J (e,x i) :=
        (hi.comp (e,x i) contDiffAt_snd).add (contDiffAt_fst.mul (hk.comp (e,x i) contDiffAt_snd))
      have d : HasDerivAt (fun y => j y + e * k y) (A J (e,x i)) (x i) :=
        (cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq (x i)
          ((hasDerivAt_const (x i) e).prodMk (hasDerivAt_id' (x i))) rfl
      have de := d.unique (((hi.differentiableAt (by norm_num)).hasDerivAt).add
        ((hk.differentiableAt (by norm_num)).hasDerivAt.const_mul e))
      rw [neg_sub]
      exact congrArg (fun z => z - A (obj i) (e,x i)) de.symm
    · exact EventuallyEq.rfl
  · apply (berr.neg_left).congr'
    · filter_upwards [hx.eventually (cj.eventually (by simp)), hx.eventually (ck.eventually (by simp))]
        with i hi hk
      let e := (2*π/(p i-x i))^2
      have cd : ContDiffAt ℝ 3 J (e,x i) :=
        (hi.comp (e,x i) contDiffAt_snd).add (contDiffAt_fst.mul (hk.comp (e,x i) contDiffAt_snd))
      have d : HasDerivAt (fun r => j (x i) + r * k (x i)) (B J (e,x i)) e :=
        (cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq e
          ((hasDerivAt_id' e).prodMk (hasDerivAt_const e (x i))) rfl
      have de : B J (e,x i) = k (x i) := by
        simpa using d.unique (((hasDerivAt_id' e).mul_const (k (x i))).const_add (j (x i)))
      rw [neg_sub]
      exact congrArg (fun z => z - B (obj i) (e,x i)) de.symm
    · exact EventuallyEq.rfl
#print axioms paper

end
section Tangents
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {l : Filter ι}

/-- Simultaneous transport of a point and one tangent. e is either
coordinate direction (or any linear combination of them). -/
theorem tangent {R : Param × X → X} {J : Param × X → ℝ}
    {u : Param × X} (e : Param) (cr : ContDiffAt ℝ 2 R u) (cj : ContDiffAt ℝ 2 J u)
    (inv : (fderiv ℝ R u ∘L .inr ℝ Param X).IsInvertible)
    (p : ι → Param) (x y dx dy : ι → X) (d : X) (g : ι → ℝ)
    (hp : Tendsto p l (𝓝 u.1)) (hx : Tendsto x l (𝓝 u.2)) (hy : Tendsto y l (𝓝 u.2))
    (hdx : Tendsto dx l (𝓝 d)) (hdy : Tendsto dy l (𝓝 d))
    (err : (fun i => R (p i,x i) - R (p i,y i)) =O[l] g)
    (derr : (fun i => fderiv ℝ R (p i,x i) (e,dx i) - fderiv ℝ R (p i,y i) (e,dy i)) =O[l] g) :
    (fun i => dx i - dy i) =O[l] g ∧
    (fun i => fderiv ℝ J (p i,x i) (e,dx i) - fderiv ℝ J (p i,y i) (e,dy i)) =O[l] g := by
  let a i := (p i,x i)
  let b i := (p i,y i)
  have ta : Tendsto a l (𝓝 u) := hp.prodMk_nhds hx
  have tb : Tendsto b l (𝓝 u) := hp.prodMk_nhds hy
  have pt := (stability (cr.hasStrictFDerivAt_fderiv (by norm_num)) inv p x y hp hx hy).trans err
  have ab : (fun i => a i - b i) =O[l] g := by
    apply IsBigO.trans _ pt
    apply IsBigO.of_bound'
    exact Eventually.of_forall fun i => by simp [a,b,Prod.norm_def]
  let T (q : (Param × X) × X) := fderiv ℝ R q.1 (e,q.2)
  let U (q : (Param × X) × X) := fderiv ℝ J q.1 (e,q.2)
  have cT : ContDiffAt ℝ 1 T (u,d) :=
    ((cr.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).comp (u,d) contDiffAt_fst).clm_apply
      (contDiffAt_const.prodMk contDiffAt_snd)
  have cU : ContDiffAt ℝ 1 U (u,d) :=
    ((cj.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).comp (u,d) contDiffAt_fst).clm_apply
      (contDiffAt_const.prodMk contDiffAt_snd)
  have hv (c : Param × X) :
      HasFDerivAt (fun w : X => (c,w)) (ContinuousLinearMap.inr ℝ (Param × X) X) d :=
    (hasFDerivAt_const c d).prodMk (hasFDerivAt_id d)
  have hT : (fderiv ℝ T (u,d) ∘L .inr ℝ (Param × X) X).IsInvertible := by
    have h1 := cT.differentiableAt_one.hasFDerivAt.comp d (hv u)
    have h2 : HasFDerivAt (fun w : X => fderiv ℝ R u (e,w))
        (fderiv ℝ R u ∘L .inr ℝ Param X) d :=
      (fderiv ℝ R u).hasFDerivAt.comp d ((hasFDerivAt_const e d).prodMk (hasFDerivAt_id d))
    have eq : (fderiv ℝ T (u,d) ∘L .inr ℝ (Param × X) X) = (fderiv ℝ R u ∘L .inr ℝ Param X) := h1.unique h2
    rw [eq]
    exact inv
  have diff := cT.hasStrictFDerivAt_fderiv one_ne_zero
  have hcross : (fun i => T (b i,dy i) - T (a i,dy i)) =O[l] g := by
    apply (diff.isBigO_sub.comp_tendsto ((tb.prodMk_nhds hdy).prodMk_nhds (ta.prodMk_nhds hdy))).trans
    apply IsBigO.trans _ ab
    apply IsBigO.of_bound'
    exact Eventually.of_forall fun i => by simp [Prod.norm_def,norm_sub_rev]
  have tt : (fun i => dx i - dy i) =O[l] g := by
    apply (stability diff hT a dx dy ta hdx hdy).trans
    change (fun i => T (a i,dx i) - T (b i,dy i)) =O[l] g at derr
    exact (derr.add hcross).congr_left fun i => sub_add_sub_cancel _ _ _
  refine ⟨tt, ?_⟩
  apply ((cU.hasStrictFDerivAt_fderiv one_ne_zero).isBigO_sub.comp_tendsto
    ((ta.prodMk_nhds hdx).prodMk_nhds (tb.prodMk_nhds hdy))).trans
  obtain ⟨K,hK⟩ := isBigO_iff.mp ab
  obtain ⟨L,hL⟩ := isBigO_iff.mp tt
  apply IsBigO.of_bound (max K L)
  filter_upwards [hK,hL] with i hk hl
  change ‖(a i,dx i) - (b i,dy i)‖ ≤ _
  rw [Prod.norm_def]
  exact max_le (hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
#print axioms tangent
end Tangents


end OrbBranch30







