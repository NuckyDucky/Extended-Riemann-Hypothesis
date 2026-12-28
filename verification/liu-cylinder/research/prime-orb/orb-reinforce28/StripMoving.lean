import StripShape
import FallingPrice
import OrbMesh

/-!
## Charge a single straight tent by its actual declining profile

The finite level comparisons keep both the old and new physical
batches fixed. At the last level the new batch costs no more than
zero. No continuity of a price is used.
-/
noncomputable section
namespace OrbArithmetic.Rungs
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
open OrbArithmetic.Windows
open PrimeOrb.Strips
open scoped Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h x R U : ℝ} {j : ℕ}

open OrbArithmetic.Level

def peak (a b : ℝ) := (b-a)/2

lemma shape_le (ha : 0 < a) (hb : 0 < b) (x : ℝ) (j : ℕ) (y : ℝ) :
    (Shape x j ha hb).W y ≤ peak a b := by
  rw [value,peak]
  linarith only [min_le_left (tilt x j*y-a) (-tilt x j*y+b),
    min_le_right (tilt x j*y-a) (-tilt x j*y+b)]

lemma window_later {D t : ℝ} (ha : 0 < a) (hb : 0 < b) (_hx : 0 < x)
    (ht : 0 ≤ t) (le : t ≤ peak a b)
    (above : a ≤ D) (valid : tilt x j*D < a+t) :
    ((Shape x j ha hb).lower t).Window D (9*b) b := by
  have dp := ha.trans_le above
  unfold peak at le
  have small := mul_le_mul_of_nonneg_right (tilt_low j x) dp.le
  have large := mul_le_mul_of_nonneg_right (tilt_low j x) hb.le
  refine ⟨dp,by linarith only [valid,small,hb,le,ht],?_,?_,?_,?_⟩
  · rw [Tent.f_lower,max_eq_left ht]
    simp only [Shape,Tent.f_straight,Line.mk_apply]
    linarith only [valid]
  · rw [Tent.f_lower,Tent.g_lower]
    simp only [Shape,Tent.f_straight,Tent.g_straight,Line.mk_apply]
    linarith only [valid,le]
  · rw [Tent.g_lower,max_eq_left ht]
    simp only [Shape,Tent.g_straight,Line.mk_apply]
    linarith only [large,hb,ht]
  · intro y
    rw [Tent.W_lower,max_eq_left ht]
    have e := shape_le ha hb x j y
    unfold peak at e
    linarith only [e,ha,hb,ht]

variable [Finite L] [Nonempty L] [Sensors.Law]

theorem layers (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (j : ℕ)
    (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i)
    (old : S.Charged V (H.global i) U) (hU : 0 ≤ U) (hh : 0 ≤ h)
    (hr : 1 ≤ R) (width : ∀ j l, WidthLE (z j l) h)
    (gain : ∀ l, Gain.Gains S V (z l) (Shape x j ha hb) a (9*b) (h+R)) :
    PrimeOrb.Mesh.Local (level S (pack z x j ha hb) V H i) a (peak a b) U
      (4*exp (-(R-1))*n*tilt x j) := by
  intro t v ht le top
  have lo : 0 < tilt x j := by linarith only [tilt_low j x]
  have hi : tilt x j < 1 := by linarith only [tilt_high j hx]
  have move := sub_nonneg.mpr le
  let B := pack z x j ha hb
  let G := 4*exp (-(R-1))*(n:ℝ)
  have sp : 0 ≤ G := by unfold G; positivity
  have crop (D : ℝ) (hd : a ≤ D) (good : tilt x j*D < a+t) :
      level S B V H i t - level S B V H i v ≤ (v-t)*U + (v-t)*G/D := by
    have p := Level.moving (T := B) (d:=fun _ => D) (a := fun _ => a) (u := fun _ => 9*b)
      heat hPF old hU hh hr hb width gain ht le (fun _ => hd)
      (fun _ => window_later ha hb hx ht (le.trans top) hd good)
    have sum : ∑ _ : B.I, 1/D = (n:ℝ) * (1/D) := by
      change ∑ _ : Fin n, 1/D = _
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [sum] at p
    refine p.trans_eq ?_
    unfold G
    ring
  refine (PrimeOrb.Mesh.approach ha lo hi ht (mul_nonneg move sp) crop).trans_eq ?_
  unfold G
  ring

theorem one_batch (ha : 0 < a) (hb : 0 < b) (le : a ≤ b) (hx : 0 < x) (j : ℕ)
    (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i)
    (old : S.Charged V (H.global i) U) (hU : 0 ≤ U) (hh : 0 ≤ h)
    (hr : 1 ≤ R) (width : ∀ j l, WidthLE (z j l) h)
    (gain : ∀ l, Gain.Gains S V (z l) (Shape x j ha hb) a (9*b) (h+R)) :
    (S ++ pack z x j ha hb).bar V (H.global i) ≤ S.bar V (H.global i) +
      peak a b * U + (4*exp (-(R-1))*n*tilt x j) * log ((a+peak a b)/a) := by
  have pos : 0 ≤ peak a b := div_nonneg (sub_nonneg.mpr le) (by norm_num)
  have zpos : 0 < tilt x j := by linarith only [tilt_low j x]
  let B := pack z x j ha hb
  have endpt : level S B V H i (peak a b) ≤ S.bar V (H.global i) := by
    apply S.bar_append_le
    intro l y
    change ((Shape x j ha hb).lower (peak a b)).W y ≤ 0
    rw [Tent.W_lower,max_eq_left pos]
    exact sub_nonpos.mpr (shape_le ha hb x j y)
  have est := PrimeOrb.Mesh.bound ha pos (by positivity)
    (layers ha hb hx j heat hPF old hU hh hr width gain)
  have zero : level S B V H i 0 = (S ++ B).bar V (H.global i) := by
    simp only [level,Sensors.lower_zero]
  unfold B at endpt zero
  rw [zero] at est
  linarith only [est,endpt]

#print axioms window_later
#print axioms layers
#print axioms one_batch
end OrbArithmetic.Rungs
