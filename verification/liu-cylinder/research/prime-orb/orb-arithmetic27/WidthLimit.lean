import WidthCombined

/-! ## The full length in the joint bound by passing to the limit -/
noncomputable section
namespace OrbArithmetic.Width.Intervals
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical
open OrbArithmetic.Points OrbArithmetic.Layers
open Activation.Extraction Activation.LowSensors
open OAI.NumberTheory.Transcendence.Tensor



namespace Family

variable {I : Type} {R : Family I}
  {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {φ : K →+* A} {V : View Plane L} {S : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {g : Gal(K/ℚ)} {C E : ℝ} {r : I → ℝ}

variable [Fintype I] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams} {s' : Scale Q.q sa}
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

theorem reserve (pay : Trim.total R r ≤ 1) (i : I) : 1 ≤ r i := by
  by_contra! bad
  have h : 1 < exp (R.w i + 1 - r i) := one_lt_exp_iff.mpr (by linarith only [bad,R.pos i])
  have sum := Finset.single_le_sum (f := fun j => exp (R.w j + 1 - r j))
    (fun j _ => (exp_pos _).le) (Finset.mem_univ i)
  unfold Trim.total at pay
  linarith only [pay,sum,h]

omit [IsGalois ℚ K] in
theorem start (hot : R.Hot s' (Module.finrank ℚ K) (g⁻¹) E r)
    (hr : ∀ i, 1 ≤ r i) {x : ℝ} (hx : x < ∑ i, R.w i) :
    Start (Q := Q) s' g E (deficit (Module.finrank ℚ K) E x)
      (1/(s'.b:ℝ)^39 + Trim.total R r) := by
  obtain ⟨T,le⟩ := R.inner hx
  intro A _ _ H φ hPF L _ _ n _ V S z b hh hz ch el eq
  refine ⟨_,_,fun _ _ h => h.inl _,T.backs S z,fun _ h => T.deep hot h,?_,
    T.cost Gain.thermal hPF hr hot hh hz ch el eq⟩
  exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right le (Nat.cast_nonneg _)) E)
    le_rfl

lemma continuous_cost (d : ℕ) {a : ℝ} (ha : 0 ≤ a) : ContinuousAt (Width.cost d) a := by
  unfold Width.cost
  fun_prop (disch := linarith)

theorem joint {C j : ℕ} (ok : Ready Q (C+j) s') (he : 0 ≤ E)
    (hot : R.Hot s' (Module.finrank ℚ K) (g⁻¹) E r) (hr : ∀ i, 1 ≤ r i)
    (hPF : H.ProductFormulaAt φ) [Nonempty L] [Finite L] [NeZero n]
    {ι : Type} [Fintype ι] {a : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    (adm : Admissible Q s' C V a y)
    (narrow : ∀ j l, WidthLE (y j l) (s'.m * Q.c + E))
    {J : ColdPrice (ZMod Q.q)} (hred : IsReduction (H.global φ) Q.res J)
    {β : Type} (f : L → β) (hf : ∀ l l', (∀ j, y j l = y j l') → f l = f l') :
    jointGain (H.restrict φ) J V a n f ≤
      1/(s'.m:ℝ)^j + (1/(s'.b:ℝ)^39 + Trim.total R r) +
        Width.cost (Module.finrank ℚ K) (deficit (Module.finrank ℚ K) E (∑ i, R.w i)) + 1/2 := by
  let d := Module.finrank ℚ K
  let u := 1/(s'.m:ℝ)^j + (1/(s'.b:ℝ)^39 + Trim.total R r)
  let len := ∑ i, R.w i
  have cont : ContinuousAt (fun x => u + Width.cost d (deficit d E x) + 1/2) len := by
    have hi : ContinuousAt (deficit d E) len := by
      have hd : 0 < (d:ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
      unfold deficit
      fun_prop (disch := positivity)
    have ho := (continuous_cost d (a := deficit d E len) (le_max_right ..)).comp hi
    exact (continuousAt_const.add ho).add continuousAt_const
  apply ge_of_tendsto (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio len)))
  filter_upwards [show ∀ᶠ x in 𝓝[<] len, x < len from self_mem_nhdsWithin] with x hx
  exact Width.joint ok g he (start hot hr hx) hPF adm narrow hred f hf

end Family

#print axioms Family.reserve
#print axioms Family.start
#print axioms Family.continuous_cost
#print axioms Family.joint
end OrbArithmetic.Width.Intervals
