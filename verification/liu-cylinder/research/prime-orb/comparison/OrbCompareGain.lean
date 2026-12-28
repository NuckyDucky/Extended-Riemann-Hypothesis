import OrbEquation
import BridgeFirst

/-!
# The same inequality, with a variable floor

Depth zero of Horizon.test supplies a deterministic observation on the
very tuple in the original gain. Its price is a lower bound. The upper
bound uses the tuple itself. The proof retains the order of choices of
complexity, threshold and scale in OpenAI math, Comparison/Gain, revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
-/
noncomputable section
namespace PrimeOrb.Compare
open Filter Real NumberField FieldTarget OrbArithmetic
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1250000
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {P : ScaleParams}
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {C : ℕ} {E T : ℝ}
open OrbArithmetic.Windows
open OrbArithmetic.Cylinders (A277)
attribute [local instance] Cylinders.p277

theorem horizon (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ C : ℕ, ∀ T : ℝ, ∀ᶠ z in Varying.horizon Q.q,
      AtGain Q z.2 G J C T := by
  obtain ⟨C,h⟩ := Horizon.test Q hq G J
  refine ⟨C,fun T => ?_⟩
  obtain ⟨b,_,late⟩ := h 0 T
  filter_upwards [late] with z trials
  obtain ⟨n,hn,L,_,_,ι,_,V,a,y,adm,_,_,expensive⟩ := trials.exists
  have : NeZero n := ⟨hn.ne'⟩
  let k := 3^(0+1)*b
  let p := Thin.fixed k 0 le_rfl
  let e := Signed.pack 0 k
  let t : Single.Picks 0 k n := fun _ _ _ => Single.base 0
  refine ⟨L,inferInstance,inferInstance,ι,inferInstance,n,inferInstance,V,a,y,adm,?_⟩
  exact (expensive A277 e t).trans (coarsen
    (Single.first A277 e t ∘ Radix.tuple p k Q z.2.m y)
    (fun _ _ h => congrArg (Single.first A277 e t)
      (funext fun j => congrArg (Radix.decode p k Q z.2.m) (h j))))

/-- C is independent even of the scale parameters. -/
theorem simultaneous (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ C : ℕ, ∀ T : ℝ, ∀ sa : ScaleParams, ∀ᶠ s in Scale.large Q.q sa,
      AtGain Q s G J C T := by
  obtain ⟨C,h⟩ := horizon Q hq G J
  refine ⟨C,fun T sa => ?_⟩
  obtain ⟨B,D,cut⟩ := Varying.cutoff (h T)
  have ev := ((isLittleO_pow_log_id_atTop (n := D)).const_mul_left
    ((sa.J:ℝ)^D)).bound one_pos
  filter_upwards [Scale.tendsto_b.eventually (eventually_ge_atTop B),
    Scale.tendsto_b_real.eventually ev] with s hb hd
  apply cut s hb
  rw [s.m_eq,Nat.cast_pow,log_pow,mul_pow]
  simpa [Real.norm_eq_abs] using (le_abs_self _).trans hd

theorem lower : GainLowerBound := by
  intro K _ _ Q hq P G J
  obtain ⟨C,h⟩ := simultaneous Q hq G J
  exact ⟨C,fun T => h T P⟩

theorem six (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ C : ℕ, ∀ P : ScaleParams, ∀ᶠ s in Scale.large Q.q P, AtGain Q s G J C 6 := by
  obtain ⟨C,h⟩ := simultaneous Q hq G J
  exact ⟨C,h 6⟩

section
variable [IsGalois ℚ K]

/-- No prices are chosen here. The bound holds simultaneously for every
compatible pair, every direction and every admissible full tuple. -/
theorem upper (Q : DigitPrime K) (P : ScaleParams) (C : ℕ)
    {α : ℝ} (ha : 0 < α) (cap : α < P.c^2 / Module.finrank ℚ K) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), s.Excess g →
      ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A),
        H.ProductFormulaAt i →
        ∀ (J : ColdPrice (ZMod Q.q)), IsReduction (H.global i) Q.res J →
        ∀ {L : Type} [Finite L] [Nonempty L] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
          {V : View Plane L} {a : ι → Low Q L} {y : Fin n → L → 𝓞 K},
          Admissible Q s C V a y → gain (H.restrict i) J V a y ≤ (s.m : ℝ)^(-α) := by
  filter_upwards [Points.analytic_joint Q P C ha cap] with s ub
  intro g he A _ _ H i hp J hr L _ _ ι _ n _ V a y adm
  exact ub g he H i hp adm J hr (fun l j => y j l) (fun _ _ h => funext h)

/-- The required floor can itself go to zero. No base cutoff is needed
on the arithmetic side. Both prices may be chosen after seeing the scale. -/
theorem fading {β : ℝ} (hb : 0 ≤ β) (limit : β < P.c^2 / Module.finrank ℚ K)
    (h : ∀ᶠ s in Scale.large Q.q P,
      ∃ (A : Type) (_ : Field A) (_ : IsAlgClosed A) (H : ColdPrice A) (i : K →+* A)
        (J : ColdPrice (ZMod Q.q)), H.ProductFormulaAt i ∧ IsReduction (H.global i) Q.res J ∧
          AtGain Q s (H.restrict i) J C ((s.m:ℝ)^(-β))) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨α,ba,cap⟩ := exists_between limit
  have m : Tendsto (fun s : Scale Q.q P => (s.m : ℝ)) (Scale.large Q.q P) atTop :=
    Scale.tendsto_m_real
  filter_upwards [h,upper Q P C (hb.trans_lt ba) cap,
    m.eventually (eventually_gt_atTop (1:ℝ))] with s low ub hm
  obtain ⟨A,_,_,H,i,J,hp,hr,L,_,_,ι,_,n,_,V,a,y,adm,bot⟩ := low
  intro g he
  exact (Real.rpow_lt_rpow_of_exponent_lt hm (neg_lt_neg ba)).not_ge
    (bot.trans (ub g he H i hp J hr adm))

theorem diminishing_test {β : ℝ} (hb : 0 ≤ β) (limit : β < P.c^2 / Module.finrank ℚ K)
    (h : ∀ᶠ s in Scale.large Q.q P,
      Horizon.PriceTest Q s C (C * √(log s.m)) ((s.m:ℝ)^(-β))) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), ¬ s.Excess g :=
  fading (C := C) hb limit (h.mono fun _ hs => (compatible ..).mp hs)

theorem exclude (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams)
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (hp : H.ProductFormulaAt i) (J : ColdPrice (ZMod Q.q))
    (hr : IsReduction (H.global i) Q.res J) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨C,h⟩ := simultaneous Q hq (H.restrict i) J
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hc := P.c_pos
  apply fading (C := C) (β := 0) le_rfl (by positivity)
  filter_upwards [h 1 P] with s low
  exact ⟨A,inferInstance,inferInstance,H,i,J,hp,hr,by simpa using low⟩
end

/-- A sufficient input is the original pair type, with its proof removed. -/
theorem from_pair (supply : type_of% (@_root_.OrbArithmetic.price_pair)) :
    _root_.ExtendedRiemannHypothesis.Statement := by
  apply FieldTarget.Recovery.conclusion
  apply FieldTarget.Recovery.line
  apply PriceBridge.to_control
  intro K _ _ _ Q hq P
  obtain ⟨H,i,J,hp,hr⟩ := supply Q
  exact exclude Q hq P H i hp J hr

#print axioms horizon
#print axioms simultaneous
#print axioms lower
#print axioms six
#print axioms upper
#print axioms fading
#print axioms diminishing_test
#print axioms exclude
#print axioms from_pair
end PrimeOrb.Compare
end
