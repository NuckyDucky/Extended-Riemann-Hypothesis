import PulseDepth

/-!
## Nested high reports from the actual carry prices

The outer price pair, digit thresholds, and strictly positive lower gain
are fixed. Once a late scale, any sufficiently many lanes and any fitting
measurement depth are given, the sample precedes all readouts.
-/
noncomputable section
namespace OrbArithmetic
open Filter Real NumberField FieldTarget FieldTarget.PrimePairs
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1050000
open OrbArithmetic.Points
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
open OrbArithmetic.Sectors (tops high)
open PrimeOrb.Charge (first fits)
open PrimeOrb.Pulse (copies)

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}

namespace Channel
variable {s : Scale Q.q sa} {A : Type} [Field A] {H : ColdPrice A}
  {i : K →+* A} {J : ColdPrice (ZMod Q.q)} {L T : ℝ}
  {C k l m n : ℕ}

/-- Gain above the requested level for every deeper readout, even beyond
the guaranteed full range. Deficiencies on all shorter prefixes share
one budget. -/
def Nested (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C n k l : ℕ) (L T : ℝ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
    Universal Q s G J C k L V a y ∧
    (∀ j, l ≤ j → T ≤ jointGain G J V a n (tops Q s.m j y)) ∧
    (∀ j, j ≤ k → Function.Surjective (tops Q s.m j y) ∧
      ∀ (X : Type) (f : Word Q n j → X), jointGain G J V a n (f ∘ tops Q s.m j y) ∈
        Set.Icc (price f n - L) (price f n)) ∧
    (∀ t : ℕ → ℕ, Monotone t → ∀ r : ℕ, t r ≤ k →
      let D := deficitAt G J V a y s.m
      (∑ b ∈ Finset.range r, (D (t (b+1)) - D (t b))) ∈ Set.Icc 0 L)

theorem from_labels [NeZero n] (red : IsReduction (H.global i) Q.res J)
    (h : Labels Q s (H.restrict i) J C k n L (id : Word Q n k → _))
    (hk : l ≤ k) (ht : T ≤ l * log Q.q / 100 - L) :
    Nested Q s (H.restrict i) J C n k l L T := by
  obtain ⟨E,_,_,ι,_,V,a,y,ans,adm,small,hval,onto,lo⟩ := h
  have eq : tops Q s.m k y = ans := funext fun e => funext fun j => hval j e
  subst ans
  have u : Universal Q s (H.restrict i) J C k L V a y := ⟨adm,small,onto,lo⟩
  refine ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,u,?_,?_,?_⟩
  · intro j hj
    have h₀ := u.every l
    rw [min_eq_left hk] at h₀
    exact ht.trans (h₀.trans (Half.more hj))
  · intro j hj
    exact ⟨(u.prefix_all hj).1,fun _ f => u.prefix_range red hj f⟩
  · exact fun _ ht r hr => u.total red ht r hr

theorem Nested.test [NeZero n] [IsAlgClosed A] (pf : H.ProductFormulaAt i)
    (red : IsReduction (H.global i) Q.res J)
    (z : Nested Q s (H.restrict i) J C n k l L T) (j : ℕ) (hj : l ≤ j) :
    Horizon.PriceTest Q s C (Thin.overhead Q k) T := by
  obtain ⟨E,_,_,ι,_,V,a,y,u,highGain,_,_⟩ := z
  refine ⟨A,inferInstance,inferInstance,H,i,J,pf,red,E,inferInstance,inferInstance,
    ι,inferInstance,n,inferInstance,V,a,y,u.adm,?_,_,tops Q s.m j y,
    fun _ _ e => funext fun r => congrArg (high Q s.m j) (e r),highGain j hj⟩
  simpa only [Radix.limit_eq] using u.small

def PulseFamily (Q : DigitPrime K) (sa : ScaleParams) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C l m : ℕ) (D : Scale Q.q sa → ℝ) (T : ℝ) : Prop :=
  ∀ᶠ s in Scale.large Q.q sa, Thin.overhead Q m ≤ (C:ℝ) * √(log s.m) ∧
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ k : ℕ, l ≤ k →
      Thin.overhead Q k ≤ (C:ℝ) * √(log s.m) →
        Nested Q s G J C n k l (D s) T

theorem Allows.family (red : IsReduction (H.global i) Q.res J)
    {e : Scale Q.q sa → ℝ} (he₀ : Tendsto e (Scale.large Q.q sa) (𝓝 0))
    (h : Allows Q sa (H.restrict i) J C (fun s => L + e s))
    (ht : T < l * log Q.q / 100 - L) (m : ℕ) :
    PulseFamily Q sa (H.restrict i) J (C+1) l m (fun s => L + e s) T := by
  have big : Tendsto (fun s : Scale Q.q sa => ((C+1:ℕ):ℝ) * √(log s.m))
      (Scale.large Q.q sa) atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp Scale.tendsto_m_real)).const_mul_atTop
      (by positivity)
  have he := he₀.eventually (gt_mem_nhds (sub_pos.mpr ht))
  filter_upwards [h,Spectrum.room_eventually Q sa (C+1),he,
    big.eventually (eventually_ge_atTop (Thin.overhead Q m))] with s late room err fit
  refine ⟨fit,?_⟩
  filter_upwards [late] with n hn
  have : NeZero n := ⟨hn.1.ne'⟩
  refine ⟨hn.1,fun k hk wk => from_labels red
    (hn.2 (C+1) (Nat.le_succ _) k (wk.trans room) wk _ id) hk ?_⟩
  linarith only [err]

variable [IsAlgClosed A]

theorem PulseFamily.test (pf : H.ProductFormulaAt i) (red : IsReduction (H.global i) Q.res J)
    {D : Scale Q.q sa → ℝ} (h : PulseFamily Q sa (H.restrict i) J C l m D T) (le : l ≤ m) :
    ∀ᶠ s in Scale.large Q.q sa, Horizon.PriceTest Q s C (Thin.overhead Q l) T := by
  filter_upwards [h] with s z
  obtain ⟨n,pos,samples⟩ := z.2.exists
  have : NeZero n := ⟨pos.ne'⟩
  have fit : Thin.overhead Q l ≤ Thin.overhead Q m :=
    add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) Q.c_pos.le) le_rfl
  exact Nested.test pf red (samples l le_rfl (fit.trans z.1)) m le

#print axioms from_labels
#print axioms Nested.test
#print axioms Allows.family
#print axioms PulseFamily.test
end Channel

namespace ByChain

/-- One choice of prices. Readings through the original depth and beyond
can all be taken from the shortest fitting sample. For a full range of
answers through the original depth choose k = first Q.q M. -/
theorem receiver (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ (H : ColdPrice (AlgebraicClosure ℚ)) (i : K →+* AlgebraicClosure ℚ)
      (J : ColdPrice (ZMod Q.q)), H.ProductFormulaAt i ∧ IsReduction (H.global i) Q.res J ∧
    ∃ (C I I' : ℕ) (M V L T : ℝ), 0 < T ∧
      first Q.q L + 200 * copies Q.q ≤ first Q.q V ∧
      first Q.q V + 700 + ⌊16000479999 / log Q.q⌋₊ ≤ first Q.q M ∧
      Channel.PulseFamily Q sa (H.restrict i) J C (first Q.q L) (first Q.q M)
        (fun s => L + Channel.remainder Q I I' s) T := by
  obtain ⟨H,i,J,pf,red⟩ := price_pair Q
  have hb : 1 ≤ (Q.q:ℝ) := by exact_mod_cast Q.q_one_lt.le
  have good := PrimeOrb.Envelope.good hb Q.c_pos
  obtain ⟨C,I,I',M,V,L,_,_,a,b,_,_,h⟩ := Channel.actual_loss Q hq sa (H.restrict i) J good
  have pos := (fits Q.q_one_lt L (first Q.q L)).mp le_rfl
  exact ⟨H,i,J,pf,red,C+1,I,I',M,V,L,_,half_pos pos,b,a,
    Channel.Allows.family red (Channel.transient Q sa I I') h (half_lt_self pos) _⟩

variable [IsGalois ℚ K]

theorem no_excess (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨H,i,J,pf,red,C,I,I',M,V,L,T,pos,a,b,h⟩ := receiver Q hq sa
  exact PriceBridge.clash pos (Channel.PulseFamily.test pf red h (by omega))

theorem control : AxisSparse.Control := PriceBridge.to_control no_excess

theorem field (F : Type) [Field F] [NumberField F] :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH F :=
  FieldTarget.Recovery.strip control F

theorem statement : _root_.ExtendedRiemannHypothesis.Statement :=
  FieldTarget.Recovery.conclusion (FieldTarget.Recovery.line control)

#print axioms receiver
#print axioms no_excess
#print axioms control
#print axioms field
#print axioms statement
end ByChain
end OrbArithmetic
