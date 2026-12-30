import OrbSharp
import AxisLayerDensity
import AxisInterior

/-!
## Recovering the core lower bound by feeding a recurring interval to the receiver

We use the local AxisGrowth.gather, AxisControl accounting and the
AxisCofinal revisit argument from RootedComparison. Only the identity
asymptotic over K and the total over the rationals enter. The price
contradiction is through the actual 35-coordinate sketch.
-/
namespace OrbArithmetic
open Filter Topology Real NumberField
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction DigitSum
open FieldTarget FieldTarget.WordTrial FieldTarget.AxisGrowth
open private height_error tlog from OrbitSchedule
open private tolerance from AxisInterior
open scoped Classical
set_option linter.concreteInstances false

variable {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {Q : DigitPrime K} {sa : ScaleParams} {H : ColdPrice A} {i : K →+* A}
  {J : ColdPrice (ZMod Q.q)}

/-- The full band estimate used to continue an installed pool. -/
theorem identity_density (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    Density (Module.finrank ℚ K) (primeWeight (1 : Gal(K/ℚ))) := by
  obtain ⟨r,hr⟩ := AxisLayer.identity K
  exact fun B _ hc => OrbitFrob.band_lower Module.finrank_pos hr B hc

/-- Loss accounting for any d readings with one measured total. -/
theorem recover_component {G : Type} [Fintype G] {d : ℕ}
    (hc : Fintype.card G = d) (hd : 0 < d)
    {v : G → ℝ} {a ε gap err : ℝ} (he : (d:ℝ) * ε ≤ err - gap)
    (total : a - gap - ε ≤ ∑ g, v g) (hi : ∀ g, v g ≤ a / d + ε) (g : G) :
    a / d - err ≤ v g := by
  have h := Finset.single_le_sum
    (f := fun i => a / d + ε - v i)
    (fun i (_ : i ∈ Finset.univ) => sub_nonneg.mpr (hi i)) (Finset.mem_univ g)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,mul_add,
    mul_div_cancel₀ _ (by exact_mod_cast hd.ne')] at h
  linarith only [h,he,total]


/-- At most two kinds of price are used, the global one and the digit-prime one. -/
theorem supply_blocked [Mask.Law] [Sensors.Law] [Gain.Law] (tr : Transfer.Theorem)
    (ident : Density (Module.finrank ℚ K) (primeWeight (1 : Gal(K/ℚ))))
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (dig : HasDigitCircuits Q sa (H.restrict i) J) :
    ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ Supply (Q := Q) s g C 0 1 := by
  obtain ⟨C, lower⟩ := expensive_sketch dig
  obtain ⟨A₀⟩ := Sketch.existsReader
  refine ⟨C,?_⟩
  filter_upwards [lower 9,assemble tr Q sa C 0 0 (δ := 1)] with s hs hu
  obtain ⟨E,_,_,ι,_,n,_,V,lows,y,adm,_,large⟩ := hs
  intro g supply
  obtain ⟨w⟩ := hu g supply ident H i hPF adm
  have paid := w.query hred (fun j l => Sketch.sketch A₀ (tuple Q s.m y l) j)
    (sketch_factors Q y A₀)
  have clash := (large A₀).trans paid
  simp only [pow_zero,div_one,zero_add,pow_one] at clash
  linarith only [clash, exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg s.m : (0:ℝ) ≤ _))]

/-- A single recurring direction buys a long final band directly. -/
theorem recurring_supply (s : Scale Q.q sa) (g : Gal(K/ℚ)) {C : ℕ}
    (hl : 1 ≤ log s.m) (hm : 9 ≤ (s.m:ℝ))
    (h : Recurs s (primeWeight g⁻¹) (Module.finrank ℚ K) C (6*log s.m)) :
    Supply (Q := Q) s g C 0 1 := by
  intro cost hstep
  obtain ⟨hist,Z,hZ,hn,hfee⟩ := gather hstep (by linarith : 2 ≤ 6*log s.m) h 0 (s.m^2)
  obtain ⟨B,len,back⟩ := last_band hZ
  rw [hn,Nat.cast_pow] at len
  refine ⟨hist,B,len,back,hfee.trans (add_le_add_right ?_ _)⟩
  rw [Nat.cast_pow]
  have hp : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have he := OrbitSchedule.tail_charge 1 hp
  norm_num at he
  rw [he,div_le_iff₀ hp,one_mul]
  exact hm

def Repeated (s : Scale Q.q sa) (g : Gal(K/ℚ)) (ε : ℝ) : Prop :=
  ∃ᶠ z in atBot, ∀ x ∈ (Batch.mk .first z).window (radius sa),
    log Q.q / Module.finrank ℚ K + ε ≤ s.core.weight x (primeWeight g)

/-- Exclude late recurrences at every fixed positive tolerance.
The character in 'Repeated' is the actual Frobenius. -/
theorem prevent (Q : DigitPrime K) (sa : ScaleParams) {C : ℕ}
    (block : ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ Supply (Q := Q) s g C 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ Repeated (Q := Q) s g ε := by
  have hprice : ∀ᶠ m : ℝ in atTop, 7 * log m ≤ ε * m := by
    filter_upwards [eventually_ge_atTop 0,
      (isLittleO_log_id_atTop.const_mul_left (7:ℝ)).bound hε] with m hm hx
    simpa [Real.norm_eq_abs,abs_of_nonneg hm] using (le_abs_self _).trans hx
  filter_upwards [block,tlog.eventually (eventually_ge_atTop 1),
    tlog.eventually (height_error C one_pos), Scale.tendsto_m_real.eventually hprice,
    Scale.tendsto_m_real.eventually (eventually_ge_atTop 9)] with s stop hl he hp hm
  intro g h
  refine stop g⁻¹ (recurring_supply s _ hl hm ?_)
  rw [inv_inv]
  have hm0 : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  exact h.mono fun z hz x hmem => by
    unfold height
    linarith only [he,hp,mul_le_mul_of_nonneg_left (hz x hmem) hm0.le]

#print axioms supply_blocked
#print axioms prevent
end OrbArithmetic
