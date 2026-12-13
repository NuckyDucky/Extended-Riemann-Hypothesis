import AxisRecurring
import AxisRoute
import AxisInterior
import AxisLayerDensity

/-!
# Recovering the individual lower bounds from a single aggregate

The recurrent-window obstruction applies to a thickening of the
original core. This bounds each of the d components from above.
The total mass, read over the rationals, therefore bounds every
component from below to the precision used in the regular schedule.
Only the identity direction needs a full band asymptotic as input.
-/
namespace FieldTarget.AxisControl
open Filter Real Topology NumberField
open AxisBarrier AxisGrowth
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {q : ℕ} {P : ScaleParams}

/-- The full band estimate used to continue an installed pool. -/
theorem split (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    Density (Module.finrank ℚ K) (primeWeight (1 : Gal(K/ℚ))) := by
  obtain ⟨r,hr⟩ := AxisLayer.identity K
  exact fun B _ hc => OrbitFrob.band_lower Module.finrank_pos hr B hc

/-- A persistent excess on a fixed core reappears on all shifts of a new
window. Its centers may form an arbitrarily sparse set. -/
theorem upper (hq : 1 < q) (h : Barrier K q) (s : Scale q P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ g : Gal(K/ℚ),
      s.core.weight x (primeWeight g) < log q / Module.finrank ℚ K + ε := by
  obtain ⟨P',often⟩ := AxisInterior.revisit hq s
  obtain ⟨C,A,hl⟩ := h P'
  obtain ⟨t,hsub,lock,stop⟩ := (often.and_eventually
    (hl.and (prevent C A (show 0 < Module.finrank ℚ K from Module.finrank_pos) hε))).exists
  refine eventually_all.mpr fun g => ?_
  have no := stop (lock g) (primeWeight_nonneg g) (split K)
  rw [Repeated,not_frequently] at no
  filter_upwards [self_mem_nhdsWithin,tendsto_log_nhdsGT_zero.eventually no] with x hx hno
  by_contra! he
  apply hno
  intro y hy
  obtain ⟨hy',hxy⟩ := Batch.mem_window.mp hy
  exact he.trans (Finset.sum_le_sum_of_subset_of_nonneg (hsub x y hx hy' hxy)
    fun p _ _ => primeWeight_nonneg g p)

/-- Loss accounting for any d readings with one measured total. -/
theorem recover {G : Type} [Fintype G] {d : ℕ}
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

/-- On any fixed regular scale the core pays all but one unit of the
height baseline for every direction simultaneously. -/
theorem lower (hq : 1 < q) (h : Barrier K q) (s : Scale q P) (g : Gal(K/ℚ)) :
    Base s (Module.finrank ℚ K) (primeWeight g) := by
  let d := Module.finrank ℚ K
  let δ := 1 / (s.m:ℝ)^3
  let ε := (1 / (s.m:ℝ) - δ) / d
  have hd : 0 < d := Module.finrank_pos
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm : 1 < (s.m : ℝ) := one_lt_two.trans_le (by exact_mod_cast s.m_ge)
  have hε : 0 < ε := div_pos (sub_pos.mpr
    (one_div_lt_one_div_of_lt (one_pos.trans hm) (lt_self_pow₀ hm (by decide)))) hd'
  have hc : Fintype.card Gal(K/ℚ) = d := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  have mass := AxisLayer.band K s.core
    (show log q - δ - ε < s.core.logLength from
      (sub_lt_self _ hε).trans_le s.regL.core_length)
  unfold Base
  filter_upwards [upper hq h s hε,mass] with x hx ht
  have hv : (d:ℝ) * ε ≤ 1 / (s.m:ℝ) - δ := (mul_div_cancel₀ _ hd'.ne').le
  exact recover hc hd hv ht (fun i => (hx i).le) g

theorem raw (hq : 1 < q) (h : Barrier K q) (P : ScaleParams) : OrbitCap.Raw K q P := by
  obtain ⟨C,A,hl⟩ := h P
  apply (OrbitCap.raw_iff K q P).mpr
  filter_upwards [hl,prevent_regular C A (show 0 < Module.finrank ℚ K from Module.finrank_pos)]
    with s lock stop g
  exact stop (lock g⁻¹) (lower hq h s g⁻¹) (split K)

theorem control (price : EmbeddingPrice) : PrimePairs.AxisRoute.Control := by
  intro K _ _ _
  obtain ⟨q,hq,h⟩ := supply price K (AxisLayer.auxPrime K)
  exact ⟨q,hq,raw hq.one_lt h⟩

end FieldTarget.AxisControl

#print axioms FieldTarget.AxisControl.split
#print axioms FieldTarget.AxisControl.upper
#print axioms FieldTarget.AxisControl.recover
#print axioms FieldTarget.AxisControl.lower
#print axioms FieldTarget.AxisControl.raw
#print axioms FieldTarget.AxisControl.control
