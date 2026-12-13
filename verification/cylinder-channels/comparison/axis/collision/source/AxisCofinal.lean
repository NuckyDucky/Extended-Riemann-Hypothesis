import AxisCollision
import AxisControl

/-!
# Control along cofinal powers

The winning sequence may depend on the scale parameters. Every regular scale
above a winning base may have its own choice of embedding, prices and array.
Recovery on a fixed core uses a separate sequence of successful tests.
The proof adapts AxisInterior, AxisControl and AxisCollision. The Scale and
schedule interfaces are from OpenAI math, Primes/Scale, Activation/High/Schedule,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.AxisCofinal
open Filter Real Topology NumberField
open AxisBarrier AxisGrowth
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
open scoped Classical
open private tolerance from AxisInterior

variable {q : ℕ} {P : ScaleParams}

/-- An eventual fact on scales holds on every fibre of every late power. -/
theorem fibres (hq : 1 < q) {R : Scale q P → Prop}
    (h : ∀ᶠ s in Scale.large q P, R s) :
    ∀ᶠ k : ℕ in atTop, ∀ s : Scale q P, s.b = q ^ k → R s := by
  rw [Scale.large,eventually_comap] at h
  exact (tendsto_pow_atTop_atTop_of_one_lt hq).eventually h

/-- The same fundamental band admits a suitable thickening at every late
power, so even an arbitrarily sparse sequence of successful tests suffices. -/
theorem revisit (hq : 1 < q) (s : Scale q P) :
    ∃ P' : ScaleParams, ∀ᶠ k : ℕ in atTop,
      ∃ t : Scale q P', t.b = q^k ∧ ∀ (x y : ℝ),
        0 < x → 0 < y → |log y - log x| ≤ (radius P').outer →
        s.core.primes x ⊆ t.core.primes y := by
  obtain ⟨r,hr,ht⟩ := tolerance s
  let c := min r (1/1000)
  have hc : 0 < c := by unfold c; positivity
  have hu : c ≤ 1/1000 := min_le_right ..
  let P' : ScaleParams := ⟨100000,by decide,c,hc⟩
  have hp : c^2*(100000:ℝ) < 2 := by nlinarith only [hc,hu]
  have hs : (radius P').outer < r :=
    (min_le_right (1/4:ℝ) (c/4)).trans_lt (by linarith only [hr,show c ≤ r from min_le_left ..])
  have hJ : 0 < P'.J := (by decide : 0 < (100000:ℕ))
  have hh := OrbitCapacity.eventual P'.c_pos (show c < 1 by linarith only [hu])
    (by simpa only [P',Nat.cast_ofNat] using hp : P'.c^2 * (P'.J:ℝ) < 2) hJ
  have hrestore := (tendsto_pow_atTop hJ.ne').eventually (AxisInterior.restore s)
  refine ⟨P',?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hq).eventually
    ((eventually_ge_atTop s.b).and (hh.and hrestore))] with k h
  obtain ⟨hb,⟨H,hH⟩,hcore⟩ := h
  obtain ⟨C,hC,hkeep⟩ := hcore _ hb
  let t : Scale q P' := ⟨q^k,(q^k)^P'.J,k*P'.J,s.b_ge.trans hb,rfl,
    (pow_mul ..).symm,s.L,C,H,hC,hH⟩
  refine ⟨t,rfl,fun x y hx hy hxy p hm => ?_⟩
  exact C.mem_primes.mpr (hkeep _ (s.core.mem_primes.mp hm) _
    (ht x y hx hy (hxy.trans_lt hs) p hm))

/-- Every scale on a winning fibre is locked in every direction. -/
def Locks (K : Type) [Field K] [NumberField K] (q : ℕ) : Prop :=
  ∀ P : ScaleParams, ∃ C A : ℝ, ∃ᶠ k : ℕ in atTop,
    ∀ s : Scale q P, s.b = q ^ k → ∀ g : Gal(K/ℚ),
      Locked s (primeWeight g) (primeWeight (1 : Gal(K/ℚ)))
        (Module.finrank ℚ K) C A

section
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem upper (hq : 1 < q) (h : Locks K q) (s : Scale q P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ g : Gal(K/ℚ),
      s.core.weight x (primeWeight g) < log q / Module.finrank ℚ K + ε := by
  obtain ⟨P',again⟩ := revisit hq s
  obtain ⟨C,A,hl⟩ := h P'
  have stop := fibres (P := P') hq
    (prevent C A (show 0 < Module.finrank ℚ K from Module.finrank_pos) hε)
  obtain ⟨k,lock,⟨t,ht,hsub⟩,avoid⟩ := (hl.and_eventually (again.and stop)).exists
  refine eventually_all.mpr fun g => ?_
  have no := avoid t ht (lock t ht g) (primeWeight_nonneg g) (AxisControl.split K)
  rw [Repeated,not_frequently] at no
  filter_upwards [self_mem_nhdsWithin,tendsto_log_nhdsGT_zero.eventually no] with x hx hno
  by_contra! he
  apply hno
  intro y hy
  obtain ⟨hy',hxy⟩ := Batch.mem_window.mp hy
  exact he.trans (Finset.sum_le_sum_of_subset_of_nonneg (hsub x y hx hy' hxy)
    fun p _ _ => primeWeight_nonneg g p)

/-- On any fixed regular scale the core pays all but one unit of the
height baseline for every direction simultaneously. -/
theorem lower (hq : 1 < q) (h : Locks K q) (s : Scale q P) (g : Gal(K/ℚ)) :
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
  exact AxisControl.recover hc hd hv ht (fun i => (hx i).le) g

theorem raw (hq : 1 < q) (h : Locks K q) (P : ScaleParams) :
    ∃ᶠ k : ℕ in atTop, ∀ s : Scale q P, s.b = q ^ k → ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨C,A,hl⟩ := h P
  have stop := fibres (P := P) hq
    (prevent_regular C A (show 0 < Module.finrank ℚ K from Module.finrank_pos))
  exact (hl.and_eventually stop).mono fun _ h' s hs g =>
    h'.2 s hs (h'.1 s hs g⁻¹) (lower hq h s g⁻¹) (AxisControl.split K)

end

attribute [local instance] readKnowledge

theorem control {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (Q : DigitPrime K)
    (wins : ∀ P : ScaleParams, ∃ C : ℕ, ∃ᶠ k : ℕ in atTop,
      ∀ s : Scale Q.q P, s.b = Q.q ^ k → FieldTarget.AxisCollision.Hit Q C s)
    (P : ScaleParams) :
    ∃ᶠ k : ℕ in atTop, ∀ s : Scale Q.q P, s.b = Q.q ^ k → ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  refine raw Q.prime_q.one_lt (fun P' => ?_) P
  obtain ⟨C,h⟩ := wins P'
  obtain ⟨B,large⟩ := AxisCollision.uniform Transfer.transfer (AxisLayer.auxPrime K) Q P' C
  refine ⟨C,B,(h.and_eventually (fibres Q.prime_q.one_lt large)).mono ?_⟩
  intro k hk s hs g
  obtain ⟨A,_,_,H,i,J,hf,hJ,E,_,_,ι,_,n,_,V,lows,y,adm,above⟩ := hk.1 s hs
  exact hk.2 s hs H i hf J hJ g adm above

end FieldTarget.AxisCofinal

#print axioms FieldTarget.AxisCofinal.fibres
#print axioms FieldTarget.AxisCofinal.revisit
#print axioms FieldTarget.AxisCofinal.upper
#print axioms FieldTarget.AxisCofinal.lower
#print axioms FieldTarget.AxisCofinal.raw
#print axioms FieldTarget.AxisCofinal.control
