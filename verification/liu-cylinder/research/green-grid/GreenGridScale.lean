import AxisSparse

/-! Fix J before c or a putative pole. Only the identity at the rational
field and nonidentity directions over it are tested. The base q can
depend on the scale parameters. Adapted from AxisSparse.simultaneous,
rational and lift_of_exact using AxisMean.select at this one J. -/
noncomputable section
namespace GreenGrid
open Filter NumberField FieldTarget FieldTarget.PrimePairs RelativeSelector AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

def cutoff (J : ℕ) : ℝ := 1/2 + 51/(2*(J:ℝ)+100)

theorem cutoff_gt (J : ℕ) : 1/2 < cutoff J :=
  lt_add_of_pos_right _ (by positivity)

def Guard (K : Type) [Field K] [NumberField K] (J : ℕ) (use : Gal(K/ℚ) → Prop) : Prop :=
  ∀ P : ScaleParams, P.J = J → ∃ q : ℕ, 1 < q ∧
    Along q P (fun s => ∀ g : Gal(K/ℚ), use g → ¬ s.Excess g)

def Pair (K : Type) [Field K] [NumberField K] (J : ℕ) : Prop :=
  Guard ℚ J (fun g => g = 1) ∧ Guard K J (fun g => g ≠ 1)

variable {K : Type} [Field K] [NumberField K] {J : ℕ}

theorem vanish (hJ : 100000 ≤ J) {use : Gal(K/ℚ) → Prop} (cap : Guard K J use)
    {G : Type} [Fintype G] [Nonempty G] (j : G → Gal(K/ℚ)) (ok : ∀ g, use (j g)⁻¹)
    {r : ℂ → ℂ}
    (hr : PrimeAnalytic (fun p => (∑ g, primeWeight (j g) p) / Fintype.card G)
      r (Module.finrank ℚ K))
    (sign : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re)
    {z : ℂ} (hcut : cutoff J < z.re) (hu : z.re < 1) : r z = 0 := by
  by_contra hit
  obtain ⟨c,hc,h⟩ := AxisMean.select (w := fun g => primeWeight (j g))
    (fun g => primeWeight_nonneg (j g)) (fun g => primeWeight_le (j g)) hr sign
    (by omega : 0 < J) hcut hu hit
  let P : ScaleParams := ⟨J,hJ,c,hc⟩
  obtain ⟨q,hq,along⟩ := cap P rfl
  have dense : DenseAt q P (fun s => ∃ g, s.Excess (j g)⁻¹) := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt hq
    filter_upwards [ht.eventually (eventually_ge_atTop 2),
      ht.eventually (h q hq),ht.eventually (OrbitAny.rounded q J hq)] with k hb hs hround
    obtain ⟨g,H,hH,hsm⟩ := hs
    obtain ⟨L,core,hL,hex⟩ := hround H _ _ hH.subset
      (primeWeight_nonneg _) (primeWeight_le _) hsm
    let s : Scale q P := ⟨q^k,(q^k)^J,k*J,hb,rfl,(pow_mul ..).symm,L,core,H,hL,hH⟩
    refine ⟨s,rfl,g,?_⟩
    rw [Scale.Excess,inv_inv]
    exact hex
  obtain ⟨s,⟨g,hg⟩,hs⟩ := meet dense along
  exact hs _ (ok g) hg

theorem rational_real_order {f : ℂ → ℂ} (hf : IsContinuation ℚ f)
    {x : ℝ} (hx : 1/2 < x) (hx' : x < 1) : orderPerDegree ℚ f x = 0 := by
  have h : meromorphicZeta f x ≠ 0 := by
    rw [hf.meromorphicZeta_eq_riemannZeta (by exact_mod_cast hx'.ne)]
    exact CylinderDyadic.real_nonzero (by linarith) hx'
  simp [orderPerDegree, WithTop.untop₀_eq_zero, hf.order_ne_top,
    (hf.meromorphicNFAt x).meromorphicOrderAt_eq_zero_iff, h]

theorem clear [IsGalois ℚ K] (hJ : 100000 ≤ J) (guards : Pair K J)
    {f : ℂ → ℂ} (hf : IsContinuation K f) {z : ℂ} (hl : cutoff J < z.re) :
    f z ≠ 0 := by
  rcases lt_or_ge z.re 1 with hu | hu
  · obtain ⟨F,hF,_⟩ := existsContinuation ℚ
    have base : orderPerDegree ℚ F z = 0 := by
      have sign (x : ℝ) (ha : 1/2 < x) (hb : x < 1) : 0 ≤ (-orderPerDegree ℚ F x).re := by
        simp [rational_real_order hF ha hb]
      exact neg_eq_zero.mp (vanish hJ guards.1 (fun _ : Unit => 1) (by simp)
        (r := fun s => -orderPerDegree ℚ F s) (by simpa using OrbitAnalyticTurn.identity hF)
        sign hl hu)
    intro hz
    let i := algebraMap ℚ K
    have diff : orderPerDegree K f z - orderPerDegree ℚ F z ≠ 0 := by
      rw [base,sub_zero]
      exact order_detects hf hz
    let := AxisLayer.nonempty i hf hF ((cutoff_gt J).trans hl) diff
    let := Fintype.ofFinite (Layer i)
    have sign (x : ℝ) (ha : 1/2 < x) (hb : x < 1) : 0 ≤ (AxisLayer.residue i f F x).re := by
      rw [AxisLayer.residue,rational_real_order hF ha hb,sub_zero,
        ← Complex.ofReal_natCast,Complex.div_ofReal_re]
      exact div_nonneg (order_nonneg hf (z := ↑x) hb) (Nat.cast_nonneg _)
    have zero := vanish hJ guards.2 (fun g : Layer i => g.val)
      (fun g => inv_ne_one.mpr g.property.2) (AxisLayer.analytic i hf hF inferInstance) sign hl hu
    exact (div_ne_zero diff
      (by exact_mod_cast Fintype.card_pos.ne' : (Fintype.card (Layer i) : ℂ) ≠ 0)) zero
  · exact AxisLayer.right hf hu

#print axioms cutoff_gt
#print axioms vanish
#print axioms rational_real_order
#print axioms clear
end GreenGrid
