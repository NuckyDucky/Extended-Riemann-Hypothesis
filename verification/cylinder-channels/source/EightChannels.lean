import AbelianRows
import AbelianPath
import OptimalSplit
import DirichletEnergy

namespace CylinderBand.Twelve

open PrimeHorn Real MeasureTheory Set Filter Finset CylinderBand.Order CylinderBand.Sieve
open scoped Classical
noncomputable section

/-- All eight nontrace rows of the actual degree-24 cylinder, including the centered mass.
The rational Dirichlet theorem is discharged through the stable supplier. -/
theorem all_abelian_raw (P : PlaceChoices) (k : Idx) (hk : k.2 ≠ 2)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    RawChannelBound P k ε :=
  raw_abelian_channel_bound Mellin.dirichlet_zeros_on_line P k (abelian_column k hk) hε hε'

theorem all_abelian_sifted (P : PlaceChoices) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1/1000) (l : ℝ) : NonTracePointwise P δ l :=
  fun k hk => abelian_sieve_channel Mellin.dirichlet_zeros_on_line P k
    (abelian_column k hk) hδ hδ' l

/-- The four twisted signed Euler channels are the only unbounded remainder at this scale.
The same offset is used for the full energy and its trace component. -/
theorem twelve_to_four (P : PlaceChoices) {δ l : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/1000) (hl : 0 < l) :
    ∀ᶠ T : ℝ in atTop,
      let a := T-2*radius T δ
      let b := T+2*radius T δ+l
      let I := ∫ x in Icc a b, tracePower P T a (optimalOffset P T a b) x
      I ≤ optimalEnergy P T a b ∧ optimalEnergy P T a b ≤ I + exp (δ*T) :=
  eventually_optimal_trace_split P hδ hδ' hl (all_abelian_sifted P hδ hδ' l)

/-- No abelian estimates are assumed in the centered distant-pair criterion. -/
theorem good_of_four (P : PlaceChoices) {δ B l : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/1000) (hB : 0 < B) (hl : 0 < l)
    (htrace : ∀ t : ℝ, ∃ T ≥ t,
      let a := T-2*radius T δ
      let b := T+2*radius T δ+l
      (∫ x in Icc a b, tracePower P T a (optimalOffset P T a b) x) ≤ exp (δ*T)) :
    ∀ t : ℝ, ∃ T ≥ t, 0 ≤ T ∧ Good P δ B l T :=
  cofinal_good_of_trace_energy P hδ hδ' hB hl (all_abelian_sifted P hδ hδ' l) htrace

/-- Four individual readings taken on the same length and with the same optimal offset. -/
def twistEnergy (P : PlaceChoices) (δ l T : ℝ) (j : Fin 4) : ℝ :=
  let a := T-2*radius T δ
  let b := T+2*radius T δ+l
  channelEnergy P T a b (optimalOffset P T a b) true (j,2)

theorem four_trace_sum (P : PlaceChoices) (δ l T : ℝ) :
    let a := T-2*radius T δ
    let b := T+2*radius T δ+l
    (∫ x in Icc a b, tracePower P T a (optimalOffset P T a b) x) =
      ∑ j : Fin 4, twistEnergy P δ l T j := by
  dsimp only [twistEnergy]
  unfold tracePower channelEnergy
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => channelPower_integrableOn P T _ _ _ true (j,2)]

/-- Failing the all-label criterion forces one fixed signed twist to exceed its share
arbitrarily often. It need not be the same dominant twist on every window. -/
theorem fixed_twist_of_bad_bands (P : PlaceChoices) {δ B l : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/1000) (hB : 0 < B) (hl : 0 < l)
    (hbad : ¬ ∀ t : ℝ, ∃ T ≥ t, 0 ≤ T ∧ Good P δ B l T) :
    ∃ j : Fin 4, ∀ t : ℝ, ∃ T ≥ t, exp (δ*T)/4 < twistEnergy P δ l T j := by
  by_contra hn
  push Not at hn
  have hsmall : ∀ᶠ T : ℝ in atTop, ∀ j : Fin 4, twistEnergy P δ l T j ≤ exp (δ*T)/4 :=
    eventually_all.mpr (fun j => eventually_atTop.mpr (hn j))
  apply hbad
  apply good_of_four P hδ hδ' hB hl
  intro t
  obtain ⟨T, hT, h⟩ := ((eventually_ge_atTop t).and hsmall).exists
  refine ⟨T, hT, ?_⟩
  dsimp only
  rw [four_trace_sum P δ l T]
  calc
    _ ≤ ∑ _j : Fin 4, exp (δ*T)/4 := sum_le_sum fun j _ => h j
    _ = exp (δ*T) := by simp; ring

end
end CylinderBand.Twelve

#print axioms CylinderBand.Twelve.all_abelian_raw
#print axioms CylinderBand.Twelve.all_abelian_sifted
#print axioms CylinderBand.Twelve.twelve_to_four
#print axioms CylinderBand.Twelve.good_of_four
#print axioms CylinderBand.Twelve.four_trace_sum
#print axioms CylinderBand.Twelve.fixed_twist_of_bad_bands
