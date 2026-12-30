import GreenMixPrime

noncomputable section
namespace GreenMix
open FieldTarget GreenTower GreenFixedCharge GreenFixedCoverage GreenFixedSuffix
open GreenPrimeVariance Real

def third (x y z : ℝ) :=
  (x-mean x y z)^3 + (y-mean x y z)^3 + (z-mean x y z)^3

def momentTest (x y z a : ℝ) : Prop :=
  let s := a - mean x y z
  s ≤ Real.sqrt (spread x y z / 6) ∨
    s^3 - spread x y z / 2 * s - third x y z / 3 ≤ 0

theorem cubic_product (x y z a : ℝ) :
    let s := a - mean x y z
    s^3 - spread x y z / 2 * s - third x y z / 3 = (a-x)*(a-y)*(a-z) := by
  dsimp [third,spread,mean]
  ring

theorem cubic (x y z a : ℝ) : a ≤ max (max x y) z ↔ momentTest x y z a := by
  have prod := cubic_product x y z a
  dsimp only [momentTest] at prod ⊢
  rw [prod,sub_le_iff_le_add']
  change _ ↔ a ≤ GreenPrimeVariance.lower x y z ∨ _
  constructor
  · intro hw
    rcases le_or_gt a (GreenPrimeVariance.lower x y z) with h|h
    · exact Or.inl h
    right
    have xy := (pair_le x y z).trans_lt h
    have xz : (x+z)/2 < a := by
      have eq : GreenPrimeVariance.lower x z y = GreenPrimeVariance.lower x y z := by
        unfold GreenPrimeVariance.lower spread mean
        ring_nf
      exact (pair_le x z y).trans_lt (eq.trans_lt h)
    have yz : (y+z)/2 < a := by
      have eq : GreenPrimeVariance.lower y z x = GreenPrimeVariance.lower x y z := by
        unfold GreenPrimeVariance.lower spread mean
        ring_nf
      exact (pair_le y z x).trans_lt (eq.trans_lt h)
    rw [le_max_iff,le_max_iff] at hw
    rcases hw with (hx|hy)|hz
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by linarith)) (by linarith)
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hy)) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith))
        (sub_nonpos.mpr hz)
  · rintro (h|h)
    · exact h.trans (lower_le _ _ _ _ ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _))
    · by_contra! hn
      obtain ⟨hxy,hz⟩ := max_lt_iff.mp hn
      obtain ⟨hx,hy⟩ := max_lt_iff.mp hxy
      exact h.not_gt (mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)) (sub_pos.mpr hz))

theorem cubic_fields {K : Type*} [Field K] [NumberField K] {δ u : ℝ} {T : Finset ℕ}
    (E F G : Over K) (hu : 2 ≤ u) (hT : Full (u+1) (stop δ u) T) (B : ℝ) :
    (total E (u+1) (stop δ u) T ≤ B ∨ total F (u+1) (stop δ u) T ≤ B ∨
      total G (u+1) (stop δ u) T ≤ B) ↔
    let w := W δ u T
    let M := top δ u
    momentTest (splitMass E.M M w) (splitMass F.M M w) (splitMass G.M M w)
      (baseline M w - B) := by
  dsimp only
  rw [transpose E hu hT,transpose F hu hT,transpose G hu hT,← cubic,le_max_iff,le_max_iff,
    or_assoc]
  exact or_congr sub_le_comm (or_congr sub_le_comm sub_le_comm)

#print axioms cubic_product
#print axioms cubic
#print axioms cubic_fields
end GreenMix
