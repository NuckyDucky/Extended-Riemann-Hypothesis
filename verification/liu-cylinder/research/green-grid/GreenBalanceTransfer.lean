import GreenWindowTensor

/-! The signed square-root fit pays within a factor of two of the green
area. The pooling term measures the cost of imposing a common slope. -/
noncomputable section
namespace GreenBalanceTransfer
open PrimeHorn PrimeHorn.AllRanks GreenWindowTensor GreenWaveCell
open FieldTarget FieldTarget.Spire.Block SuperZetaResearch.LiuComparison
open Finset MeasureTheory

theorem abs_net (a b : ℝ) : |net a b| ≤ mass a b := by
  unfold net mass GreenSignFit.D GreenSignFit.V
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (h_nonneg a b i)]

theorem fit_eq (a b : ℝ) : fit a b = mass a b - net a b ^ 2 / mass a b :=
  GreenSignFit.variance_eq _ _ _

/-- Sharp for zero balance, and approached on the other side by rare reversals. -/
theorem sandwich (P : PlaceChoices) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    area P a b ≤ fit a b / 2 ∧ fit a b / 2 ≤ 2 * area P a b := by
  have h := abs_net a b
  have hn := abs_nonneg (net a b)
  rw [read_area P ha hab, fit_eq]
  rcases (hn.trans h).eq_or_lt with hz|hp
  · have hn0 := abs_eq_zero.mp (le_antisymm (h.trans_eq hz.symm) hn)
    simp [← hz, hn0]
  · have low : net a b ^ 2 / mass a b ≤ |net a b| := by
      rw [div_le_iff₀ hp, ← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left h hn
    have up : 2 * |net a b| - mass a b ≤ net a b ^ 2 / mass a b := by
      rw [le_div_iff₀ hp]
      nlinarith only [sq_nonneg (mass a b - |net a b|), sq_abs (net a b)]
    constructor <;> linarith only [low, up]

def slope (a b : ℝ) := net a b / mass a b
def trial (a b c : ℝ) :=
  loss (s a b) (h a b) (GreenSignFit.x X) (GreenSignFit.y X) c

theorem trial_eq {a b : ℝ} (hm : 0 < mass a b) (c : ℝ) :
    trial a b c = fit a b + mass a b * (c - slope a b)^2 := by
  have hp : 0 < xx (s a b) (h a b) (GreenSignFit.x X) := by
    rw [GreenSignFit.xx_x]
    exact hm
  rw [trial, completing_square _ _ _ _ hp, best, GreenSignFit.xy_eq, GreenSignFit.xx_x]
  rfl

theorem cheapest {a b : ℝ} (hm : 0 < mass a b) :
    IsLeast (Set.range (trial a b)) (fit a b) := by
  constructor
  · refine ⟨slope a b, ?_⟩
    rw [trial_eq hm, sub_self]
    ring
  · rintro _ ⟨c,rfl⟩
    rw [trial_eq hm]
    exact le_add_of_nonneg_right (mul_nonneg hm.le (sq_nonneg _))

private theorem side_add {g : ℝ → ℝ} (hg : Measurable g)
    (he : ∀ u, |g u| = |exactTraceReading u|) (side : ℝ)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    signedDiskVolume side g a c = signedDiskVolume side g a b + signedDiskVolume side g b c := by
  have form {x y : ℝ} (hxy : x ≤ y) :
      signedDiskVolume side g x y = ∫ u in x..y, max (g u) 0 := by
    rw [signed_disk_volume_eq hg, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hxy]
  rw [form (hab.trans hbc), form hab, form hbc]
  symm
  exact intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (sextic_side_integrable hg he ha))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbc).mpr (sextic_side_integrable hg he (ha.trans hab)))

theorem append {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    mass a c = mass a b + mass b c ∧ net a c = net a b + net b c := by
  have hp : posBlock a c = posBlock a b + posBlock b c :=
    side_add sextic_reading_measurable (fun _ => rfl) 1 ha hab hbc
  have hn : negBlock a c = negBlock a b + negBlock b c :=
    side_add (g := fun u => -exactTraceReading u) sextic_reading_measurable.neg
      (fun u => abs_neg _) (-1) ha hab hbc
  have x := masses ha hab
  have y := masses (ha.trans hab) hbc
  have z := masses ha (hab.trans hbc)
  rw [z.1,z.2,x.1,x.2,y.1,y.2,hp,hn]
  constructor <;> ring

theorem area_join (P : PlaceChoices) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    area P a c = area P a b + area P b c + GreenJoin.fee (net a b) (net b c) := by
  rw [read_area P ha (hab.trans hbc), read_area P ha hab, read_area P (ha.trans hab) hbc,
    (append ha hab hbc).1, (append ha hab hbc).2, GreenJoin.fee]
  ring

/-- Reusing the left slope on the right charges exactly this residual.
Refitting the parent credits the improvement across the whole parent. -/
theorem exchange {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hl : 0 < mass a b) (hr : 0 < mass b c) :
    fit a c = fit a b + fit b c +
      mass a b * mass b c / (mass a b + mass b c) * (slope a b - slope b c)^2 ∧
    fit a c = fit a b + trial b c (slope a b) -
      mass a c * (slope a b - slope a c)^2 := by
  have hm := add_pos hl hr
  rw [trial_eq hr]
  unfold slope
  simp only [fit_eq, (append ha hab hbc).1, (append ha hab hbc).2]
  constructor <;> field_simp <;> ring

#print axioms abs_net
#print axioms fit_eq
#print axioms sandwich
#print axioms trial_eq
#print axioms cheapest
#print axioms append
#print axioms area_join
#print axioms exchange
end GreenBalanceTransfer
