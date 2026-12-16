import LiuFreshReadings

/-! Polarizing the existing two-layer sheet on exactly the same prime set.
The coefficient of each diagonal is recovered with its sign. -/
noncomputable section
namespace FieldTarget.RingPaint.Probes
open Real NumberField Finset LiuPrime LiuDifference Filter Topology
variable {ι : Type}
def crossRead (s : Finset ι) (f g : ι → ℝ) : ℝ :=
  (∑ i ∈ s, f i) * (∑ i ∈ s, g i) -
    ((∏ i ∈ s, sheet (f i + g i) 0).snd.snd -
     (∏ i ∈ s, sheet (f i - g i) 0).snd.snd) / 4

theorem paired (s : Finset ι) (f g : ι → ℝ) :
    crossRead s f g = ∑ i ∈ s, f i * g i := by
  have h : (∑ i ∈ s, (f i + g i)^2) - (∑ i ∈ s, (f i - g i)^2) =
      4 * ∑ i ∈ s, f i * g i := by
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  unfold crossRead
  rw [product_formula,product_formula,sum_add_distrib,sum_sub_distrib]
  change _ - (((∑ i ∈ s, f i) + ∑ i ∈ s, g i)^2 - (∑ i ∈ s, (f i+g i)^2) -
    (((∑ i ∈ s, f i) - ∑ i ∈ s, g i)^2 - ∑ i ∈ s, (f i-g i)^2))/4 = _
  linear_combination h / 4

/-- Form the diagonal energy from our own two-layer product. -/
def energy (s : Finset ι) (f : ι → ℝ) :=
  (∑ i ∈ s, f i)^2 - (∏ i ∈ s, sheet (f i) 0).snd.snd

theorem energy_eq (s : Finset ι) (f : ι → ℝ) :
    energy s f = ∑ i ∈ s, (f i)^2 := by
  rw [energy,product_formula]
  change _ - ((∑ i ∈ s, f i)^2 - ∑ i ∈ s, (f i)^2) = _
  ring

/-- Liu's one-sided polarization convention on p. 11, here for our energy. -/
theorem polarization (s : Finset ι) (f g : ι → ℝ) :
    2 * crossRead s f g = energy s (f+g) - energy s f - energy s g := by
  simp only [paired,energy_eq,Pi.add_apply,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem flip [DecidableEq ι] (s : Finset ι) (j : ι) (hj : j ∈ s) (f : ι → ℝ) :
    crossRead s f (fun _ => 1) - crossRead s f (fun i => if i=j then -1 else 1) =
    2 * f j := by
  rw [paired,paired,← sum_sub_distrib,Finset.sum_eq_single_of_mem j hj]
  · simp
    ring
  · intro i _ h
    simp [h]

variable (K : Type) [Field K] [NumberField K]

theorem prime_eq (δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes) :
    crossRead P (term δ T i) (factor K) - center K =
    discrepancy K P (term δ T i) := by
  rw [paired]
  change (∑ p ∈ P, value K δ T i p) - center K = _
  rw [sum_value,add_sub_cancel_right]

def ProbeTest : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, ∃ᶠ T : ℝ in atTop,
    ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
    ∃ P : Finset Nat.Primes, (∀ p, p ∈ P ↔ |log p.val - T + (i:ℝ)/T| ≤ δ*T/20000) ∧
    crossRead P (term δ T i) (factor K) - center K ≤ C * exp ((-1/2+3*δ)*T)

theorem probe_iff : ProbeTest K ↔ LiuPrime.Test K := by
  rw [← LiuDifference.iff_test]
  simp only [ProbeTest,LiuDifference.Bound,prime_eq]

theorem original_pair_iff : ProbeTest K ↔ PairTest K :=
  (probe_iff K).trans (pair_iff K).symm
end FieldTarget.RingPaint.Probes
end
#print axioms FieldTarget.RingPaint.Probes.paired
#print axioms FieldTarget.RingPaint.Probes.polarization
#print axioms FieldTarget.RingPaint.Probes.flip
#print axioms FieldTarget.RingPaint.Probes.prime_eq
#print axioms FieldTarget.RingPaint.Probes.probe_iff
#print axioms FieldTarget.RingPaint.Probes.original_pair_iff
