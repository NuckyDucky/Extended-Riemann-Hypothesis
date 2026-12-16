import LiuParity
import LiuDifference

/-!
A Gaussian test written with integer factorial and gcd readings.
One cutoff contains every shift at the same width and height.
-/
noncomputable section
namespace FieldTarget.LiuReading
open LiuPrime LiuDifference LiuParity Filter Topology
open scoped Classical

def amp (δ T : ℝ) (i : ℕ) (p : Nat.Primes) : ℝ :=
  (((p.val:ℝ)-1)/p.val^2) *
    gaussian (δ^2/10^12*T) (Real.log p.val - (T - (i:ℝ)/T))

def charge (D n : ℕ) : ℝ := jump Q n - theta * jump (paintQ D) n

/-- Equivalently combine the whole integer and the part left after the gcd. -/
theorem positive_mix (D p : ℕ) (hp : p.Prime) :
    charge D p = (1-theta) * jump Q p + theta * jump (fun n => Q n / paintQ D n) p := by
  rw [charge,jump_total _ hp,jump_rest _ _ hp,jump_split _ _ hp]
  split <;> ring

def reading (d D : ℕ) (δ T : ℝ) (i : ℕ) (S : Finset Nat.Primes) : ℝ :=
  (∑ p ∈ S, amp δ T i p * charge D p.val) - (1 - theta / d)

variable (K : Type) [Field K] [NumberField K]

theorem exact_reading (D : ℕ) (δ T : ℝ) (i : ℕ) (S : Finset Nat.Primes)
    (hD : ∀ p ∈ S, p.val ∣ D ↔ Split K p) :
    reading (Module.finrank ℚ K) D δ T i S = discrepancy K S (term δ T i) := by
  have he : (∑ p ∈ S, amp δ T i p * charge D p.val) =
      total S (term δ T i) - theta * splitMass K S (term δ T i) := by
    rw [total,splitMass,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [charge,jump_total _ p.property,jump_split _ _ p.property]
    simp only [hD p hp]
    unfold term amp
    split <;> ring
  rw [reading,he,discrepancy]
  ring

def band (δ T : ℝ) (i : ℕ) (p : Nat.Primes) : Prop :=
  |Real.log p.val - T + (i:ℝ)/T| ≤ δ*T/20000

def cutoff (δ T : ℝ) : ℕ := ⌊Real.exp (T + δ*T/20000)⌋₊

theorem within {δ T : ℝ} {i : ℕ} (hT : 0 ≤ T) {p : Nat.Primes}
    (hp : band δ T i p) : p.val ≤ cutoff δ T := by
  apply Nat.le_floor
  apply (Real.log_le_iff_le_exp (by exact_mod_cast p.property.pos : 0 < (p.val : ℝ))).mp
  linarith [(abs_le.mp hp).2,show 0 ≤ (i:ℝ)/T by positivity]

theorem beyond (M : ℕ) {δ T : ℝ} {i : ℕ} (hd : δ < 1/4) (hT : 100 + 4*(M:ℝ) ≤ T)
    (hi : (i:ℝ)/T ≤ δ*T) {p : Nat.Primes} (hp : band δ T i p) : M < p.val := by
  by_contra! h
  have hM : (p.val:ℝ) ≤ M := by exact_mod_cast h
  have h0 : 0 ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hl := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr p.property.pos : 0 < (p.val:ℝ))
  linarith [mul_le_mul_of_nonneg_right hd.le h0, (abs_le.mp hp).1]

abbrev Row := ℝ → ℝ → ℕ → Finset Nat.Primes → ℝ

def checked (W : Row) : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∃ C : ℝ, ∃ᶠ T : ℝ in atTop,
    ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
    ∃ S : Finset Nat.Primes, (∀ p, p ∈ S ↔ band δ T i p) ∧
      W δ T i S ≤ C * Real.exp ((-1/2+3*δ)*T)

def Reads (d : ℕ) (f : ℕ → ℕ) := checked fun δ T => reading d (f (cutoff δ T)) δ T

theorem change_row (M : ℕ) (W Z : Row)
    (he : ∀ δ T i S, (∀ p ∈ S, M < p.val ∧ p.val ≤ cutoff δ T) → W δ T i S = Z δ T i S)
    (h : checked W) : checked Z := by
  apply (h.and_eventually (eventually_mem_set.mpr (Ioo_mem_nhdsGT
    (show (0:ℝ) < 1/4 by norm_num)))).mono
  rintro δ ⟨⟨C,hC⟩,hd⟩
  refine ⟨C,(hC.and_eventually (eventually_ge_atTop (100+4*(M:ℝ)))).mono ?_⟩
  rintro T ⟨hw,hT⟩ i hi
  obtain ⟨S,hS,hb⟩ := hw i hi
  refine ⟨S,hS,?_⟩
  rw [← he]
  · exact hb
  · intro p hp
    have hb' := (hS p).mp hp
    exact ⟨beyond M hd.2 hT hi hb',within (by linarith [Nat.cast_nonneg (α := ℝ) M]) hb'⟩

theorem reads_iff (f : ℕ → ℕ) (M : ℕ)
    (hf : ∀ p : Nat.Primes, M < p.val → ∀ m, p.val ≤ m → (p.val ∣ f m ↔ Split K p)) :
    Reads (Module.finrank ℚ K) f ↔ LiuPrime.Test K := by
  let W : Row := fun δ T => reading (Module.finrank ℚ K) (f (cutoff δ T)) δ T
  let Z : Row := fun δ T i S => discrepancy K S (term δ T i)
  have he : ∀ δ T i S, (∀ p ∈ S, M < p.val ∧ p.val ≤ cutoff δ T) → W δ T i S = Z δ T i S :=
    fun δ T i S hg => exact_reading K _ δ T i S fun p hp => hf p (hg p hp).1 _ (hg p hp).2
  rw [← iff_test]
  exact ⟨change_row M W Z he,change_row M Z W fun δ T i S h => (he δ T i S h).symm⟩

end FieldTarget.LiuReading
end

#print axioms FieldTarget.LiuReading.positive_mix
#print axioms FieldTarget.LiuReading.reads_iff
