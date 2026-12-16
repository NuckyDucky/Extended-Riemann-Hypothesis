import LiuMask
import LiuReturn
import LiuChecksum

/-!
Recover each mark before forming the three cylinder sums. The prime-dependent
base and imaginary axis are recorded. They and the underlying mark can be
fixed before choosing any real weights.
-/
noncomputable section
namespace FieldTarget.LiuPaint
open LiuParity LiuReading NumberField PrimeHorn MinimalCompositum
open PrimePairs PrimePairs.ClassReadout
open scoped Classical NumberField

/-- Restore the original value from two readings at a prime. -/
def decode {V : Type*} [AddCommGroup V] [Module ℝ V] (x : ℕ → V) (p : ℕ) : V :=
  (Real.log p)⁻¹ • LiuChecksum.delta x p

theorem decode_prime {V : Type*} [AddCommGroup V] [Module ℝ V] (x : ℕ → V)
    {p : ℕ} (hp : p.Prime) : decode x p = x p := by
  rw [decode,LiuChecksum.delta,unpaint x p hp]
  exact inv_smul_smul₀ (Real.log_pos (by exact_mod_cast hp.one_lt : 1 < (p:ℝ))).ne' _

abbrev Paint := ℕ → Quaternion ℝ

def record (base J q : Paint) (p : ℕ) := base p + q p * J p

def restore (base J marked : Paint) (p : ℕ) :=
  (decode marked p - base p) * (-J p)

/-- No commutation condition on q or on the axes from different primes. -/
theorem arbitrary (base J q : Paint) {p : ℕ} (hp : p.Prime) (hJ : J p * J p = -1) :
    restore base J (record base J q) p = q p := by
  rw [restore,decode_prime _ hp,record]
  exact CylinderWindows.recorded_axis_recovers _ _ _ hJ

/-- A second layer may have another axis and another base. -/
theorem nested (a J b H q : Paint) {p : ℕ} (hp : p.Prime)
    (hJ : J p * J p = -1) (hH : H p * H p = -1) :
    (restore a J (record a J (record b H q)) p - b p) * (-H p) = q p := by
  rw [arbitrary _ _ _ hp hJ,record]
  exact CylinderWindows.recorded_axis_recovers _ _ _ hH

theorem weighted (base J q : Paint) (F : Finset ℕ) (w : ℕ → ℝ)
    (hf : ∀ p ∈ F, p.Prime) (hJ : ∀ p ∈ F, J p * J p = -1) :
    (∑ p ∈ F, w p • restore base J (record base J q) p) = ∑ p ∈ F, w p • q p :=
  Finset.sum_congr rfl fun p hp => by rw [arbitrary _ _ _ (hf p hp) (hJ p hp)]

def fixedPaint (b : ℕ → ℝ) : Paint := fun p => TwistPaint.twist p (b p)

def readPacket (base J : Paint) (b : ℕ → ℝ) (F : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ p ∈ F, w p • restore base J (record base J (fixedPaint b)) p

theorem recovers_packet (base J : Paint) (b : ℕ → ℝ) (F : Finset ℕ) (w : ℕ → ℝ)
    (hf : ∀ p ∈ F, p.Prime) (hJ : ∀ p ∈ F, J p * J p = -1) :
    readPacket base J b F w = packet F (fun p => w p * b p) := by
  rw [readPacket,weighted base J _ _ _ hf hJ,packet]
  apply Finset.sum_congr rfl
  intro p _
  apply Quaternion.ext <;> simp [fixedPaint,TwistPaint.twist]

def score (P : PlaceChoices) (base J : Paint) (F : Finset ℕ) (w : ℕ → ℝ) :=
  let c := signedPrimeCoefficient P
  let U := readPacket base J (fun _ => 1) F w
  let V := readPacket base J (fun p => parity (c p)) F w
  let W := readPacket base J c F w
  (U.re - 1) - LiuPrime.theta * ((project 1 U + project 1 V - 2*project 1 W)/6 - 1/24)

theorem recovers_score (P : PlaceChoices) (base J : Paint) (F : Finset ℕ) (w : ℕ → ℝ)
    (hf : ∀ p ∈ F, p.Prime) (hJ : ∀ p ∈ F, J p * J p = -1) :
    score P base J F w = LiuMarks.quaternionTest P F w := by
  simp only [score,recovers_packet base J _ F w hf hJ,mul_one,LiuMarks.quaternionTest]

/-- Two ways of reading the same window. -/
theorem mask_eq_score (P : PlaceChoices) (base J : Paint) (D : ℕ)
    (δ T : ℝ) (i : ℕ) (S : Finset Nat.Primes)
    (hg : ∀ p ∈ S, 23 < p.val)
    (hJ : ∀ p ∈ S, J p.val * J p.val = -1)
    (hD : ∀ p ∈ S, p.val ∣ D ↔ LiuPrime.Split Upper p) :
    reading (Module.finrank ℚ Upper) D δ T i S =
      score P base J (S.image (fun p => p.val)) (LiuMarks.extend (LiuDifference.term δ T i)) := by
  rw [exact_reading Upper _ _ _ _ _ hD,recovers_score,LiuMarks.quaternion_eq P S _ hg]
  · intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact hJ q hq

/-- Fix the field generator and the recorded frames before the Gaussian is chosen. -/
theorem all_shifts (P : PlaceChoices) (base J : Paint)
    (hJ : ∀ p : Nat.Primes, J p.val * J p.val = -1)
    (a : 𝓞 Upper) (ha : 0 < RingOfIntegers.exponent a)
    {δ T : ℝ} (hd : δ < 1/4) (hT : 100 + 4*(LiuMask.threshold Upper a:ℝ) ≤ T)
    (i : ℕ) (hi : (i:ℝ)/T ≤ δ*T) (S : Finset Nat.Primes)
    (hs : ∀ p ∈ S, band δ T i p) :
    reading (Module.finrank ℚ Upper) (LiuMask.mask Upper a (cutoff δ T)) δ T i S =
      score P base J (S.image (fun p => p.val)) (LiuMarks.extend (LiuDifference.term δ T i)) := by
  apply mask_eq_score
  · exact fun p hp => LiuWindows.large hd
      (by linarith [Nat.cast_nonneg (α := ℝ) (LiuMask.threshold Upper a)]) hi (hs p hp)
  · exact fun p _ => hJ p
  · exact fun p hp => (LiuMask.mesh Upper a ha hd hT i hi p (hs p hp)).symm

theorem matrix_iff (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (a : 𝓞 K) (ha : 0 < RingOfIntegers.exponent a) :
    Reads (Module.finrank ℚ K) (LiuMask.mask K a) ↔ LiuWindows.MatrixTest K :=
  (LiuMask.field_iff K a ha).trans
    ((LiuDifference.iff_test K).symm.trans (LiuWindows.matrix_iff K).symm)

theorem criterion : LiuMask.All ↔ _root_.ExtendedRiemannHypothesis.Statement :=
  LiuMask.all_iff.trans LiuCylinder.criterion

end FieldTarget.LiuPaint
end

#print axioms FieldTarget.LiuPaint.nested
#print axioms FieldTarget.LiuPaint.weighted
#print axioms FieldTarget.LiuPaint.mask_eq_score
#print axioms FieldTarget.LiuPaint.all_shifts
#print axioms FieldTarget.LiuPaint.matrix_iff
#print axioms FieldTarget.LiuPaint.criterion
