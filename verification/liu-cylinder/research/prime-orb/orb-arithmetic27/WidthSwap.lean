import WidthFragment

/-! ## Exchange log position and log band exactly -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

open MeasureTheory
open scoped ENNReal
variable {A B : Set ℝ} {l r : ℝ}

def translate (A : Set ℝ) (a : ℝ) := (fun x : ℝ => x+a) ⁻¹' A

lemma meas (h : MeasurableSet A) (a : ℝ) : MeasurableSet (translate A a) :=
  h.preimage (measurable_id.add_const a)

lemma swap_one (a w : ℝ) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (∫ x in A, (translate B a).indicator (fun _ => w) x) =
    ∫ y in B, (translate A (-a)).indicator (fun _ => w) y := by
  rw [setIntegral_indicator (meas hb _),setIntegral_indicator (meas ha _),
    setIntegral_const,setIntegral_const]
  have eq : A ∩ translate B a = (fun x : ℝ => x+a) ⁻¹' (B ∩ translate A (-a)) := by
    ext x
    simp only [translate,Set.mem_inter_iff,Set.mem_preimage,add_neg_cancel_right,and_comm]
  rw [eq,measureReal_def,measure_preimage_add_right,measureReal_def]

def readMass (P : Finset Nat.Primes) (w shift : Nat.Primes → ℝ) (B : Set ℝ) (x : ℝ) :=
  ∑ p ∈ P, (translate B (shift p)).indicator (fun _ => w p) x

lemma read_int (P : Finset Nat.Primes) (w shift : Nat.Primes → ℝ)
    (fa : volume A ≠ ⊤) (hb : MeasurableSet B) : IntegrableOn (readMass P w shift B) A := by
  exact integrable_finsetSum _ (fun p _ => (integrableOn_const fa).indicator (meas hb _))

theorem swap (P : Finset Nat.Primes) (w shift : Nat.Primes → ℝ)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (fa : volume A ≠ ⊤)
    (fb : volume B ≠ ⊤) :
    (∫ x in A, readMass P w shift B x) =
      ∫ y in B, readMass P w (fun p => -shift p) A y := by
  unfold readMass
  rw [integral_finsetSum P (fun p _ => (integrableOn_const fa).indicator (meas hb _)),
    integral_finsetSum P (fun p _ => (integrableOn_const fb).indicator (meas ha _))]
  exact sum_congr rfl (fun _ _ => swap_one _ _ ha hb)

lemma read_eq (P : Finset Nat.Primes) (w shift : Nat.Primes → ℝ)
    (A : Set ℝ) (x : ℝ) :
    readMass P w shift A x =
      ∑ p ∈ P.filter (fun p => x + shift p ∈ A), w p := by
  rw [sum_filter]
  exact sum_congr rfl fun _ _ => rfl

#print axioms swap
#print axioms read_eq
end OrbArithmetic.Peak
