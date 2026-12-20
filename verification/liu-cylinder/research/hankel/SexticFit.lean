import SexticOrder
import QuaternionSphere
import CylinderPairTurn

/-!
Exact equality of the two arithmetic inputs. The cubic asks for three
distinct roots modulo p. The sextic asks for a single root. The output
is read from the ordered quaternion product on the original finite tent.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Differences
open FieldTarget.Spire FieldTarget.Spire.Block FieldTarget.Spire.Radial
open TurnPulse Real Finset
open scoped Classical

def isThree (p : ℕ) (hp : p.Prime) : Prop :=
  letI : Fact p.Prime := ⟨hp⟩
  ∃ a b c : ZMod p, triple a b c
def isSix (p : ℕ) (hp : p.Prime) : Prop :=
  letI : Fact p.Prime := ⟨hp⟩
  ∃ t : ZMod p, sextic t = 0

def mask (d : ∀ p : ℕ, p.Prime → Prop) (K p : ℕ) : ℝ :=
  if h : p.Prime then if K < p ∧ d p h then log p else 0 else 0

theorem same_mask {K : ℕ} (hk : 23 ≤ K) : mask isSix K = mask isThree K := by
  funext p
  unfold mask
  by_cases h : p.Prime
  · rw [dite_eq_left h,dite_eq_left h]
    by_cases he : K < p
    · have : Fact p.Prime := ⟨h⟩
      have h' : isSix p h ↔ isThree p h := prime p (by omega)
      rw [h']
    · simp [he]
  · rw [dite_eq_right h,dite_eq_right h]

def massAt (m : ℕ) := (m : ℝ)⁻¹
def abscissa (m : ℕ) := (m:ℝ)^3
def price (d : ∀ p : ℕ, p.Prime → Prop) (K : ℕ) (β : ℝ) (m : ℕ) :=
  ordinate (mask d K) β ((m:ℝ)^6) / abscissa m

theorem same_price {K : ℕ} (hk : 23 ≤ K) (β : ℝ) :
    price isSix K β = price isThree K β := by
  funext m
  unfold price
  rw [same_mask hk]

theorem at_six (m : ℕ) : √((m:ℝ)^6) = abscissa m := by
  unfold abscissa
  rw [show (m:ℝ)^6 = ((m:ℝ)^3)^2 by ring,Real.sqrt_sq (by positivity)]

theorem two_turns (m : ℕ) : (2*(m:ℝ))^6 = 8*(8*(m:ℝ)^6) := by ring

/-- The surplus is read from the sextic sum. The loss and fixed pair
use the original cubic sums. Only the total abscissa mass must be positive. -/
theorem sextic_fit (Y M : ℝ) (hy : 0 < Y) :
    ∃ r : ℝ, M < r ∧ 0 < r^2 - rise r^2 ∧
      ∀ (K : ℕ), 23 ≤ K → ∀ (β : ℝ) (U : Finset ℕ),
      0 < xx U massAt abscissa → ∀ B : ℝ, 0 < B →
      let z := scan U massAt abscissa (price isSix K β)
      let L := xx U massAt abscissa
      let f := price isThree K β
      slope L z = best U massAt abscissa f ∧
      remainder L z = variance U massAt abscissa f ∧
      ((∃ b : ℝ, loss U massAt abscissa f b ≤ B) ↔ 0 ≤ surplus L B z) ∧
      ∀ σ : ℝ, σ^2 = 1 →
        (0 ≤ surplus L B z ↔ hit U massAt abscissa f Y r B (boundary L B z σ)) := by
  obtain ⟨r,hr,hd,h⟩ := quaternion_sphere Y M hy
  refine ⟨r,hr,hd,?_⟩
  intro K hk β U hp B hb
  rw [same_price hk]
  have hw : ∀ i ∈ U, 0 ≤ massAt i := fun i _ => by unfold massAt; positivity
  have a := from_ink U massAt abscissa (price isThree K β) hw
  exact ⟨a.1,a.2,h U massAt abscissa (price isThree K β) hw hp B hb⟩

local instance : Fact (Nat.Prime 59) := ⟨by decide +kernel⟩

theorem nine : sextic (9 : ZMod 59) = 0 ∧
    left (9 : ZMod 59) = 13 ∧ right (9 : ZMod 59) = 4 ∧ third (9 : ZMod 59) = 42 ∧
    triple (13 : ZMod 59) 4 42 := by
  unfold triple
  decide +kernel

#print axioms same_mask
#print axioms same_price
#print axioms at_six
#print axioms two_turns
#print axioms sextic_fit
#print axioms nine
end FieldTarget.CylinderThesis.Differences
