import GreenFieldTransfer
import GreenInsideSquare

/-! Compare the two history-dependent contrasts to the *same* Gaussian.
The scales convert units. The two signed losses cannot be independently assigned. -/
noncomputable section
namespace GreenFieldLoss
open PrimeHorn FieldTarget GreenInsideClasses GreenInsideMean GreenInsideChoice
open GreenInsideRead GreenSignedError GreenInsideRoute Real Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable (P : PlaceChoices) (u v : ℝ)

def left (n : ℕ) := GreenSignedError.signed (GreenInsideSquare.marked P 1 u v n)
def right (m : ℕ) := -GreenSignedError.signed (GreenInsideSquare.marked P (-1) u v m)

theorem both {κ δ u : ℝ} (h : GreenInsideTransfer.Test P κ δ u) (n m : ℕ) :
    let v := (1+δ)*u
    exp (κ*u) < left P u v n ∧ exp (κ*u) < right P u v m := by
  intro v
  have he := difference P u v
  rw [bill,(contrasts P u v).1,(contrasts P u v).2] at he
  have ha : exp (κ*u) < advantage P u v := h.1
  have hm := lt_min_iff.mp (show 2 * exp (κ*u) <
      min (2 * (I P 1 u v - C P 1 u v)) (2 * (C P (-1) u v - I P (-1) u v)) by
    rw [he]; linarith)
  rw [left,right,(GreenInsideSquare.signed_read P (Or.inl rfl) u v n).2,
    (GreenInsideSquare.signed_read P (Or.inr rfl) u v m).2]
  constructor <;> linarith only [hm.1,hm.2]

def loss₁ (x D : ℝ) (n k : ℕ) := delta (layer x n) (layer (-D) k)
def loss₂ (y D : ℝ) (m k : ℕ) := delta (layer y m) (layer (D/2) k)

theorem shared (x y D : ℝ) (n m k : ℕ) :
    loss₁ x D n k + 2*loss₂ y D m k = x + 2*y := by
  rw [loss₁,loss₂,exact_delta,exact_delta]
  ring

theorem pay (A D x y B : ℝ) (n m k : ℕ) :
    B ≤ A + GreenInsideMarked.bonus (layer D k) ↔
      loss₁ x D n k ≤ A+x-B ∨ loss₂ y D m k ≤ A+y-B := by
  rw [GreenInsideMarked.recover,← max_add_add_left,le_max_iff,loss₁,loss₂,exact_delta,exact_delta]
  constructor <;> rintro (h|h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

theorem local_payment {κ δ u : ℝ} (ht : GreenInsideTransfer.Test P κ δ u)
    (A D B a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n m k : ℕ)
    (he : let v := (1+δ)*u
          loss₁ (a * left P u v n) D n k ≤ A + a*exp (κ*u) - B ∨
          loss₂ (b * right P u v m) D m k ≤ A + b*exp (κ*u) - B) :
    B ≤ A + GreenInsideMarked.bonus (layer D k) := by
  let v := (1+δ)*u
  refine (pay A D (a * left P u v n) (b * right P u v m) B n m k).mpr ?_
  obtain ⟨hl,hr⟩ := both P ht n m
  rcases he with e|e
  · left
    exact e.trans (by exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl.le ha)) le_rfl)
  · right
    exact e.trans (by exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr.le hb)) le_rfl)

theorem windows {q J t : ℕ} {κ c lo hi L ℓ : ℝ}
    (hs : GreenReinforced.Strong P q J t κ)
    (payable :
      let b := q^t
      let M := b^J
      let T := log (Xval b M)
      let read := fun w => AxisGaussian.read w (log q) (c*T) T ((log b/8)/2)
      let B := log q/2 + 18*((b:ℝ)/M)
      ∀ z : ℝ, lo*T ≤ z → z+L ≤ hi*T →
        ∃ x, z ≤ x ∧ x+ℓ ≤ z+L ∧ ∀ r ∈ Set.Icc x (x+ℓ),
          r ∈ Set.Icc 0 (log b) ∧
          let u := T-r
          let v := (1+GreenInsideInner.width J)*u
          let D := read contrast r
          let A := read (total P) r
          ∃ (a d : ℝ) (n m k : ℕ), 0 ≤ a ∧ 0 ≤ d ∧
            (loss₁ (a * left P u v n) D n k ≤ A+a*exp (κ*u)-B ∨
             loss₂ (d * right P u v m) D m k ≤ A+d*exp (κ*u)-B)) :
    Windows P q (q^t) J c lo hi L ℓ := by
  apply (GreenInsideMarked.windows P q (q^t) J c lo hi L ℓ (fun _ => 0)).mpr
  intro M T read z hz he
  obtain ⟨x,hx,hw,h⟩ := payable z hz he
  refine ⟨x,hx,hw,fun r hr => ?_⟩
  obtain ⟨hs',a,d,n,m,k,ha,hd,hpay⟩ := h r hr
  rw [GreenInsideMarked.recover,← GreenInsideMarked.recover _ k]
  exact local_payment P (hs.1 r hs').1 _ _ _ a d ha hd n m k hpay

#print axioms both
#print axioms shared
#print axioms pay
#print axioms local_payment
#print axioms windows
end GreenFieldLoss
