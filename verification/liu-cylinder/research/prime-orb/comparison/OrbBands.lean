import OrbSpacing

/-!
# From intervals before division to intervals after division

A uniform block of even patch inputs gives a whole block of integer
widths, with room for both endpoints and the common divisor. The
logarithmic estimate uses only natural number inequalities.
-/
namespace PrimeOrb.Bands
open Filter
set_option maxHeartbeats 1300000
set_option maxRecDepth 5800
variable {L U J k n t X Y a b R : ℕ}

theorem exact_index (hj : 2 ≤ J) :
    2*((t*J+1)/2)/J = t := by
  have hj' : 0 < J := by omega
  have a : t ≤ 2*((t*J+1)/2)/J :=
    (Nat.le_div_iff_mul_le hj').mpr (by omega)
  have b : 2*((t*J+1)/2)/J < t+1 := by
    rw [Nat.div_lt_iff_lt_mul hj',Nat.succ_mul t J]
    omega
  omega

def first (k J : ℕ) := 2^(k+1)/J+1

theorem first_above (hj : 0 < J) : 2^(k+1) < first k J * J := by
  unfold first
  rw [Nat.succ_mul]
  have := Nat.div_add_mod' (2^(k+1)) J
  have := Nat.mod_lt (2^(k+1)) hj
  omega

theorem last_below (size : J ≤ 2^(k+1)) :
    (2^n * first k J)*J ≤ 2^(k+n+2) := by
  rw [mul_assoc,first,Nat.succ_mul]
  calc
    _ ≤ 2^n * (2^(k+1)+2^(k+1)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.div_mul_le_self _ _) size)
    _ = _ := by
      rw [← mul_two,← pow_succ,← pow_add]
      congr 1
      omega

theorem recover {P : ℕ → Prop} (hj : 2 ≤ J) (size : J ≤ 2^(k+1))
    (h : ∀ w, 2^k ≤ w → w ≤ 2^(k+n+1) → P (2*w/J))
    (lo : first k J ≤ t) (hi : t ≤ 2^n*first k J) : P t := by
  have fromLeft := (first_above (k := k) (by omega : 0 < J)).trans_le
    (Nat.mul_le_mul_right J lo)
  have fromRight := (Nat.mul_le_mul_right J hi).trans (last_below size)
  rw [pow_succ] at fromLeft
  rw [show k+n+2 = (k+n+1)+1 by omega,pow_succ] at fromRight
  have ok := h ((t*J+1)/2) (by omega) (by omega)
  rwa [exact_index hj] at ok

theorem expense (hL : 0 < L) (ratio : U*b < L*a)
    (late : U*b*L + L*J*a ≤ X) (up : L*R ≤ X+L) (bound : k ≤ U*R) :
    k*b + J*a ≤ X*a := by
  apply Nat.le_of_mul_le_mul_left _ hL
  calc
    _ ≤ L * (U*R*b + J*a) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right b bound) _)
    _ = U*b*(L*R) + L*J*a := by ring
    _ ≤ U*b*(X+L) + L*J*a := Nat.add_le_add_right (Nat.mul_le_mul_left _ up) _
    _ = U*b*X + (U*b*L + L*J*a) := by ring
    _ ≤ U*b*X + X := Nat.add_le_add_left late _
    _ = (U*b+1)*X := by ring
    _ ≤ L*a*X := Nat.mul_le_mul_right X ratio
    _ = _ := by ring

def Frequent (P : ℕ → Prop) (J L U n : ℕ) : Prop :=
  ∀ᶠ R : ℕ in atTop, ∃ k, L*R ≤ k ∧ k+n+2 ≤ U*R ∧
    ∀ w, 2^k ≤ w → w ≤ 2^(k+n+1) → P (2*w/J)

def Intervals (P : ℕ → Prop) (a b n : ℕ) : Prop :=
  ∀ᶠ Y : ℕ in atTop, ∃ q, Y ≤ q ∧ (2^n*q)^b ≤ Y^a ∧
    ∀ t, q ≤ t → t ≤ 2^n*q → P t

theorem transfer {P : ℕ → Prop} (hL : 0 < L) (hj : 2 ≤ J)
    (ratio : U*b < L*a) (hits : Frequent P J L U n) :
    Intervals P a b n := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hits
  let E := U*b*L + L*J*a
  have hJ : 0 < J := by omega
  unfold Intervals
  filter_upwards [eventually_ge_atTop (2^(m*L+E+J)), eventually_gt_atTop 0] with Y hY hy
  let X := Nat.log 2 (Y*J)
  have hx : m*L+E+J ≤ X :=
    Nat.le_log_of_pow_le (by decide) (hY.trans (Nat.le_mul_of_pos_right _ hJ))
  let R := X/L+1
  have hR : m ≤ R :=
    ((Nat.le_div_iff_mul_le hL).mpr (by omega : m*L ≤ X)).trans (Nat.le_succ _)
  have hT : X < L*R := by
    unfold R
    rw [Nat.mul_succ]
    have := Nat.div_add_mod X L
    have := Nat.mod_lt X hL
    omega
  have up : L*R ≤ X+L := by
    unfold R
    rw [Nat.mul_succ]
    rw [Nat.mul_comm L]
    exact Nat.add_le_add_right (Nat.div_mul_le_self X L) _
  obtain ⟨k,lo,hi,pk⟩ := hm _ hR
  have size : J ≤ 2^(k+1) := (show J ≤ k+1 by omega).trans Nat.lt_two_pow_self.le
  have floor : 2^X ≤ Y*J := Nat.pow_log_le_self 2 (Nat.mul_pos hy hJ).ne'
  refine ⟨first k J,?_,?_,fun t l h => recover hj size pk l h⟩
  · apply Nat.le_of_mul_le_mul_right _ hJ
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Y*J)).le.trans
      ((Nat.pow_le_pow_right (by decide) (by change X+1 ≤ k+1; omega)).trans
        (first_above hJ).le)
  · have r : 2^n*first k J ≤ 2^(k+n+2)/J :=
      (Nat.le_div_iff_mul_le hJ).mpr (last_below size)
    exact (Nat.pow_le_pow_left r b).trans (Spacing.power hJ
      (expense hL ratio (by change E ≤ X; omega) up hi) floor)

end PrimeOrb.Bands
#print axioms PrimeOrb.Bands.exact_index
#print axioms PrimeOrb.Bands.recover
#print axioms PrimeOrb.Bands.expense
#print axioms PrimeOrb.Bands.transfer
