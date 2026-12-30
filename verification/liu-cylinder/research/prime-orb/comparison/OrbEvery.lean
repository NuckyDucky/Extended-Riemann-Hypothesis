import OrbLift
import OrbInteger

/-!
# Integer separators at every positive width

The rate in the column count can be any 1/E strictly below the
original 1/D. The price is a larger height exponent. Individual
members of the list use arbitrary legal hidden widths.
-/
noncomputable section
namespace PrimeOrb.Every
open Filter FieldTarget FieldTarget.CylinderTest PrimeOrb.Product

set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
variable {C D E w q B a b : ℕ}

/-- The unused fraction of the count pays for all diagonal tail rows. -/
theorem room (hd : 0 < D) (he : D < E) (hw : 0 < w)
    (lo : 2*D*E*w ≤ q) :
    q/w * (w/E) + 2*(q%w) ≤ q/D := by
  have pe := hd.trans he
  have large : 2*D*E ≤ q/w := (Nat.le_div_iff_mul_le hw).mpr lo
  have gap : 2*D*E + q/w*D ≤ q/w*E := by
    have v := Nat.mul_le_mul_left (q/w) (show D+1 ≤ E from he)
    rw [Nat.mul_succ] at v
    omega
  have x := Nat.mul_le_mul_right w gap
  have y := Nat.mul_le_mul_left (q/w*D) (Nat.div_mul_le_self w E)
  have z := Nat.mul_le_mul_left (2*D*E) (Nat.mod_lt q hw).le
  have u := Nat.mul_le_mul_right E (Nat.div_mul_le_self q w)
  apply (Nat.le_div_iff_mul_le hd).mpr
  apply Nat.le_of_mul_le_mul_right _ pe
  nlinarith only [x,y,z,u]

theorem transfer (good : Tests C D q)
    (count : q/w * (w/E) + 2*(q%w) ≤ q/D)
    (fee : cost q (C*q) ≤ cost w (B*w)) : Tests B E w := by
  by_contra bad
  have p := offer_add (product_count (from_bad bad fee) (q/w)) (tail (q%w) _)
  rw [Nat.div_add_mod' q w] at p
  exact impossible good count le_rfl p

theorem pull (hd : 0 < D) (he : D < E) (hw : 0 < w)
    (lo : 2*D*E*w ≤ q) (good : Tests C D q) :
    ∃ B, B*w ≤ 2*(C+6)*q ∧ Tests B E w := by
  have pe := hd.trans he
  have wq : w ≤ q := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*D*E)).trans lo
  have upper : (q/w+1)*w ≤ 2*q := by
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self q w
    omega
  have lower : q ≤ (q/w+1)*w := by
    rw [Nat.succ_mul]
    have := Nat.div_add_mod' q w
    have := Nat.mod_lt q hw
    omega
  refine ⟨(C+6)*(q/w+1),?_,transfer good (room hd he hw lo) ?_⟩
  · nlinarith only [Nat.mul_le_mul_left (C+6) upper]
  · unfold cost
    nlinarith only [Nat.mul_le_mul_left (C+6) lower,Nat.zero_le w]

def Uniform (a b E : ℕ) : Prop :=
  ∃ K : ℕ, ∀ w : ℕ, 0 < w → ∃ B : ℕ, (B*w)^b ≤ K*w^a ∧
    Tests B E w ∧ ¬ RootedPrice.Fit (B+5) E w

theorem spread (hd : 0 < D) (he : D < E)
    (h : ∀ᶠ Y : ℕ in atTop, ∃ q, Y ≤ q ∧ q^b ≤ Y^a ∧ Tests C D q) :
    Uniform a b E := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp h
  let L := max u (2*D*E)
  refine ⟨(2*(C+6))^b*L^a,?_⟩
  intro w hw
  obtain ⟨q,lo,hi,test⟩ := hu (L*w)
    ((le_max_left _ _).trans (Nat.le_mul_of_pos_right L hw))
  have large := (Nat.mul_le_mul_right w (le_max_right u (2*D*E))).trans lo
  obtain ⟨B,bound,ok⟩ := pull hd he hw large test
  refine ⟨B,?_,ok,blocks hw ok⟩
  calc
    _ ≤ (2*(C+6)*q)^b := Nat.pow_le_pow_left bound b
    _ = (2*(C+6))^b*q^b := mul_pow _ _ _
    _ ≤ (2*(C+6))^b*(L*w)^a := Nat.mul_le_mul_left _ hi
    _ = _ := by rw [mul_pow L w, mul_assoc]

theorem rational :
    ∃ D : ℕ, 0 < D ∧ ∀ E : ℕ, D < E → ∀ a b : ℕ, 1015*b < 187*a → Uniform a b E := by
  obtain ⟨C,D,J,hd,_,h⟩ := Integer.rational
  refine ⟨D,hd,?_⟩
  intro E he a b ratio
  apply spread (C := C) hd he
  filter_upwards [h a b ratio] with Y hit
  obtain ⟨k,_,ok,lo,hi⟩ := hit 0
  exact ⟨_,lo,hi,ok⟩

theorem seventh : ∃ E : ℕ, 0 < E ∧ Uniform 38 7 E := by
  obtain ⟨D,hd,h⟩ := rational
  exact ⟨D+1,by omega,h _ (by omega) _ _ (by decide)⟩

end PrimeOrb.Every
end
#print axioms PrimeOrb.Every.room
#print axioms PrimeOrb.Every.transfer
#print axioms PrimeOrb.Every.pull
#print axioms PrimeOrb.Every.spread
#print axioms PrimeOrb.Every.rational
#print axioms PrimeOrb.Every.seventh
