import HelixCorners
import EllipseInert
import HelixTracePopulation
import Mathlib.Tactic

/-! Two different sums of actual A-counts coincide on all binary visits to
the four selected axes and separate at the multiplier 116. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Trade29

theorem axes : independent [2,3,13,29] := by
  have h : Prime (13:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 13)
  have hb : Balance 13 := other_balance (x:=2) (y:=1) h (by decide) (by decide) (by decide)
  obtain ⟨_,_,_,_,_,_,hc⟩ := Corners.Census.axes_2_3_29
  exact ⟨by decide,two_balance,by decide,by decide,three_balance,by decide,
    by decide,hb,by decide,hc⟩

def level (a b c d : ℕ) : ℤ := 2^a*(3^b*(13^c*29^d))
def m4 (a b c d : ℕ) : ℤ := ((a:ℤ)+1)*((b:ℤ)+1)*((c:ℤ)+1)*((d:ℤ)+1)*2
def d4 (a b c d : ℕ) : ℤ :=
  Corners.wave a * Corners.wave b * Corners.wave c * Corners.wave d * 2
def first (a b c d : ℕ) : ℤ := (m4 a b c d + 2*d4 a b c d) / 3
def second (a b c d : ℕ) : ℤ := (m4 a b c d - d4 a b c d) / 3

theorem read (a b c d : ℕ) :
    reps A (level a b c d) = first a b c d ∧
    reps B (level a b c d) = second a b c d := by
  have free : Corners.free [2,3,13,29] 1 := by
    intro p hp
    exact (Nat.prime_iff_prime_int.mp (Corners.member axes hp).1).not_dvd_one
  let e : Fin 4 → ℕ := ![a,b,c,d]
  obtain ⟨hd,hm⟩ := Corners.grid axes free e
  have h₁ : diff (level a b c d) = d4 a b c d := by
    simpa [Corners.scale, e, Fin.prod_univ_succ, level, d4, mul_assoc,
      diff, shell_one.1, shell_one.2] using hd
  have h₂ : mass (level a b c d) = m4 a b c d := by
    simpa [Corners.scale, e, Fin.prod_univ_succ, level, m4, mul_assoc,
      mass, shell_one.1, shell_one.2] using hm
  unfold diff at h₁
  unfold mass at h₂
  unfold first second
  constructor <;> omega

theorem starts :
    (reps A 12,reps B 12) = (4,4) ∧ (reps A 4901,reps B 4901) = (4,4) ∧
    (reps A 116,reps B 116) = (4,4) ∧ (reps A 507,reps B 507) = (4,4) := by
  have h (a b c d : ℕ) :
      (reps A (level a b c d),reps B (level a b c d)) =
      (first a b c d,second a b c d) := Prod.ext (read a b c d).1 (read a b c d).2
  exact ⟨(h 2 1 0 0).trans (by decide +kernel), (h 0 0 2 1).trans (by decide +kernel),
    (h 2 0 0 1).trans (by decide +kernel), (h 0 1 2 0).trans (by decide +kernel)⟩

theorem visits (a b c d : ℕ) :
    reps A (12*level a b c d) = first (a+2) (b+1) c d ∧
    reps A (4901*level a b c d) = first a b (c+2) (d+1) ∧
    reps A (116*level a b c d) = first (a+2) b c (d+1) ∧
    reps A (507*level a b c d) = first a (b+1) (c+2) d := by
  rw [show 12*level a b c d = level (a+2) (b+1) c d by simp only [level,pow_add]; ring,
    show 4901*level a b c d = level a b (c+2) (d+1) by simp only [level,pow_add]; ring,
    show 116*level a b c d = level (a+2) b c (d+1) by simp only [level,pow_add]; ring,
    show 507*level a b c d = level a (b+1) (c+2) d by simp only [level,pow_add]; ring]
  exact ⟨(read _ _ _ _).1,(read _ _ _ _).1,(read _ _ _ _).1,(read _ _ _ _).1⟩

theorem binary (i j k l : Bool) :
    let m := level i.toNat j.toNat k.toNat l.toNat
    reps A (12*m)+reps A (4901*m) = reps A (116*m)+reps A (507*m) := by
  dsimp only
  obtain ⟨a,b,c,d⟩ := visits i.toNat j.toNat k.toNat l.toNat
  rw [a,b,c,d]
  cases i <;> cases j <;> cases k <;> cases l <;> decide +kernel

theorem prime_bit {p v : ℕ} (hp : Nat.Prime p) (h : v ∣ p) :
    ∃ i : Bool, (v:ℤ) = (p:ℤ)^i.toNat := by
  rcases (Nat.dvd_prime hp).mp h with rfl|rfl
  · exact ⟨false,by simp⟩
  · exact ⟨true,by simp⟩

theorem every_divisor (m : ℕ) (hm : m ∣ 2262) :
    reps A (12*(m:ℤ))+reps A (4901*(m:ℤ)) = reps A (116*(m:ℤ))+reps A (507*(m:ℤ)) := by
  obtain ⟨a,r,ha,hr,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show m ∣ 2*(3*(13*29)) from hm)
  obtain ⟨b,s,hb,hs,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hr
  obtain ⟨c,d,hc,hd,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hs
  obtain ⟨i,hi⟩ := prime_bit (by decide) ha
  obtain ⟨j,hj⟩ := prime_bit (by decide) hb
  obtain ⟨k,hk⟩ := prime_bit (by decide) hc
  obtain ⟨l,hl⟩ := prime_bit (by decide) hd
  simpa only [level,Nat.cast_mul,hi,hj,hk,hl,Nat.cast_ofNat] using binary i j k l

theorem beyond :
    reps A (12*116)+reps A (4901*116) = 30 ∧
    reps A (116*116)+reps A (507*116) = 34 := by
  obtain ⟨a,b,c,d⟩ := visits 2 0 0 1
  rw [show level 2 0 0 1 = 116 by decide +kernel] at a b c d
  rw [a,b,c,d]
  decide +kernel

#print axioms read
#print axioms starts
#print axioms binary
#print axioms every_divisor
#print axioms beyond
end FieldTarget.CylinderThesis.Ellipse.Trade29
