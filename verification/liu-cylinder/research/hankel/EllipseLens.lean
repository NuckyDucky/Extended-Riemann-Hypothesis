import EllipseRead
import EllipseCurvature

/-!
An all-level reading from a single ellipse. At a prime power, choose a
multiplier from {2,3} using just parity. There is then no preceding term.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open S3Windows

def byBend (q n : ℤ) := decode (bend q n) (reps A n + neighbors q n)
def multiplier (n : ℤ) : ℤ := if 2 ∣ n then 3 else 2
def sample (n : ℤ) := reps A (multiplier n*n)
def bySample (n : ℤ) := decode (2*reps A n - sample n) (reps A n + sample n)

theorem bend_eq {q : ℤ} (hq : q ≠ 0) (h : Balance q) (n : ℤ) :
    byBend q n = byCounts n := by
  obtain ⟨_,h₁,h₂⟩ := curvature hq h n
  have hs : 0 < 2*diff n ↔ 0 < diff n := by omega
  simp only [byBend,byCounts,h₁,h₂,decode,hs]

theorem multiplier_ok (n : ℤ) : multiplier n ≠ 0 ∧ Balance (multiplier n) := by
  unfold multiplier
  split
  · exact ⟨by decide,three_balance⟩
  · exact ⟨by decide,two_balance⟩

theorem multiplier_away {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    ¬ multiplier ((p:ℤ)^k) ∣ (p:ℤ)^k := by
  unfold multiplier
  split
  · next h =>
    have h₂ : Prime (2:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 2)
    have h₃ : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)
    intro h'
    have hd : 2 ∣ p := by exact_mod_cast h₂.dvd_of_dvd_pow h
    have ht : 3 ∣ p := by exact_mod_cast h₃.dvd_of_dvd_pow h'
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp hd
    have hf := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp ht
    omega
  · assumption

theorem sample_eq {n : ℤ} (hn : ¬ multiplier n ∣ n) :
    bySample n = byCounts n ∧ sample n = 2*reps B n := by
  obtain ⟨hq, h⟩ := multiplier_ok n
  constructor
  · simpa [byBend,bend,neighbors,previous,hn,bySample,sample] using bend_eq hq h n
  · exact (two_samples hq h hn).1

theorem sample_histogram {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 23) (k : ℕ) (c : G) :
    hits (bySample ((p:ℤ)^k)) c = hits (power (byCylinder p) k) c := by
  have hb := every_level (pow_pos hp.pos k)
  rw [Nat.cast_pow] at hb
  rw [(sample_eq (multiplier_away hp k)).1,←hb,full_histogram hp h]

theorem sample_identity {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 23) (k : ℕ) :
    power (byCylinder p) k = e ↔ sample ((p:ℤ)^k) < 2*reps A ((p:ℤ)^k) := by
  rw [identity_sign hp h,(sample_eq (multiplier_away hp k)).2]
  omega

theorem choose_picture {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    (picture (multiplier ((p:ℤ)^k)) ((p:ℤ)^k) 0 3).imJ = (d ((p:ℤ)^k))^3 := by
  obtain ⟨h₁,h₂⟩ := multiplier_ok ((p:ℤ)^k)
  exact (measure h₁ h₂ (multiplier_away hp k)).2

#print axioms bend_eq
#print axioms multiplier_away
#print axioms sample_eq
#print axioms sample_histogram
#print axioms sample_identity
#print axioms choose_picture
end FieldTarget.CylinderThesis.Ellipse
