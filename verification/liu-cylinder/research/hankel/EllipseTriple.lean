import EllipseCycle
import Mathlib.Data.Nat.Prime.Int

/-!
At 3 the same transfer has a different geometry. The switch on the two
forms is (x,y) ↦ (3y,x). Its square is homothety by 3. The second image
on each shell accounts for the other congruence class.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open Set

def flip (v : Grid) : Grid := (3*v.2,v.1)
def mirror (v : Grid) : Grid := (-3*v.2-v.1,v.1)
def turn (v : Grid) : Grid := (v.1+2*v.2,v.1-v.2)

theorem flip_flip (v : Grid) : flip (flip v) = scale 3 v := rfl
theorem A_flip (v : Grid) : A (flip v) = 3 * B v := by simp [A,B,flip];ring
theorem B_flip (v : Grid) : B (flip v) = 3 * A v := by simp [A,B,flip];ring
theorem A_mirror (v : Grid) : A (mirror v) = 3 * B v := by simp [A,B,mirror];ring
theorem B_turn (v : Grid) : B (turn v) = 3 * B v := by simp [turn,B];ring

theorem flip_inj : Function.Injective flip := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simp [flip] at h ⊢
  omega
theorem mirror_inj : Function.Injective mirror := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simp [mirror] at h ⊢
  omega
theorem turn_inj : Function.Injective turn := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simp [turn] at h ⊢
  omega

theorem flip_image {Q P : Grid → ℤ} (hp : ∀ v, Q (flip v) = 3 * P v) (v : Grid) (n : ℤ) :
    v ∈ flip '' shell P n ↔ Q v = 3*n ∧ 3 ∣ v.1 := by
  constructor
  · rintro ⟨p,(e : P p = n),rfl⟩
    exact ⟨by rw [hp,e],⟨p.2,rfl⟩⟩
  · rintro ⟨he,⟨x,hx⟩⟩
    have h : flip (v.2,x) = v := Prod.ext hx.symm rfl
    refine ⟨(v.2,x),?_,h⟩
    change P (v.2,x) = n
    have hh := hp (v.2,x)
    rw [h,he] at hh
    omega

theorem mirror_image (v : Grid) (n : ℤ) :
    v ∈ mirror '' shell B n ↔ A v = 3*n ∧ 3 ∣ v.1 + v.2 := by
  constructor
  · rintro ⟨p,(e : B p = n),rfl⟩
    exact ⟨by rw [A_mirror,e],⟨-p.2,by simp [mirror]⟩⟩
  · rintro ⟨he,⟨x,hx⟩⟩
    have h : mirror (v.2,-x) = v := Prod.ext (by simp only [mirror]; omega) rfl
    refine ⟨(v.2,-x),?_,h⟩
    change B (v.2,-x) = n
    have hh := A_mirror (v.2,-x)
    rw [h,he] at hh
    omega

theorem turn_image (v : Grid) (n : ℤ) :
    v ∈ turn '' shell B n ↔ B v = 3*n ∧ 3 ∣ v.1 - v.2 := by
  constructor
  · rintro ⟨p,(e : B p = n),rfl⟩
    exact ⟨by rw [B_turn,e],⟨p.2,by simp only [turn];ring⟩⟩
  · rintro ⟨he,⟨x,hx⟩⟩
    have h : turn (v.2+x,x) = v := by apply Prod.ext <;> simp only [turn] <;> omega
    refine ⟨(v.2+x,x),?_,h⟩
    change B (v.2+x,x) = n
    have hh := B_turn (v.2+x,x)
    rw [h,he] at hh
    omega

theorem tripleA (n : ℤ) : (flip '' shell B n) ∪ (mirror '' shell B n) = shell A (3*n) := by
  ext v
  rw [mem_union,flip_image A_flip,mirror_image]
  change _ ↔ A v = 3*n
  refine ⟨by tauto,fun h => ?_⟩
  have hd : (3:ℤ) ∣ v.1*(v.1+v.2) := by
    refine ⟨n-2*v.2^2,?_⟩
    unfold A at h
    linear_combination h
  exact (Int.prime_three.dvd_mul.mp hd).imp (And.intro h) (And.intro h)

theorem tripleB (n : ℤ) : (flip '' shell A n) ∪ (turn '' shell B n) = shell B (3*n) := by
  ext v
  rw [mem_union,flip_image B_flip,turn_image]
  change _ ↔ B v = 3*n
  refine ⟨by tauto,fun h => ?_⟩
  have hd : (3:ℤ) ∣ v.1*(v.1-v.2) := by
    refine ⟨v.1^2+v.2^2-n,?_⟩
    unfold B at h
    linear_combination -h
  exact (Int.prime_three.dvd_mul.mp hd).imp (And.intro h) (And.intro h)

theorem overlap3A (n : ℤ) :
    (flip '' shell B n) ∩ (mirror '' shell B n) = common 3 A n := by
  ext v
  rw [mem_inter_iff,flip_image A_flip,mirror_image]
  simp only [common,mem_ofPred_eq]
  omega

theorem overlap3B (n : ℤ) :
    (flip '' shell A n) ∩ (turn '' shell B n) = common 3 B n := by
  ext v
  rw [mem_inter_iff,flip_image B_flip,turn_image]
  simp only [common,mem_ofPred_eq]
  omega

theorem three_balance : Balance 3 := by
  intro n
  exact ⟨count_images flip mirror _ _ _ _ flip_inj mirror_inj (finB n) (finB n)
      (tripleA n) (overlap3A n),
    count_images flip turn _ _ _ _ flip_inj turn_inj (finA n) (finB n)
      (tripleB n) (overlap3B n)⟩

theorem at_three (n : ℤ) :
    diff n + diff (3*n) + diff (9*n) = 0 ∧ diff (27*n) = diff n := by
  exact ⟨three_sum (by decide) three_balance n,returns (by decide) three_balance n⟩

#print axioms flip_flip
#print axioms tripleA
#print axioms tripleB
#print axioms three_balance
#print axioms at_three
end FieldTarget.CylinderThesis.Ellipse
