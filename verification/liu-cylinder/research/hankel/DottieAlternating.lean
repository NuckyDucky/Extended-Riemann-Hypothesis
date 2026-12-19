import DottieDimensions
import DottieLobes

/-!
At the Dottie setting each sine half wave supplies a family.
The sign of the transverse relation alternates with its index.
-/
noncomputable section
namespace FieldTarget.Spire.Lobes
open Real Set Radial SuperZeta.Dottie

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def face (n : ℕ) (t : ℝ) (v : V) : State V :=
  ⟨dir n * lift n t, lift n t,v⟩

omit [AddCommGroup V] [Module ℝ V] in
theorem radius (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (π/4) (π/2))
    (p : V → ℝ) (v : V) (hv : p v = angle n t ^ 2 - lift n t ^ 2) :
    rad p (face n t v) = angle n t := by
  have hr := angle_pos n (show 0 < t by linarith [ht.1,pi_pos])
  simp only [rad,face,mul_pow,dir_sq,one_mul,hv]
  rw [show lift n t ^ 2 + (angle n t ^ 2 - lift n t ^ 2) = angle n t ^ 2 by ring,
    Real.sqrt_sq hr.le]

theorem single (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (π/4) (π/2))
    (p : V → ℝ) (v : V) (hv : p v = angle n t ^ 2 - lift n t ^ 2) :
    T (value n t) p (face n t v) = face n t (dir n • v) := by
  have hr := angle_pos n (show 0 < t by linarith [ht.1,pi_pos])
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < t by linarith [ht.1,pi_pos])
    (by linarith [ht.2,pi_pos])
  have hm : value n t * exp (lift n t) = angle n t / sin t := by
    rw [value,mul_assoc,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne',mul_one]
  have hg : mult (value n t) p (face n t v) = dir n := by
    rw [mult,radius n ht p v hv]
    change value n t * exp (lift n t) * _ = _
    rw [hm,show sin (angle n t) = dir n * sin t from Real.sin_add_nat_mul_pi t n]
    field_simp
  rw [T,radius n ht p v hv,hg]
  simp only [face,hm,show cos (angle n t) = dir n * cos t from Real.cos_add_nat_mul_pi t n,
    ← mul_assoc (dir n) (dir n),← sq (dir n),dir_sq,one_mul]
  simp only [lift]
  congr 1
  ring

theorem paired (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (π/4) (π/2))
    (p : V → ℝ) (hp : ∀ v, p (dir n • v) = p v) (v : V)
    (hv : p v = angle n t ^ 2 - lift n t ^ 2) :
    let z := (face n t v,face n t (dir n • v))
    pair (value n t) p z = z := by
  dsimp only [pair]
  rw [single n ht p v hv,single n ht p _ ((hp v).trans hv),
    smul_smul,← sq,dir_sq,one_smul]

theorem every_lobe {d : ℝ} (hd : d ∈ Ioo 0 (π/2)) (he : d = cos d) (n : ℕ) :
    ∃ t ∈ Ioo (π/4) (π/2), value n t = height d ∧ 0 < angle n t ^ 2 - lift n t ^ 2 ∧
      ∀ v : ℝ × ℝ, xy v = angle n t ^ 2 - lift n t ^ 2 →
        let a := face n t v
        let b := face n t (dir n • v)
        let z := unframe (height d) a b
        step (param (height d)) z = z ∧ frame (height d) z = (a,b) ∧
        rad xy (frame (height d) z).1 = angle n t ∧ ¬plane z.1 := by
  obtain ⟨t,ht,hy⟩ := angle_exists_each hd he n
  have hw := width n ht
  refine ⟨t,ht,hy,hw,?_⟩
  intro v hv a b z
  have hp : ∀ u, xy (dir n • u) = xy u := by
    intro u
    simp [xy,mul_pow,dir_sq]
  have h := paired n ht xy hp v hv
  rw [hy] at h
  have hY : 0 < height d := by rw [(dottie_fixed_multiplier hd he).2.2];positivity
  have hf : frame (height d) z = (a,b) := right_inverse hY.ne' _ _
  refine ⟨realize hY.ne' a b h,hf,?_,?_⟩
  · rw [hf]
    exact radius n ht xy _ hv
  · intro e
    have ez : (frame (height d) z).1.t = 0 := by simp [frame,left,e.1,e.2]
    rw [hf] at ez
    change v = 0 at ez
    rw [ez] at hv
    have h₀ : xy 0 = 0 := by simp [xy]
    linarith

#print axioms paired
#print axioms every_lobe
end FieldTarget.Spire.Lobes
