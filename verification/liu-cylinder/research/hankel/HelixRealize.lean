import HelixShape

/-! Realizing all possible residual signs away from the measured primes. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners

theorem principal59 : Principal 59 := by
  have hp := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 59)
  exact principal_balance hp (by decide) (by decide) (x:=5) (y:=2) (by norm_num [A])

theorem powers59 {m : ℤ} (hm : ¬59 ∣ m) (k : ℕ) :
    mass (59^k*m) = ((k:ℤ)+1)*mass m ∧ diff (59^k*m) = ((k:ℤ)+1)*diff m := by
  obtain ⟨hd,hh⟩ := rays (by decide) (from_principal principal59) hm k
  have a : S3Windows.paint S3Windows.e = -2 := by decide
  have b : S3Windows.parity S3Windows.e = 1 := by decide
  exact ⟨by simpa [heightAt,b] using hh,by simpa [traceAt,a] using hd⟩

theorem realize_shape {ps : List ℕ} (hi : independent ps) {b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    ∃ m : ℤ, 0 < m ∧ free ps m ∧ mass m = 2*(b:ℤ)*c ∧ diff m = 2*(b:ℤ)*chi c := by
  obtain ⟨q,hq,hp,ht⟩ := unbounded_turns (ps.prod + 59)
  have hq' := Nat.prime_iff_prime_int.mp hp
  let m : ℤ := (q:ℤ)^(c-1)
  have hfree : ∀ p : ℕ, Nat.Prime p → p < q → ¬ (p:ℤ) ∣ m := by
    intro p h hlt hd
    have hv := (Nat.prime_iff_prime_int.mp h).dvd_of_dvd_pow hd
    have := ((Nat.dvd_prime hp).mp (by exact_mod_cast hv : p ∣ q)).resolve_left h.ne_one
    omega
  have h1 : mass m = 2*(c:ℤ) := by
    have h := mass_ray hq'.ne_zero ht hq'.not_dvd_one (c-1)
    rw [mul_one,one_read.2] at h
    unfold m
    omega
  have h2 : diff m = 2*chi c := by
    have h := ray hq'.ne_zero ht hq'.not_dvd_one (c-1)
    rw [mul_one,one_read.1,←chi_succ,Nat.sub_add_cancel hc,mul_comm] at h
    exact h
  obtain ⟨mh,dh⟩ := powers59 (m:=m) (hfree 59 (by decide) (by omega)) (b-1)
  have hm : 0 < m := pow_pos (by exact_mod_cast hp.pos) _
  have hcast : (((b-1:ℕ):ℤ)+1) = b := by omega
  refine ⟨59^(b-1)*m,mul_pos (by positivity) hm,?_,?_,?_⟩
  · intro p hp' hd
    have hw := (member hi hp').1
    rcases (Nat.prime_iff_prime_int.mp hw).dvd_or_dvd hd with hl|hr
    · exact (fresh hi).1 p hp' ((Nat.prime_iff_prime_int.mp hw).dvd_of_dvd_pow hl)
    · have := Nat.le_of_dvd (product_pos hi) (List.dvd_prod hp')
      exact hfree p hw (by omega) hr
  · rw [mh,h1,hcast];ring
  · rw [dh,h2,hcast];ring

theorem colors_iff {ps : List ℕ} (hi : independent ps) {u : ℕ} (hu : 0 < u) (s : ℤ) :
    (∃ m : ℤ, 0 < m ∧ free ps m ∧ mass m = 2*(u:ℤ) ∧ diff m = s) ↔
    ∃ b c : ℕ, b*c = u ∧ 2*(b:ℤ)*chi c = s := by
  constructor
  · rintro ⟨m,hm,_,h₁,h₂⟩
    obtain ⟨b,c,hb,hc⟩ := all_shapes m hm
    refine ⟨b,c,?_,hc.symm.trans h₂⟩
    have : (b:ℤ)*c = u := by linarith
    exact_mod_cast this
  · rintro ⟨b,c,rfl,rfl⟩
    obtain ⟨m,hm,hf,h₁,h₂⟩ := realize_shape hi (b:=b) (c:=c)
      (Nat.pos_of_mul_pos_right hu) (Nat.pos_of_mul_pos_left hu)
    exact ⟨m,hm,hf,by rw [h₁,Nat.cast_mul,mul_assoc],h₂⟩

#print axioms powers59
#print axioms realize_shape
#print axioms colors_iff
end FieldTarget.CylinderThesis.Ellipse.Corners
