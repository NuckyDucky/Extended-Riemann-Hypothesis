import HelixProfiles
import EllipsePrimeLaw

/-! The mass and the signed difference at a positive integer come from two
natural factors. Split primes contribute the first factor. Three-cycle
primes contribute the second, read modulo three. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners

def chi (c : ℕ) : ℤ := if c%3 = 0 then 0 else if c%3 = 1 then 1 else -1

theorem chi_mod (c : ℕ) : chi (c%3) = chi c := by simp [chi]

theorem chi_mul (a b : ℕ) : chi (a*b) = chi a * chi b := by
  have hv : ∀ i j : Fin 3, chi (i.val*j.val) = chi i.val * chi j.val := by decide
  rw [← chi_mod (a*b), Nat.mul_mod, chi_mod]
  simpa only [chi_mod] using hv ⟨a%3,by omega⟩ ⟨b%3,by omega⟩

theorem chi_succ (k : ℕ) : chi (k+1) = wave k := by
  unfold chi wave
  split_ifs <;> omega

def shape (n : ℤ) : Prop :=
  ∃ b c : ℕ, mass n = 2*(b:ℤ)*c ∧ diff n = 2*(b:ℤ)*chi c

theorem scale_shape {m n : ℤ} (h : shape m) (r : ℕ)
    (hm : mass n = (r:ℤ)*mass m) (hd : diff n = (r:ℤ)*diff m) : shape n := by
  obtain ⟨b,c,hb,hc⟩ := h
  refine ⟨r*b,c,?_,?_⟩
  · rw [hm,hb];push_cast;ring
  · rw [hd,hc];push_cast;ring

theorem turn_shape {m n : ℤ} (h : shape m) (r : ℕ)
    (hm : mass n = (r:ℤ)*mass m) (hd : diff n = chi r*diff m) : shape n := by
  obtain ⟨b,c,hb,hc⟩ := h
  refine ⟨b,r*c,?_,?_⟩
  · rw [hm,hb];push_cast;ring
  · rw [hd,hc,chi_mul];ring

theorem factor23 (k : ℕ) (m : ℤ) :
    mass (23^k*m) = mass m ∧ diff (23^k*m) = diff m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    simp only [mass,diff,(counts23 (23^k*m)).1,(counts23 (23^k*m)).2]
    exact ih

theorem shape_prime {p m : ℤ} (hp : Prime p) (hpos : 0 < p) (away : ¬p ∣ m)
    (h : shape m) (k : ℕ) : shape (p^k*m) := by
  by_cases hr : p ∣ 23
  · have he : p = 23 := by
      have h1 : (p.toNat:ℤ) ∣ (23:ℤ) := by simpa [Int.toNat_of_nonneg hpos.le] using hr
      have h2 : p ≠ 1 := fun hu => hp.not_dvd_one (by rw [hu])
      have := (Nat.dvd_prime (by decide : Nat.Prime 23)).mp (by exact_mod_cast h1 : p.toNat ∣ 23)
      omega
    subst p
    unfold shape at *
    rwa [(factor23 k m).1,(factor23 k m).2]
  obtain ⟨g,hg⟩ := exists_rule hp hpos hr
  obtain ⟨hd,hm⟩ := rays hp.ne_zero hg away k
  rcases joint_values g with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · apply scale_shape h (k+1)
    · simpa [heightAt,b] using hm
    · simpa [traceAt,a] using hd
  · apply scale_shape h (if 2 ∣ k then 1 else 0)
    · simpa [heightAt,b,alternate,apply_ite] using hm
    · simpa [traceAt,a,alternate,apply_ite] using hd
  · apply turn_shape h (k+1)
    · simpa [heightAt,b] using hm
    · simpa [traceAt,a,chi_succ,wave,wheel] using hd

/-- No assumption on splitting, primality or representation of the start. -/
theorem all_shapes (n : ℤ) (hn : 0 < n) : shape n := by
  by_cases hu : n = 1
  · subst n
    exact ⟨1,1,by norm_num [one_read.2],by norm_num [one_read.1,chi]⟩
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n.toNat ≠ 1 by omega)
  have hv := Nat.prime_iff_prime_int.mp hp
  have hgt : (1:ℤ) < p := by exact_mod_cast hp.one_lt
  have hd : (p:ℤ) ∣ n := by
    rw [← Int.toNat_of_nonneg hn.le]
    exact_mod_cast hpn
  have hm : FiniteMultiplicity (p:ℤ) n :=
    Int.finiteMultiplicity_iff.mpr ⟨by omega,hn.ne'⟩
  obtain ⟨m,he,ha⟩ := hm.exists_eq_pow_mul_and_not_dvd
  have hk : multiplicity (p:ℤ) n ≠ 0 := by
    intro h
    rw [h,pow_zero,one_mul] at he
    exact ha (he ▸ hd)
  have hpow := one_lt_pow₀ hgt hk
  have hpos : 0 < m := pos_of_mul_pos_right (he ▸ hn) (by omega : (0:ℤ) ≤ (p:ℤ)^multiplicity (p:ℤ) n)
  have hlt : m < n := by
    calc
      m < (p:ℤ)^multiplicity (p:ℤ) n * m := by nlinarith
      _ = n := he.symm
  have hs := shape_prime hv (by omega) ha (all_shapes m hpos) (multiplicity (p:ℤ) n)
  exact he.symm ▸ hs
termination_by n.toNat
decreasing_by omega

#print axioms chi_mul
#print axioms shape_prime
#print axioms all_shapes
end FieldTarget.CylinderThesis.Ellipse.Corners
