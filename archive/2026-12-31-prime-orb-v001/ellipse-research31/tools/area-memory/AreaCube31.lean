import AreaTags31

noncomputable section
namespace E31.PairedArea
open S3Windows FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product

theorem cube_coeff_gap {p e : ℕ} (hp : p.Prime) :
    coeff false (p^(e*3)) - coeff true (p^(e*3)) =
      (e:ℝ) * (coeff false p - coeff true p) := by
  by_cases h : p = 23
  · subst p
    have h1 (b : Bool) : coeff b 23 = 1 := by simpa using at_ramified b 1
    rw [at_ramified, at_ramified, h1, h1]
    ring
  obtain ⟨g,hg⟩ := regular hp h
  rw [(at_regular hp hg _).1,(at_regular hp hg _).2,
      (first_regular hp hg).1,(first_regular hp hg).2]
  have hx : e*3 % 3 = 0 := by omega
  rcases joint_values g with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;>
    norm_num [traceAt,heightAt,wheel,ha,hb,hx] <;> ring

theorem cube_prime_power {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    M 1 ((p^e)^3) 2 =
      2 * Real.log (↑(p^e : ℕ) : ℝ) * (Λ false p - Λ true p) := by
  let j := e*3-2
  have hj : e*3 = j+2 := by unfold j; omega
  have hd : 3 ∣ j+1+1 := by omega
  have hl : Λ false (p^(j+2)) = Λ true (p^(j+2)) := by
    have hh := power_delta hp (j+1)
    simp only [delta,one_mul,hd,not_true_eq_false,and_false,if_false] at hh
    exact sub_eq_zero.mp hh
  have hg := cube_coeff_gap (e := e) hp
  rw [hj] at hg
  rw [← pow_mul, hj, splitTwo, rowTwo_back false hp j, rowTwo_back true hp j,
    hl, prime_lam false hp, prime_lam true hp, Nat.cast_pow, Real.log_pow]
  linear_combination 2 * (Real.log p)^2 * hg

end E31.PairedArea

#print axioms E31.PairedArea.cube_coeff_gap
#print axioms E31.PairedArea.cube_prime_power
