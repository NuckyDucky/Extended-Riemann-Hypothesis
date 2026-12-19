import EllipseForms
import EllipseInert
import EllipseReduction
import EllipseRise
import EllipseSign

/-!
Two simultaneous transfer identities are enough for every prime power.
The prime is classified by the two representation counts on its first shell.
The proof of the recurrence below uses integer lattices only.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open S3Windows

def backDiff (p n : ℤ) : ℤ := (common p A n).ncard - ((common p B n).ncard:ℤ)
def backMass (p n : ℤ) : ℤ := ((common p A n).ncard:ℤ) + 2 * (common p B n).ncard

def Rule (p : ℤ) (g : G) : Prop := ∀ n,
  diff (p*n) + parity g * backDiff p n = -paint g * diff n ∧
  mass (p*n) + parity g * backMass p n = (1+parity g) * mass n

def heightAt (g : G) (k : ℕ) : ℤ := if parity g = 1 then (k:ℤ)+1 else alternate k

theorem height_init (g : G) :
    heightAt g 0 = 1 ∧ heightAt g 1 = 1+parity g := by
  rcases joint_values g with ⟨_,hp⟩|⟨_,hp⟩|⟨_,hp⟩ <;> norm_num [heightAt,hp,alternate]

theorem height_rec (g : G) (k : ℕ) :
    heightAt g (k+2) = (1+parity g)*heightAt g (k+1) - parity g*heightAt g k := by
  rcases joint_values g with ⟨_,hp⟩|⟨_,hp⟩|⟨_,hp⟩ <;>
    norm_num [heightAt,hp,alternate_rec] <;> ring

theorem from_principal {p : ℤ} (ha : Principal p) : Rule p e := by
  intro n
  obtain ⟨h1,h2⟩ := ha n
  simp only [diff,mass,backDiff,backMass,e,parity,paint,Bool.false_eq_true,ite_false,ite_true]
  constructor <;> linarith only [h1,h2]

theorem from_other {p : ℤ} (hb : Balance p) : Rule p (false,1) := by
  intro n
  obtain ⟨h1,h2⟩ := hb n
  simp only [diff,mass,backDiff,backMass,parity,paint,Bool.false_eq_true,ite_false,
    one_ne_zero]
  constructor <;> linarith only [h1,h2]

theorem from_inert {p : ℤ} (hp : Prime p) (h2 : ¬p ∣ 2) (hi : Inert p) :
    Rule p (true,0) := by
  intro n
  obtain ⟨h1,h2'⟩ := inert_counts hp h2 hi n
  simp only [diff,mass,backDiff,backMass,parity,paint,ite_true]
  constructor <;> linarith only [h1,h2']

theorem back_at {p : ℤ} (hp : p ≠ 0) (n : ℤ) :
    backDiff p (p*n) = diff n ∧ backMass p (p*n) = mass n := by
  simp only [backDiff,backMass,diff,mass,(overlap_count p hp A (A_scale p) n).1,
    (overlap_count p hp B (B_scale p) n).1,and_self]

theorem back_away {p n : ℤ} (hp : p ≠ 0) (hn : ¬p ∣ n) :
    backDiff p n = 0 ∧ backMass p n = 0 := by
  simp [backDiff,backMass,(overlap_count p hp A (A_scale p) n).2 hn,
    (overlap_count p hp B (B_scale p) n).2 hn]

theorem rays {p n : ℤ} {g : G} (hp : p ≠ 0) (h : Rule p g) (hn : ¬p ∣ n) (k : ℕ) :
    diff (p^k*n) = traceAt g k * diff n ∧ mass (p^k*n) = heightAt g k * mass n := by
  induction k using Nat.twoStepInduction with
  | zero => simp [(trace_init g).1,(height_init g).1]
  | one =>
    obtain ⟨h1,h2⟩ := back_away hp hn
    simpa only [pow_one,(trace_init g).2,(height_init g).2,h1,h2,mul_zero,add_zero] using h n
  | more k ha hb =>
    obtain ⟨h1,h2⟩ := h (p*(p^k*n))
    rw [(back_at hp _).1,ha.1,← mul_assoc p (p^k),←pow_succ',hb.1] at h1
    rw [(back_at hp _).2,ha.2,← mul_assoc p (p^k),←pow_succ',hb.2] at h2
    rw [pow_succ' p (k+1),mul_assoc,trace_rec,height_rec]
    constructor
    · linear_combination h1
    · linear_combination h2

theorem one_read : diff 1 = 2 ∧ mass 1 = 2 := by
  simp [diff,mass,shell_one.1,shell_one.2]

theorem rays_one {p : ℤ} {g : G} (hp : Prime p) (h : Rule p g) (k : ℕ) :
    diff (p^k) = 2 * traceAt g k ∧ mass (p^k) = 2 * heightAt g k := by
  simpa only [mul_one,one_read.1,one_read.2,mul_comm] using rays hp.ne_zero h hp.not_dvd_one k

theorem shell_euler {p : ℤ} {g : G} (hp : Prime p) (h : Rule p g) :
    EulerLaw (shellSequence p) g := by
  refine ⟨by simpa [shellSequence] using one_read.1,?_,?_⟩
  · rw [shellSequence,(rays_one hp h 1).1,(trace_init g).2]
    ring
  · intro k
    simp only [shellSequence,(rays_one hp h _).1,trace_rec]
    ring

theorem exists_rule {p : ℤ} (hp : Prime p) (hpos : 0 < p) (h23 : ¬p ∣ 23) :
    ∃ g, Rule p g := by
  by_cases h2 : p ∣ 2
  · have he : p = 2 := by
      have hl := Int.le_of_dvd (by decide : (0:ℤ) < 2) h2
      have hn : p ≠ 1 := fun h => hp.not_dvd_one (by rw [h])
      omega
    subst p
    exact ⟨_,from_other two_balance⟩
  by_cases hi : Inert p
  · exact ⟨_,from_inert hp h2 hi⟩
  unfold Inert at hi
  push Not at hi
  obtain ⟨t,ht⟩ := hi
  rcases isotropic_rep hp hpos h2 ht with ⟨⟨x,y⟩,ha⟩|⟨⟨x,y⟩,hb⟩
  · exact ⟨_,from_principal (principal_balance hp h2 h23 ha)⟩
  · exact ⟨_,from_other (other_balance hp h2 h23 hb)⟩

#print axioms from_principal
#print axioms from_other
#print axioms from_inert
#print axioms rays
#print axioms shell_euler
#print axioms exists_rule
end FieldTarget.CylinderThesis.Ellipse
