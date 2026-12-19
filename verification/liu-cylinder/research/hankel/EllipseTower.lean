import EllipseSupply
import EllipseMixed

/-!
As many full turns as desired. No prime density theorem is needed.
The common multiplier can be chosen after the initial level and cutoff.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse

def independent : List ℕ → Prop
  | [] => True
  | p :: ps => Nat.Prime p ∧ Balance p ∧ ¬ p ∣ ps.prod ∧ independent ps

theorem product_pos {ps : List ℕ} (hi : independent ps) : 0 < ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp,_,_,h⟩ := hi
    rw [List.prod_cons]
    exact Nat.mul_pos hp.pos (ih h)

theorem supply (d K : ℕ) :
    ∃ ps : List ℕ, ps.length = d ∧ independent ps ∧ ∀ p ∈ ps, K < p := by
  induction d with
  | zero => exact ⟨[],rfl,trivial,by simp⟩
  | succ d ih =>
    obtain ⟨ps,hd,hi,hk⟩ := ih
    obtain ⟨p,hp,ha,hb⟩ := unbounded_turns (max K ps.prod)
    have hf : ¬p ∣ ps.prod := fun h => by have := Nat.le_of_dvd (product_pos hi) h;omega
    refine ⟨p::ps,by simp [hd],⟨ha,hb,hf,hi⟩,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · omega
    · exact hk r hr

def level (ps : List ℕ) (n : ℤ) (k : ℕ) : ℤ := ((ps.prod:ℤ)^3)^k*n

theorem joint_grid {ps : List ℕ} (hi : independent ps) {n : ℤ}
    (hf : ∀ p ∈ ps, ¬(p:ℤ) ∣ n) (k : ℕ) :
    diff (level ps n k) = diff n ∧
    mass (level ps n k) = (3*(k:ℤ)+1)^ps.length * mass n := by
  induction ps with
  | nil => simp [level]
  | cons p ps ih =>
    obtain ⟨hp,hb,hn,hi⟩ := hi
    have hx := Nat.prime_iff_prime_int.mp hp
    have hv : ¬(p:ℤ) ∣ level ps n k := by
      intro hu
      rcases hx.dvd_or_dvd hu with h|h
      · exact hn (by exact_mod_cast hx.dvd_of_dvd_pow (hx.dvd_of_dvd_pow h))
      · exact hf p (by simp) h
    obtain ⟨hd,hm⟩ := ih hi (fun q hq => hf q (List.mem_cons_of_mem p hq))
    have he : level (p::ps) n k = ((p:ℤ)^3)^k * level ps n k := by
      simp only [level,List.prod_cons,Nat.cast_mul,mul_pow,mul_assoc]
    rw [he,returns_iter hx.ne_zero hb,hd,←pow_mul,mass_ray hx.ne_zero hb hv,hm,
      List.length_cons,pow_succ']
    push_cast
    exact ⟨rfl,by ring⟩

theorem count_grid {ps : List ℕ} (hi : independent ps) {n : ℤ}
    (hf : ∀ p ∈ ps, ¬(p:ℤ) ∣ n) (k : ℕ) :
    3*reps A (level ps n k) = (3*(k:ℤ)+1)^ps.length * mass n + 2*diff n ∧
    3*reps B (level ps n k) = (3*(k:ℤ)+1)^ps.length * mass n - diff n := by
  obtain ⟨hd,hm⟩ := joint_grid hi hf k
  rw [← hm,← hd]
  unfold mass diff
  omega

theorem any_order (n : ℕ) (hn : 0 < n) (d K : ℕ) :
    ∃ ps : List ℕ, ps.length = d ∧ independent ps ∧ (∀ p ∈ ps, K < p) ∧
    (∀ p ∈ ps, ¬(p:ℤ) ∣ n) ∧ ∀ k : ℕ,
    diff (level ps n k) = diff n ∧
    3*reps A (level ps n k) = (3*(k:ℤ)+1)^d * mass n + 2*diff n := by
  obtain ⟨ps,hd,hi,h⟩ := supply d (max K n)
  have hf : ∀ p ∈ ps, ¬(p:ℤ) ∣ n := by
    intro p hp hpn
    have := Nat.le_of_dvd hn (show p ∣ n by exact_mod_cast hpn)
    have := h p hp
    omega
  refine ⟨ps,hd,hi,fun p hp => lt_of_le_of_lt (le_max_left ..) (h p hp),hf,fun k =>
    ⟨(joint_grid hi hf k).1,?_⟩⟩
  rw [←hd]
  exact (count_grid hi hf k).1

#print axioms supply
#print axioms joint_grid
#print axioms count_grid
#print axioms any_order
end FieldTarget.CylinderThesis.Ellipse
