import HelixMinimum

/-!
With one prime direction two *pairs* suffice, but two individual choices
between mass and difference do not. Offsets may depend on earlier answers.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners
open Crossing

theorem same_channels {x y : ℤ} (h : pair x = pair y) :
    mass x = mass y ∧ diff x = diff y := by
  simp only [pair,Prod.mk.injEq] at h
  simp [mass,diff,h.1,h.2]

theorem adjacent {p : ℤ} (hp : p ≠ 0) (hb : Balance p) {x y : ℤ}
    (h : pair x = pair y) (h' : pair (p*x) = pair (p*y)) (k : ℕ) :
    pair (p^k*x) = pair (p^k*y) := by
  obtain ⟨hm,hd⟩ := same_channels h
  obtain ⟨hm',hd'⟩ := same_channels h'
  have he : mass (p^k*x) = mass (p^k*y) := by
    rw [(mass_iter hp hb x k).1,(mass_iter hp hb y k).1,rise,rise,hm,hm']
  rw [same_pair _ _ he]
  suffices ∀ j : ℕ, diff (p^j*x) = diff (p^j*y) ∧
      diff (p*(p^j*x)) = diff (p*(p^j*y)) from (this k).1
  intro j
  induction j with
  | zero => simpa using And.intro hd hd'
  | succ j ih =>
    rw [pow_succ',mul_assoc,mul_assoc]
    refine ⟨ih.2,?_⟩
    rw [← mul_assoc p p (p^j*x),← mul_assoc p p (p^j*y),← sq]
    have ha := three_sum hp hb (p^j*x)
    have hc := three_sum hp hb (p^j*y)
    rw [ih.1,ih.2] at ha
    omega

/-- Three positive starts and their full mass and difference histories.
The third start has the same mass as the second at every offset. -/
theorem axis_examples {p : ℕ} (hp : Nat.Prime p) (hb : Balance p) :
    ∃ y z : ℤ, 0 < y ∧ 0 < z ∧
      (∀ j : ℕ, mass ((p:ℤ)^j*y) = mass ((p:ℤ)^j*z)) ∧ diff y ≠ diff z ∧
      ∀ k : ℕ, ∃ x : ℤ, 0 < x ∧ mass ((p:ℤ)^k*x) = mass ((p:ℤ)^k*y) ∧
        (∀ j : ℕ, diff ((p:ℤ)^j*x) = diff ((p:ℤ)^j*y)) ∧
        mass ((p:ℤ)^(k+1)*x) ≠ mass ((p:ℤ)^(k+1)*y) := by
  obtain ⟨q,hq,hqp,hqb⟩ := unbounded_turns p
  have hpi := Nat.prime_iff_prime_int.mp hp
  have hqi := Nat.prime_iff_prime_int.mp hqp
  have away (a : ℕ) (ha : Nat.Prime a) (hc : Balance a) : ¬ (a:ℤ) ∣ 59 :=
    (fresh (ps:=[a]) ⟨ha,hc,fun h => ha.not_dvd_one h,trivial⟩).1 _ (by simp)
  have hpq : ¬(p:ℤ) ∣ q := by
    intro hd
    have := ((Nat.dvd_prime hqp).mp (by exact_mod_cast hd : p ∣ q)).resolve_left hp.ne_one
    omega
  let y := (q:ℤ)^3
  let z := (q:ℤ)*59
  have hpy : ¬ (p:ℤ) ∣ y := fun hd => hpq (hpi.dvd_of_dvd_pow hd)
  have hpz : ¬ (p:ℤ) ∣ z :=
    fun hd => (hpi.dvd_or_dvd hd).elim hpq (away p hp hb)
  have m1 : mass 1 = 2 := by norm_num [mass,shell_one.1,shell_one.2]
  have d1 : diff 1 = 2 := by norm_num [diff,shell_one.1,shell_one.2]
  have my : mass y = 8 := by
    simpa [y,m1] using mass_ray hqi.ne_zero hqb hqi.not_dvd_one 3
  have dy : diff y = 2 := by simpa [y,d1] using returns hqi.ne_zero hqb 1
  have mz : mass z = 8 := by
    simpa [z,seed59.2] using mass_ray hqi.ne_zero hqb (away q hqp hqb) 1
  have dz : diff z = -4 := by simpa [z,seed59.1] using negate_away hqi.ne_zero hqb (away q hqp hqb)
  have hqp' : 0 < (q:ℤ) := by exact_mod_cast hqp.pos
  refine ⟨y,z,pow_pos hqp' _,mul_pos hqp' (by decide),?_,by rw [dy,dz];decide,?_⟩
  · intro j
    rw [mass_ray hpi.ne_zero hb hpy,mass_ray hpi.ne_zero hb hpz,my,mz]
  intro k
  let x := (p:ℤ)^(3*(k+1))
  have mx (j : ℕ) : mass ((p:ℤ)^j*x) = ((j:ℤ)+3*(k+1)+1)*2 := by
    unfold x
    rw [← pow_add]
    simpa [m1] using mass_ray hpi.ne_zero hb hpi.not_dvd_one (j+3*(k+1))
  refine ⟨x,pow_pos (by exact_mod_cast hp.pos) _,?_,?_,?_⟩
  · rw [mx,mass_ray hpi.ne_zero hb hpy,my]
    ring
  · intro j
    have he : (p:ℤ)^j*x = ((p:ℤ)^3)^(k+1)*((p:ℤ)^j*1) := by
      rw [← pow_mul,mul_one,mul_comm]
    rw [he,returns_iter hpi.ne_zero hb,ray hpi.ne_zero hb hpi.not_dvd_one,
      ray hpi.ne_zero hb hpy,dy,d1]
  · rw [mx,mass_ray hpi.ne_zero hb hpy,my]
    omega

abbrev Question := Bool × ℕ

def query (p n : ℤ) (q : Question) : ℤ :=
  if q.1 then mass (p^q.2*n) else diff (p^q.2*n)

theorem two_scalars_fail {p : ℕ} (hp : Nat.Prime p) (hb : Balance p)
    (first : Question) (next : ℤ → Question) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ query p x first = query p y first ∧
      query p x (next (query p x first)) = query p y (next (query p y first)) ∧
      ∃ j : ℕ, pair ((p:ℤ)^j*x) ≠ pair ((p:ℤ)^j*y) := by
  obtain ⟨y,z,hy,hz,hm,hd,hx⟩ := axis_examples hp hb
  let q := next (query p y first)
  by_cases h : first.1 = true ∧ q.1 = true
  · have h1 : query p z first = query p y first := by
      simp only [query,h.1,ite_true,hm]
    refine ⟨z,y,hz,hy,h1,?_,0,?_⟩
    · rw [h1]
      change query p z q = query p y q
      simp only [query,h.2,ite_true,hm]
    · rw [pow_zero,one_mul,one_mul]
      exact fun e => hd (same_channels e.symm).2
  let k := if first.1 then first.2 else q.2
  obtain ⟨x,hpos,hk,hd',hne⟩ := hx k
  have h1 : query p x first = query p y first := by
    unfold query
    split
    · rename_i ht
      simpa only [k,ht,ite_true] using hk
    · exact hd' _
  refine ⟨x,y,hpos,hy,h1,?_,k+1,fun e => hne (same_channels e).1⟩
  rw [h1]
  change query p x q = query p y q
  unfold query
  split
  · rename_i ht
    have hf : first.1 ≠ true := fun ha => h ⟨ha,ht⟩
    simpa only [k,ite_eq_right hf] using hk
  · exact hd' _

#print axioms adjacent
#print axioms axis_examples
#print axioms two_scalars_fail
end FieldTarget.CylinderThesis.Ellipse.Corners
