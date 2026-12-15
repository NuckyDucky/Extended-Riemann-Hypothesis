import Geometry
/-! Relative phase on a product of two scalar cycles. -/
noncomputable section
open Function SuperZeta.Reciprocal
namespace Dottie

def phases (L : ℂ) (z : ℂ × ℂ) (i j : ℕ) :=
  ((scalarReturn L)^[i] z.1,(scalarReturn (-L))^[j] z.2)

theorem paired_even (L : ℂ) (z : ℂ × ℂ) (n : ℕ) :
    (step L)^[2*n] z = phases L z n n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,add_comm,iterate_add_apply,ih]
    change step L (step L _) = _
    rw [step_twice]
    simp only [phases,iterate_succ_apply']

theorem residue {X : Type*} {f : X → X} {x : X} {p : ℕ}
    (hp : 0 < p) (h : minimalPeriod f x = p) (n i : ℕ) :
    f^[n] x = f^[i] x ↔ n % p = i % p := by
  subst p
  rw [← iterate_mod_minimalPeriod_eq (f:=f) (x:=x) (n:=n),
      ← iterate_mod_minimalPeriod_eq (f:=f) (x:=x) (n:=i)]
  exact iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)

variable {L : ℂ} {z : ℂ × ℂ} {p q : ℕ}
def Clocks (L : ℂ) (z : ℂ × ℂ) (p q : ℕ) :=
  minimalPeriod (scalarReturn L) z.1 = p ∧ minimalPeriod (scalarReturn (-L)) z.2 = q

theorem Clocks.shift (h : Clocks L z p q) (hp : 0 < p) (hq : 0 < q) (i j : ℕ) :
    Clocks L (phases L z i j) p q := by
  have a := minimalPeriod_pos_iff_mem_periodicPts.mp (h.1.symm ▸ hp :
    0 < minimalPeriod (scalarReturn L) z.1)
  have b := minimalPeriod_pos_iff_mem_periodicPts.mp (h.2.symm ▸ hq :
    0 < minimalPeriod (scalarReturn (-L)) z.2)
  exact ⟨(minimalPeriod_apply_iterate a i).trans h.1,
    (minimalPeriod_apply_iterate b j).trans h.2⟩

theorem Clocks.periodic (h : Clocks L z p q) (hp : 0 < p) (hq : 0 < q) :
    z ∈ periodicPts (step L) := by
  refine ⟨2*(p*q),Nat.mul_pos (by decide) (Nat.mul_pos hp hq),?_⟩
  change (step L)^[2*(p*q)] z = z
  rw [paired_even]
  have a : IsPeriodicPt (scalarReturn L) p z.1 := h.1 ▸ isPeriodicPt_minimalPeriod _ _
  have b : IsPeriodicPt (scalarReturn (-L)) q z.2 := h.2 ▸ isPeriodicPt_minimalPeriod _ _
  exact Prod.ext (a.mul_const q) (b.const_mul p)

/-- An odd time swaps the two distinct scalar clocks, so it cannot connect
two points of the original ordered scalar product. -/
theorem Clocks.reach (h : Clocks L z p q) (hp : 0 < p) (hq : 0 < q)
    (ne : p ≠ q) (n i j : ℕ) :
    (step L)^[n] z = phases L z i j ↔
      n%2 = 0 ∧ (n/2)%p = i%p ∧ (n/2)%q = j%q := by
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · rw [show n = 2*k by omega,paired_even,show 2*k / 2 = k by omega]
    simp only [phases,Prod.mk.injEq,residue hp h.1,residue hq h.2]
    omega
  · have h1 := (h.shift hp hq i j).1
    have h2 := (h.shift hp hq k k).2
    have hs := (clock_swap ((h.shift hp hq k k).periodic hp hq)).1
    constructor
    · intro e
      rw [hk,show 2*k+1 = Nat.succ (2*k) from rfl,iterate_succ_apply',paired_even] at e
      rw [e,h1,h2] at hs
      exact (ne hs).elim
    · intro e
      omega

theorem phases_add (L : ℂ) (z : ℂ × ℂ) (i j s t : ℕ) :
    phases L (phases L z i j) s t = phases L z (s+i) (t+j) := by
  simp only [phases,iterate_add_apply]

/-- All scalar phase combinations are on the same ordered orbit. -/
theorem family_A (h : Clocks L z 42 23) (i j : ℕ) :
    (step L)^[2*(i+714*(j+22*i))] z = phases L z i j := by
  rw [h.reach (by decide) (by decide) (by decide)]
  omega

/-- Exactly the even relative offsets are reached from z. -/
theorem family_B (h : Clocks L z 42 46) (i j : ℕ) :
    (∃ n, (step L)^[n] z = phases L z i j) ↔ (i+j)%2 = 0 := by
  constructor
  · rintro ⟨n,hn⟩
    rw [h.reach (by decide) (by decide) (by decide)] at hn
    omega
  · intro e
    refine ⟨2*(i+462*((j+45*i)/2)),?_⟩
    rw [h.reach (by decide) (by decide) (by decide)]
    omega

theorem family_B_period (h : Clocks L z 42 46) :
    minimalPeriod (step L) z = 1932 := by
  have e : ∀ n : ℕ, (step L)^[n] z = z ↔
      n%2 = 0 ∧ (n/2)%42 = 0 ∧ (n/2)%46 = 0 :=
    fun n => h.reach (by decide) (by decide) (by decide) n 0 0
  apply first_period (by decide)
  · rw [e]; decide
  intro i hi lt hfix
  rw [e] at hfix
  omega

/-- The second cycle has the same primitive period and covers all odd offsets. -/
theorem family_B_two_orbits (h : Clocks L z 42 46) :
    let w := phases L z 0 1
    minimalPeriod (step L) z = 1932 ∧ minimalPeriod (step L) w = 1932 ∧
    (∀ n, (step L)^[n] z ≠ w) ∧
    ∀ i j, (∃ n, (step L)^[n] z = phases L z i j) ∨
           (∃ n, (step L)^[n] w = phases L z i j) := by
  have hw := h.shift (by decide) (by decide) 0 1
  refine ⟨family_B_period h,family_B_period hw,?_,?_⟩
  · intro n e
    have := (family_B h 0 1).mp ⟨n,e⟩
    omega
  intro i j
  by_cases even : (i+j)%2 = 0
  · exact Or.inl ((family_B h i j).mpr even)
  right
  obtain ⟨n,hn⟩ := (family_B hw i (j+45)).mpr (by omega)
  refine ⟨n,hn.trans ?_⟩
  rw [phases_add, Nat.add_zero]
  exact Prod.ext rfl ((residue (by decide : 0 < 46) h.2 (j+45+1) j).mpr (by omega))

theorem shift_A (h : Clocks L z 42 23) :
    (step L)^[1428] z = phases L z 0 1 := family_A h 0 1

theorem shift_B (h : Clocks L z 42 46) :
    (∀ n, (step L)^[n] z ≠ phases L z 0 1) ∧
    (step L)^[924] z = phases L z 0 2 := by
  refine ⟨(family_B_two_orbits h).2.2.1,?_⟩
  rw [h.reach (by decide) (by decide) (by decide)]
  decide

theorem from_A {D : Set ℂ} (e : Evidence L D 46 84) :
    ∃ z, minimalPeriod (step L) z = 1932 ∧ Clocks L z 42 23 ∧
      (step L)^[1428] z = phases L z 0 1 := by
  obtain ⟨x,per,u,v,_⟩ := two_clocks e (by decide) (by decide)
  have h : Clocks L x 42 23 := ⟨u,v⟩
  exact ⟨x,per.trans (by decide +kernel),h,shift_A h⟩

theorem from_B {D : Set ℂ} (e : Evidence L D 92 84) :
    ∃ z, Clocks L z 42 46 ∧ minimalPeriod (step L) z = 1932 ∧
      minimalPeriod (step L) (phases L z 0 1) = 1932 ∧
      (∀ n, (step L)^[n] z ≠ phases L z 0 1) ∧
      (step L)^[924] z = phases L z 0 2 := by
  obtain ⟨x,_,u,v,_⟩ := two_clocks e (by decide) (by decide)
  have h : Clocks L x 42 46 := ⟨u,v⟩
  have ps := family_B_two_orbits h
  exact ⟨x,h,ps.1,ps.2.1,shift_B h⟩
end Dottie
