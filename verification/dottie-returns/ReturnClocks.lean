import SuperZeta.Reciprocal

/-! Two directed first returns in the original (one update) clock. -/
noncomputable section
open Function
namespace Dottie
variable {X : Type*} {f : X → X} {x y : X} {a b r n : ℕ}

def pair (f : X → X) (z : X × X) := (f z.2, f z.1)

theorem pair_iter (f : X → X) (x y : X) (n : ℕ) :
    (pair f)^[n] (x,y) = if n % 2 = 0 then (f^[n] x,f^[n] y) else (f^[n] y,f^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply', iterate_succ_apply']
    split_ifs <;> first | rfl | omega

theorem first_period (hp : 0 < n) (hx : f^[n] x = x)
    (hn : ∀ i, 0 < i → i < n → f^[i] x ≠ x) : minimalPeriod f x = n := by
  have h : IsPeriodicPt f n x := hx
  exact (h.minimalPeriod_le hp).antisymm
    (le_of_not_gt fun hlt => hn _ (h.minimalPeriod_pos hp) hlt iterate_minimalPeriod)

def First (f : X → X) (C : Set X) (x : X) (a : ℕ) : Prop :=
  x ∈ C ∧ 0 < a ∧ f^[a] x ∈ C ∧ ∀ i, 0 < i → i < a → f^[i] x ∉ C

theorem First.period {C : Set X} (h : First f C x a) (hx : f^[a] x = x) :
    minimalPeriod f x = a :=
  first_period h.2.1 hx fun i hi hil e => h.2.2.2 i hi hil (e.symm ▸ h.1 : f^[i] x ∈ C)

theorem First.hit {C : Set X} (h : First f C x a) (hx : f^[a] x = x)
    (hm : f^[n] x ∈ C) : a ∣ n := by
  have hh : IsPeriodicPt f a x := hx
  apply Nat.dvd_of_mod_eq_zero
  by_contra he
  exact h.2.2.2 _ (Nat.pos_of_ne_zero he) (Nat.mod_lt _ h.2.1) (by rwa [hh.iterate_mod_apply])

/-- Independent even returns. A simultaneous cap visit is necessary, even for a swap. -/
theorem separate {C : Set X} (u : First f C x a) (v : First f C y b)
    (hx : f^[a] x = x) (hy : f^[b] y = y) (ha : a % 2 = 0) :
    minimalPeriod (pair f) (x,y) = Nat.lcm a b := by
  have l := Nat.dvd_lcm_left a b
  have r := Nat.dvd_lcm_right a b
  have px : IsPeriodicPt f a x := hx
  have py : IsPeriodicPt f b y := hy
  refine first_period (Nat.lcm_pos u.2.1 v.2.1) ?_ ?_
  · rw [pair_iter, ite_eq_left (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero ha) l))]
    exact Prod.ext (px.trans_dvd l) (py.trans_dvd r)
  intro i hi hil e
  rw [pair_iter] at e
  have h : f^[i] x ∈ C ∧ f^[i] y ∈ C := by
    split at e <;> simp only [Prod.mk.injEq] at e <;> rw [e.1,e.2] <;> exact
      (by first | exact ⟨u.1,v.1⟩ | exact ⟨v.1,u.1⟩)
  exact hil.not_ge (Nat.le_of_dvd hi (Nat.lcm_dvd (u.hit hx h.1) (v.hit hy h.2)))

/-- On one even loop the ordered pair can only shorten by a factor of two. -/
theorem onLoop (hr : minimalPeriod f x = r) (hp : 0 < r) (he : r % 2 = 0)
    (ho : a % 2 = 1) :
    minimalPeriod (pair f) (x,f^[a] x) = if 2 * (a % r) = r then r / 2 else r := by
  have hx : IsPeriodicPt f r x := hr ▸ isPeriodicPt_minimalPeriod _ _
  have hfull : (pair f)^[r] (x,f^[a] x) = (x,f^[a] x) := by
    rw [pair_iter, ite_eq_left he]
    exact Prod.ext hx (hx.apply_iterate a)
  have short : ∀ i, 0 < i → i < r → (pair f)^[i] (x,f^[a] x) = (x,f^[a] x) →
      i = a % r ∧ 2*i = r := by
    intro i hi hil e
    rw [pair_iter] at e
    split at e <;> simp only [Prod.mk.injEq] at e
    · have h : IsPeriodicPt f i x := e.1
      exact absurd (h.minimalPeriod_le hi) (by omega)
    · have ei : i = a % r := by
        apply (iterate_eq_iterate_iff_of_lt_minimalPeriod (f:=f) (x:=x)
          (show i < minimalPeriod f x by omega) (by rw [hr]; exact Nat.mod_lt _ hp)).mp
        rw [hx.iterate_mod_apply, e.2]
      have hd : IsPeriodicPt f (i+i) x := by
        change f^[i+i] x = x
        rw [iterate_add_apply, e.2, e.1]
      have d := hd.minimalPeriod_dvd
      rw [hr] at d
      have hle := Nat.le_of_dvd (show 0 < i+i by omega) d
      have ds := Nat.dvd_sub d (dvd_refl r)
      by_cases h : i+i = r
      · exact ⟨ei,by omega⟩
      · have := Nat.le_of_dvd (show 0 < i+i-r by omega) ds
        omega
  split
  · rename_i half
    have ha : a % r = r / 2 := by omega
    have odd : (r / 2) % 2 ≠ 0 := by
      rw [← ha, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero he), ho]
      decide
    have ee : f^[r / 2] x = f^[a] x := by rw [← ha, hx.iterate_mod_apply]
    refine first_period (by omega) ?_ ?_
    · rw [pair_iter, ite_eq_right odd, ← ee, ← iterate_add_apply, show r/2 + r/2 = r by omega, hx.eq]
    · intro i hi hil e
      have := short i hi (by omega) e
      omega
  · refine first_period hp hfull ?_
    intro i hi hil e
    have := short i hi hil e
    omega

theorem exchange {C : Set X} (u : First f C x a) (v : First f C y b)
    (hx : f^[a] x = y) (hy : f^[b] y = x) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hne : x ≠ y) :
    minimalPeriod (pair f) (x,y) = if a = b then a else a+b := by
  have ap := u.2.1
  have bp := v.2.1
  have ht : minimalPeriod f x = a+b := by
    apply first_period (by omega)
    · rw [add_comm, iterate_add_apply, hx, hy]
    intro i hi hil e
    rcases lt_trichotomy i a with h|h|h
    · exact u.2.2.2 i hi h (by rw [e]; exact u.1)
    · exact hne (e.symm.trans (h.symm ▸ hx))
    · have hh : f^[i-a] y = x := by
        rw [← hx, ← iterate_add_apply, Nat.sub_add_cancel h.le, e]
      exact v.2.2.2 (i-a) (by omega) (by omega) (by rw [hh]; exact u.1)
  rw [← hx, onLoop ht (by omega) (by omega) ha, Nat.mod_eq_of_lt (show a < a+b by omega)]
  split_ifs <;> omega
end Dottie
