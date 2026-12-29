import PrimeOrbOccupancy29

/-!
# Concentration on one side of a chosen gap

The hypothesis tests every subset of a side. It gives a quadratic bound on
the number of visits under each tent. Rounding the first four radii before
summing is essential when the gap is centered. The tail comparison is finite.
-/
namespace PrimeOrb.Sides
open Finset
open PrimeOrb.Occupancy (tent hit recurrence)
variable {ι : Type} {s : Finset ι} {d : ι → ℕ} {w a : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def Bound (s : Finset ι) (d : ι → ℕ) (a : ℕ) : Prop :=
  ∀ T ⊆ s, 4*T.card^2 ≤ 10*(∑ j ∈ T, d j) + a*T.card

def visits (s : Finset ι) (d : ι → ℕ) (h : ℕ) : ℤ := ∑ j ∈ s, tent h (d j)

def partialMass (s : Finset ι) (d : ι → ℕ) (h : ℕ) : ℤ := ∑ j ∈ s, hit h (d j)

def residue (s : Finset ι) (d : ι → ℕ) (h : ℕ) : ℤ :=
  partialMass s d h - visits s d (h+1) - 2*visits s d h

theorem widen (hs : Bound s d a) {b : ℕ} (le : a ≤ b) :
    Bound s d b :=
  fun T hT => (hs T hT).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)

theorem head (hs : Bound s d 3) : visits s d 1 = 0 := by
  unfold visits
  refine sum_eq_zero (fun j hj => ?_)
  have h := hs {j} (singleton_subset_iff.mpr hj)
  simp only [card_singleton, sum_singleton] at h
  unfold tent
  omega

theorem cap (hs : Bound s d a) (h : ℕ) :
    160 * visits s d h ≤ (10*(h:ℤ)+a)^2 := by
  let T := s.filter (fun j => d j < h)
  have val : visits s d h = (h:ℤ)*T.card - ∑ j ∈ T, (d j:ℤ) := by
    have fn (j : ι) : tent h (d j) =
        if d j < h then (h:ℤ)-d j else 0 := by
      unfold tent
      split <;> omega
    simp only [visits,fn,← sum_filter,T,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]
  have b : 4 * (T.card:ℤ)^2 ≤ 10*(∑ j ∈ T, (d j:ℤ)) + (a:ℤ)*T.card := by
    exact_mod_cast hs T (filter_subset ..)
  rw [val]
  linarith only [b, sq_nonneg (8*(T.card:ℤ)-(10*(h:ℤ)+a))]

theorem step (s : Finset ι) (d : ι → ℕ) (h : ℕ) :
    residue s d (h+1) = 4 * residue s d h + 9*visits s d h := by
  have e := sum_congr (s₁ := s) rfl (fun j _ => recurrence h (d j))
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at e
  unfold residue partialMass visits
  linarith

theorem start (s : Finset ι) (d : ι → ℕ) : residue s d 0 = 0 := by
  have e (j : ι) : hit 0 (d j) = tent 1 (d j) := by
    unfold hit tent
    split
    next h => rw [show d j = 0 by omega]; norm_num
    next => omega
  have z (j : ι) : tent 0 (d j) = 0 := by unfold tent; omega
  simp [residue,partialMass,visits,e,z]

def adjust (a h : ℕ) : ℤ := 9*(10*(h:ℤ)+a)^2 + 60*(10*(h:ℤ)+a) + 500

def factor (a : ℕ) : ℕ := if a ≤ 3 then 384 else if a ≤ 5 then 672 else 1128

theorem base (hs : Bound s d a) (ha : a = 3 ∨ a = 5 ∨ a = 9) :
    480 * residue s d 5 + adjust a 5 ≤ factor a * (4:ℤ)^5 := by
  have e : residue s d 5 = 9*(64*visits s d 1 + 16*visits s d 2 +
      4*visits s d 3 + visits s d 4) := by
    have z : visits s d 0 = 0 :=
      sum_eq_zero fun j _ => by unfold tent; omega
    linarith only [step s d 4,step s d 3,step s d 2,step s d 1,step s d 0,start s d,z]
  have a1 := cap hs 1
  have a2 := cap hs 2
  have a3 := cap hs 3
  have a4 := cap hs 4
  have af : a = 3 → visits s d 1 = 0 := by rintro rfl; exact head hs
  rcases ha with rfl | rfl | rfl <;>
    norm_num [adjust,factor] at a1 a2 a3 a4 af ⊢ <;> omega

theorem tail (hs : Bound s d a) (ha : a = 3 ∨ a = 5 ∨ a = 9) (h : ℕ) (hh : 5 ≤ h) :
    480 * residue s d h + adjust a h ≤ factor a * (4:ℤ)^h := by
  induction h,hh using Nat.le_induction with
  | base => exact base hs ha
  | succ h hh ih =>
    rw [step,pow_succ]
    unfold adjust at ih ⊢
    push_cast
    linarith only [ih,cap hs h]

theorem geometric (hs : Bound s d a) (ha : a = 3 ∨ a = 5 ∨ a = 9)
    (hw : 5 ≤ w) (hd : ∀ j ∈ s, d j ≤ w) :
    480 * (∑ j ∈ s, (4:ℕ)^(w-d j)) + 200 ≤ factor a * 4^w := by
  have b := tail hs ha w hw
  have c := cap hs (w+1)
  have e : partialMass s d w = ∑ j ∈ s, (4:ℤ)^(w-d j) :=
    sum_congr rfl fun j hj => if_pos (hd j hj)
  unfold residue adjust at b
  rw [e] at b
  rw [Nat.cast_succ] at c
  have z : 480*(∑ j ∈ s, (4:ℤ)^(w-d j)) + 200 ≤ factor a * (4:ℤ)^w := by
    linarith only [b,c,cap hs w]
  exact_mod_cast z

theorem mass (hs : Bound s d a) (ha : a ≤ 9)
    (hw : 5 ≤ w) (hd : ∀ j ∈ s, d j ≤ w) :
    480 * (∑ j ∈ s, (4:ℕ)^(w-d j)) ≤ factor a * 4^w := by
  by_cases l : a ≤ 3
  · have u := geometric (widen hs l) (by omega) hw hd
    exact le_trans (Nat.le_add_right _ 200) (by simpa [factor,l] using u)
  by_cases m : a ≤ 5
  · have u := geometric (widen hs m) (by omega) hw hd
    exact le_trans (Nat.le_add_right _ 200) (by simpa [factor,l,m] using u)
  have u := geometric (widen hs ha) (by omega) hw hd
  exact le_trans (Nat.le_add_right _ 200) (by simpa [factor,l,m] using u)

end PrimeOrb.Sides
#print axioms PrimeOrb.Sides.cap
#print axioms PrimeOrb.Sides.base
#print axioms PrimeOrb.Sides.geometric
#print axioms PrimeOrb.Sides.mass
