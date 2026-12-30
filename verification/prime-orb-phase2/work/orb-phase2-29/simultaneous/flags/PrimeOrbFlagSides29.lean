import PrimeOrbSides29

/-!
# Integer tent bounds for arbitrary quadratic scores

This generalizes PrimeOrbSides29 and PrimeOrbSplit29. Use the actual
finite recurrence of Sides for the geometric tail. A small integral
certificate at the first four radii determines the final constant.
-/
namespace PrimeOrb.Flags
open Finset
open PrimeOrb.Sides (visits partialMass residue start step)
open PrimeOrb.Occupancy (tent)
set_option maxHeartbeats 1900000
set_option maxRecDepth 5500

variable {ι : Type} {s : Finset ι} {d : ι → ℕ} {w A B a R : ℕ}

def Bound (s : Finset ι) (d : ι → ℕ) (A B a : ℕ) : Prop :=
  ∀ T ⊆ s, A*T.card^2 ≤ B*(∑ j ∈ T, d j) + a*T.card

theorem head (hs : Bound s d A B a) (ha : a < A) : visits s d 1 = 0 := by
  unfold visits
  refine sum_eq_zero (fun j hj => ?_)
  have h := hs {j} (singleton_subset_iff.mpr hj)
  have hj : d j ≠ 0 := by
    intro z
    simp [z] at h
    omega
  unfold tent
  omega

theorem cap (hs : Bound s d A B a) (h : ℕ) :
    4 * (A:ℤ)*B * visits s d h ≤ ((B:ℤ)*h+a)^2 := by
  let T := s.filter (fun j => d j < h)
  have val : visits s d h = (h:ℤ)*T.card - ∑ j ∈ T, (d j:ℤ) := by
    have fn (j : ι) : tent h (d j) =
        if d j < h then (h:ℤ)-d j else 0 := by
      unfold tent
      split <;> omega
    simp only [visits,fn,← sum_filter,T,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]
  have b : (A:ℤ) * T.card^2 ≤ (B:ℤ)*(∑ j ∈ T, (d j:ℤ)) + (a:ℤ)*T.card := by
    exact_mod_cast hs T (filter_subset ..)
  rw [val]
  linarith only [mul_le_mul_of_nonneg_left b (Int.natCast_nonneg A),
    sq_nonneg (2*(A:ℤ)*T.card-((B:ℤ)*h+a))]

theorem first (s : Finset ι) (d : ι → ℕ) :
    residue s d 5 = 9*(64*visits s d 1 + 16*visits s d 2 +
      4*visits s d 3 + visits s d 4) := by
  have z : visits s d 0 = 0 :=
    sum_eq_zero fun j _ => by unfold tent; omega
  linarith only [step s d 4,step s d 3,step s d 2,step s d 1,step s d 0,start s d,z]

def adjust (B a h : ℕ) : ℤ :=
  9*((B:ℤ)*h+a)^2 + 6*(B:ℤ)*(B*h+(a:ℤ)) + 5*(B:ℤ)^2

def Rate (A B a R : ℕ) (s : Finset ι) (d : ι → ℕ) : Prop :=
  1000*(12*(A:ℤ)*B*residue s d 5 + adjust B a 5) ≤
    12*(A:ℤ)*B*R*4^5

theorem tail (hs : Bound s d A B a) (base : Rate A B a R s d) (h : ℕ) (hh : 5 ≤ h) :
    1000*(12*(A:ℤ)*B*residue s d h + adjust B a h) ≤
      12*(A:ℤ)*B*R*4^h := by
  induction h,hh using Nat.le_induction with
  | base => exact base
  | succ h hh ih =>
    rw [step,pow_succ]
    unfold adjust at ih ⊢
    push_cast
    linarith only [ih,cap hs h]

theorem geometric (hs : Bound s d A B a) (base : Rate A B a R s d)
    (ha : 0 < A) (hb : 0 < B) (hw : 5 ≤ w) (hd : ∀ j ∈ s, d j ≤ w) :
    1000 * (∑ j ∈ s, (4:ℕ)^(w-d j)) ≤ R * 4^w := by
  have b := tail hs base w hw
  have c := cap hs (w+1)
  have e : partialMass s d w = ∑ j ∈ s, (4:ℤ)^(w-d j) :=
    sum_congr rfl fun j hj => ite_eq_left (hd j hj)
  unfold residue adjust at b
  rw [e] at b
  rw [Nat.cast_succ] at c
  have z : 1000*(∑ j ∈ s, (4:ℤ)^(w-d j)) ≤ R * (4:ℤ)^w := by
    apply le_of_mul_le_mul_left _ (show 0 < 12*(A:ℤ)*B by positivity)
    linarith only [b,c,cap hs w,sq_nonneg (B:ℤ)]
  exact_mod_cast z

end PrimeOrb.Flags
#print axioms PrimeOrb.Flags.geometric
