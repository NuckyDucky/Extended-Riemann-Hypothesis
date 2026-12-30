import OrbCylinders

/-! ## One arithmetic cylinder, two sums on the same individual contributions

Uses Prime Orb counts in OrbReturns and the cyclic observations in OrbLastMask.
-/
noncomputable section
namespace OrbArithmetic.Single
open OrbDelay OrbDelay.Cyclic OrbDelay.SignCount ThreeLetters OrbCounts
open OrbArithmetic.Signed OrbArithmetic.Cylinders
open DelayedWords CompleteLevels
open scoped Classical
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
set_option linter.concreteInstances false
variable {d b n : ℕ}
variable (P : Type) [Field P]

/-- The terminal may be chosen after seeing the entire word. -/
structure EndAt (d : ℕ) where
  a : ℕ → ℕ
  ok : ∀ r < 3^(d+1), inside (a r)

def base (d : ℕ) : EndAt d := ⟨fun _ => 1, fun _ _ => rfl⟩

abbrev Picks (d b n : ℕ) := Words b n → Fin n → Slots d b → EndAt d
abbrev Pieces (d : ℕ) := Fin (3^(d+1)) → RingVec (d+1)

/-- Only the weighted 277 contributions are retained. -/
def parts (x : Block d) (t : EndAt d) : Pieces d := fun k =>
  let u := family277 P d t.a k
  weights d (lift x) k • sample (d+1)
    (OrbDigit.chain (OrbDigit.rule (d+1) true (address (d+1) u)) u)

def plain (p : Pieces d) := ∑ k, p k

def turned (p : Pieces d) := ∑ k, if k.val < 3^d then -(p k) else p k

variable [IsAlgClosed P] [CharP P 277]

theorem normalized {x : ℕ} (u : Word d) (hx : inside x) :
    count277 P u x = OrbDigit.pulse ((ThreeLetters.eval d u x / 3 : ℕ) : ZMod (3^d)) := by
  funext i
  have h := full_delay u (refWord d i) hx (le_refl d)
  rw [count277, visit277, OrbDigit.pulse]
  by_cases e : agrees u (refWord d i) d
  · rw [ite_eq_left (h.mpr e),ite_eq_left ((hit u hx i).mp e),
      Nat.div_self (by positivity),Nat.cast_one]
  · rw [ite_eq_right (mt h.mp e),ite_eq_right (mt (hit u hx i).mpr e),Nat.zero_div,Nat.cast_zero]

theorem pulse (t : EndAt d) (r : ℕ) (hr : r < 3^(d+1)) :
    family277 P d t.a r = OrbDigit.pulse (↑r) := by
  have hu := t.ok r hr
  rw [family277, Single.normalized P _ hu, ← (hit _ hu (↑r)).mp (fun _ _ => rfl)]

theorem plain_eq (x : Block d) (t : EndAt d) :
    plain (parts P x t) = one x := by
  have h := observations d true (lift x) (family277 P d t.a) (pulse P t)
  unfold observe at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  exact h

theorem turned_eq (x : Block d) (t : EndAt d) :
    turned (parts P x t) = display d true (invertFirst (lift x)) := by
  have h := observations d true (invertFirst (lift x)) (family277 P d t.a) (pulse P t)
  unfold observe at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  apply Eq.trans _ h
  unfold turned
  apply Finset.sum_congr rfl
  intro k _
  rw [← sign_weights]
  simp only [parts,signAt]
  split <;> simp only [neg_smul]

theorem identify {x y : Block d} {s t : EndAt d}
    (h : plain (parts P x s) = plain (parts P y t))
    (g : turned (parts P x s) = turned (parts P y t)) : x = y := by
  rw [plain_eq,plain_eq] at h
  rw [turned_eq,turned_eq] at g
  have w := signed_match d true (lift x) (lift y) h g
  have inj : Function.Injective triple := by unfold Function.Injective; decide +kernel
  funext j
  obtain ⟨j,hj⟩ := j
  apply inj
  simpa only [lift,dite_eq_left hj] using w j hj

#print axioms normalized
#print axioms pulse
#print axioms plain_eq
#print axioms turned_eq
#print axioms identify
end OrbArithmetic.Single
