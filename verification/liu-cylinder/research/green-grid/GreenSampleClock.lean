import GreenHeldTurns

/-! Retain the live discriminant-23 reading at every green step and at one periodic
offset. Time zero supplies the initial reading before the first refresh. -/
noncomputable section
namespace GreenSampleClock
open PrimeHorn PrimeHorn.AllRanks FieldTarget GreenRankCarry GreenSignTurns
open GreenWaveCell GreenPreviousSigns
open scoped Classical

variable (P : PlaceChoices) (Q a : ℕ)

def reset (k : ℕ) := greenStep P k ∨ (k+a)%Q = 0

def clock : ℕ → ℕ
  | 0 => 0
  | k+1 => if reset P Q a (k+1) then k+1 else clock k

theorem clock_le (k : ℕ) : clock P Q a k ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [clock]
    split <;> omega

theorem unchanged {k : ℕ} (hn : ¬ reset P Q a (k+1)) :
    clock P Q a (k+1) = clock P Q a k := by rw [clock, ite_eq_right hn]

theorem refresh {k : ℕ} (hr : reset P Q a k) : clock P Q a k = k := by
  cases k with
  | zero => rfl
  | succ k => rw [clock, ite_eq_left hr]

theorem at_green {k : ℕ} (hg : greenStep P k) : clock P Q a k = k :=
  refresh P Q a (Or.inl hg)

theorem at_offset {k : ℕ} (ho : (k+a)%Q = 0) : clock P Q a k = k :=
  refresh P Q a (Or.inr ho)

theorem latest {j k : ℕ} (hj : reset P Q a j) (hjk : j ≤ k) :
    j ≤ clock P Q a k := by
  induction k with
  | zero => exact hjk
  | succ k ih =>
    by_cases hr : reset P Q a (k+1)
    · rw [refresh P Q a hr]
      exact hjk
    rw [unchanged P Q a hr]
    apply ih
    have ne : j ≠ k+1 := by
      intro he
      subst j
      exact hr hj
    omega

theorem phase (hQ : 0 < Q) (k : ℕ) : k - clock P Q a k ≤ (k+a)%Q := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hr : reset P Q a (k+1)
    · rw [refresh P Q a hr, Nat.sub_self]
      exact Nat.zero_le _
    have hn : (k+1+a)%Q ≠ 0 := fun h => hr (Or.inr h)
    have e : (k+1+a)%Q = ((k+a)%Q+1)%Q := by
      rw [Nat.mod_add_mod, show k+1+a = k+a+1 by omega]
    have lt := Nat.mod_lt (k+a) hQ
    have inc : (k+a)%Q + 1 < Q := by
      by_contra bad
      rw [e, show (k+a)%Q+1 = Q by omega, Nat.mod_self] at hn
      exact hn rfl
    rw [unchanged P Q a hr, e, Nat.mod_eq_of_lt inc]
    omega

theorem age (hQ : 0 < Q) (k : ℕ) : k+1 - clock P Q a k ≤ Q := by
  have hp := phase P Q a hQ k
  have ht := Nat.mod_lt (k+a) hQ
  omega

def sampled : History := fun k => paint P (clock P Q a k)

theorem sampled_label (k : ℕ) :
    label (sampled P Q a) k = if 0 ≤ Y (clock P Q a k) then 1 else -1 :=
  live_label P (clock P Q a k)

theorem no_switch {k : ℕ} (hn : ¬ reset P Q a (k+1)) :
    label (sampled P Q a) k = label (sampled P Q a) (k+1) := by
  rw [sampled_label, sampled_label, unchanged P Q a hn]

theorem updates (u v : ℝ) (hv : u ≤ v) :
    R u v (sampled P Q a) =
      ∑ k ∈ (s u v).filter (fun k => reset P Q a (k+1)),
        GreenSignTurns.prefix u v (k+1) * jump (sampled P Q a) k :=
  filtered u v (sampled P Q a) (reset P Q a) hv fun _ _ h =>
    by_contra fun hn => h (no_switch P Q a hn)

#print axioms clock_le
#print axioms unchanged
#print axioms refresh
#print axioms at_green
#print axioms at_offset
#print axioms latest
#print axioms phase
#print axioms age
#print axioms sampled_label
#print axioms no_switch
#print axioms updates
end GreenSampleClock
