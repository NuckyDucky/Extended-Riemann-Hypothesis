import TertiaryCounts

/-! Recover the 12 normalized class masses from three quaternion sums.
The sample and weight are arbitrary. The shell specialization uses the
project's actual field and the places on the painted path. -/
namespace PrimeHorn
open FieldTarget
theorem decoded_three_values (P : PlaceChoices) (p : ℕ) :
    decodedPrimeTrace P p = -1 ∨ decodedPrimeTrace P p = 0 ∨ decodedPrimeTrace P p = 2 :=
  by
    classical
    let t := readStep (paintedPath (sexticStep P) p) (paintedPath (sexticStep P) (p+1))
    obtain ⟨g,hg⟩ := discriminant23GaloisPermutation.surjective t
    have he : decodedPrimeTrace P p = discriminant23StandardTrace g := by
      rw [discriminant23StandardTrace, hg]
      rfl
    rw [he]
    by_cases h : g = 1
    · right; right
      subst g
      simpa using (discriminant23_standardTrace_adams 1).2.2
    · rw [discriminant23_standardTrace_eq_indicators, ite_eq_right h]
      split <;> norm_num
end PrimeHorn
namespace FieldTarget.PrimePairs.ClassReadout
open PrimeHorn MinimalCompositum TwistPaint Finset
open SuperZetaResearch.LiuComparison
open scoped Quaternion Classical
noncomputable section

def unit12 (p : ℕ) := p%12 = 1 ∨ p%12 = 5 ∨ p%12 = 7 ∨ p%12 = 11

def project (r : ℕ) (q : ℍ[ℝ]) : ℝ :=
  let x : ℝ := if r%3 = 1 then 1 else -1
  let y : ℝ := if r%4 = 1 then 1 else -1
  (q.re + x*q.imI + y*q.imJ - x*y*q.imK)/4

theorem one_mark {r p : ℕ} (hr : unit12 r) (hp : unit12 p) (b : ℝ) :
    project r (twist p b) = if p%12 = r%12 then b else 0 := by
  unfold unit12 at hr hp
  simp only [project,twist]
  split_ifs <;> first | omega | ring

def packet (S : Finset ℕ) (b : ℕ → ℝ) : ℍ[ℝ] := ∑ p ∈ S, twist p (b p)

theorem read_packet {r : ℕ} (hr : unit12 r) (S : Finset ℕ)
    (hs : ∀ p ∈ S, unit12 p) (b : ℕ → ℝ) :
    project r (packet S b) = ∑ p ∈ S, if p%12 = r%12 then b p else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [project,packet]
  | @insert a S ha ih =>
    rw [packet,sum_insert ha, sum_insert ha]
    change project r (twist a (b a) + packet S b) = _
    rw [← one_mark hr (hs a (mem_insert_self ..)), ← ih (fun p h => hs p (mem_insert_of_mem h))]
    simp [project]
    split_ifs <;> ring

def parity (c : ℝ) : ℝ := if c = 0 then -1 else 1

def mass (t : ℝ) (r : ℕ) (S : Finset ℕ) (b c : ℕ → ℝ) : ℝ :=
  ∑ p ∈ S, if p%12 = r%12 ∧ c p = t then b p else 0

theorem possible (P : PlaceChoices) (p : ℕ) :
    signedPrimeCoefficient P p = -2 ∨ signedPrimeCoefficient P p = 0 ∨
    signedPrimeCoefficient P p = 1 := by
  have h := decoded_three_values P p
  unfold signedPrimeCoefficient
  split
  · rcases h with h|h|h <;> norm_num [h]
  · simp

theorem recover {r : ℕ} (hr : unit12 r) (S : Finset ℕ)
    (hs : ∀ p ∈ S, unit12 p) (b : ℕ → ℝ) (P : PlaceChoices) :
    let c := signedPrimeCoefficient P
    let T := project r (packet S b)
    let D := project r (packet S (fun p => b p * parity (c p)))
    let C := project r (packet S (fun p => b p * c p))
    (T + D - 2*C)/6 = mass (-2) r S b c ∧
    (T - D)/6 = mass 0 r S b c / 3 ∧
    (T + D + C)/6 = mass 1 r S b c / 2 := by
  dsimp only
  simp only [read_packet hr S hs,mass, mul_sum,← sum_add_distrib,← sum_sub_distrib,
    Finset.sum_div]
  refine ⟨sum_congr rfl ?_,sum_congr rfl ?_,sum_congr rfl ?_⟩
  all_goals
    intro p _
    rcases possible P p with h|h|h <;> by_cases he : p%12 = r%12 <;>
      norm_num [h,he,parity] <;> ring

theorem field_shell (P : PlaceChoices) {m : ℕ} (hm : 46 ≤ m) :
    8 * project 1 (packet (shell m) (fun p => signedPrimeCoefficient P p * Real.log p)) =
      score (weight CommutatorField Upper) m := by
  have hs : ∀ p ∈ shell m, unit12 p := by
    intro p hp
    obtain ⟨hi,hprime⟩ := mem_filter.mp hp
    have hi' : m < 2*p := (mem_filter.mp hi).2
    have h2 : ¬ 2 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hprime).mp hd
      omega
    have h3 : ¬ 3 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hprime).mp hd
      omega
    unfold unit12
    omega
  rw [read_packet (by left; rfl : unit12 1) _ hs,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [weight_at_minimal P hm hp, restrictedMark]
  norm_num
  split <;> ring

end
end FieldTarget.PrimePairs.ClassReadout

#print axioms PrimeHorn.decoded_three_values
#print axioms FieldTarget.PrimePairs.ClassReadout.one_mark
#print axioms FieldTarget.PrimePairs.ClassReadout.read_packet
#print axioms FieldTarget.PrimePairs.ClassReadout.possible
#print axioms FieldTarget.PrimePairs.ClassReadout.recover
#print axioms FieldTarget.PrimePairs.ClassReadout.field_shell
