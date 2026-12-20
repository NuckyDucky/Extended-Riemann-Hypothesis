import EllipsePowers

/-!
Serre's trace coefficient at p^k is the k-th symmetric power trace.
Its sign alone detects the identity in the permutation action on three
letters. The Euler recurrence is an explicit arithmetic input here.
The ramified factor of the -23 case is treated separately.
-/
namespace FieldTarget.CylinderThesis.Ellipse
open S3Windows

def wheel (k : ℕ) : ℤ :=
  if k%3 = 0 then 1 else if k%3 = 1 then -1 else 0
def alternate (k : ℕ) : ℤ := if 2 ∣ k then 1 else 0

theorem wheel_rec (k : ℕ) : wheel (k+2) = -wheel (k+1) - wheel k := by
  unfold wheel
  split_ifs <;> omega

theorem alternate_rec (k : ℕ) : alternate (k+2) = alternate k := by
  unfold alternate
  split_ifs <;> omega

def traceAt (g : G) (k : ℕ) : ℤ :=
  if paint g = -2 then (k:ℤ)+1 else if paint g = 0 then alternate k else wheel k

theorem joint_values : ∀ g : G, (paint g = -2 ∧ parity g = 1) ∨
    (paint g = 0 ∧ parity g = -1) ∨ (paint g = 1 ∧ parity g = 1) := by
  simp only [G,Prod.forall]
  decide

theorem trace_init (g : G) : traceAt g 0 = 1 ∧ traceAt g 1 = -paint g := by
  rcases paint_values g with he | he | he <;> norm_num [traceAt,he,alternate,wheel]

theorem trace_rec (g : G) (k : ℕ) :
    traceAt g (k+2) = -paint g * traceAt g (k+1) - parity g * traceAt g k := by
  rcases joint_values g with ⟨he,hp⟩|⟨he,hp⟩|⟨he,hp⟩ <;>
    norm_num [traceAt,he,hp,wheel_rec,alternate_rec]
  ring

def EulerLaw (f : ℕ → ℤ) (g : G) : Prop :=
  f 0 = 2 ∧ f 1 = -2 * paint g ∧ ∀ k : ℕ,
    f (k+2) = -paint g * f (k+1) - parity g * f k

theorem trace_unique {f : ℕ → ℤ} {g : G} (h : EulerLaw f g) (k : ℕ) :
    f k = 2 * traceAt g k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [h.1,(trace_init g).1]; norm_num
  | one => rw [h.2.1,(trace_init g).2]; ring
  | more k ha hb => rw [h.2.2 k,trace_rec,ha,hb]; ring

theorem identity_values : hits e e = 6 ∧ hits (true,0) e = 0 ∧ hits (false,1) e = 0 :=
  by decide

theorem trace_positive (g : G) (k : ℕ) :
    hits (power g k) e = if 0 < 2 * traceAt g k then 6 else 0 := by
  obtain ⟨h1,h2,h3⟩ := identity_values
  rw [all_hits]
  rcases paint_values g with he|he|he
  · simp only [traceAt,baseAt,he,ite_true,h1]
    split_ifs <;> omega
  · by_cases hk : 2 ∣ k <;> norm_num [traceAt,baseAt,he,mirrorAt,alternate,hk,h1,h2]
  · by_cases hk : 3 ∣ k
    · have hm : k % 3 = 0 := by omega
      norm_num [traceAt,baseAt,he,turnAt,wheel,hk,hm,h1]
    · have hm : k % 3 ≠ 0 := by omega
      by_cases hr : k%3 = 1 <;> norm_num [traceAt,baseAt,he,turnAt,wheel,hk,hm,hr,h3]

theorem single_sign {f : ℕ → ℤ} {g : G} (h : EulerLaw f g) (k : ℕ) :
    hits (power g k) e = if 0 < f k then 6 else 0 := by
  rw [trace_positive,trace_unique h k]

theorem sign_iff {f : ℕ → ℤ} {g : G} (h : EulerLaw f g) (k : ℕ) :
    0 < f k ↔ power g k = e := by
  have hh := single_sign h k
  have hs : ∀ a : G, hits a e = if a = e then 6 else 0 := by
    simp only [G,Prod.forall]
    decide
  rw [hs] at hh
  split_ifs at hh <;> simp_all

noncomputable def shellSequence (p : ℤ) (k : ℕ) := diff (p^k)

theorem shell_sign {p : ℤ} {g : G} (h : EulerLaw (shellSequence p) g) (k : ℕ) :
    reps B (p^k) < reps A (p^k) ↔ power g k = e := by
  simpa only [shellSequence,diff,sub_pos] using sign_iff h k

theorem ramified {f : ℕ → ℤ} (h₀ : f 0 = 2) (hs : ∀ k, f (k+1) = f k) (k : ℕ) :
    (if 0 < f k then (3:ℤ) else 0) = 3 := by
  have hc : f k = 2 := by
    induction k with
    | zero => exact h₀
    | succ k ih => exact (hs k).trans ih
  norm_num [hc]

#print axioms trace_unique
#print axioms trace_positive
#print axioms single_sign
#print axioms shell_sign
#print axioms ramified
end FieldTarget.CylinderThesis.Ellipse
