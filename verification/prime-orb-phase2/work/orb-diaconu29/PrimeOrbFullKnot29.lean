import PrimeOrbRecover29
import PrimeOrbKnotTail29

/-! A single finite prime set agrees exactly on every interval to its left.
No monotonicity of the signed reading is used. -/
noncomputable section
namespace PrimeOrb.Knot
open Finset FieldTarget.CylinderThesis.TurnPulse
open scoped Classical
set_option maxHeartbeats 1500000
variable (a : ℕ → ℝ) {L R y κ M : ℝ} {p : ℕ}

def pool (R : ℝ) : Finset ℕ := (Finset.range (⌊2*R⌋₊ + 1)).filter fun (p : ℕ) =>
  p.Prime ∧ (p:ℝ) ≤ 2*R

theorem include_iff : p ∈ pool R ↔ p.Prime ∧ (p:ℝ) ≤ 2*R := by
  rw [pool,mem_filter,mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_add_one_of_le (Nat.le_floor h.2),h⟩⟩

theorem primes (R : ℝ) (p : ℕ) (hp : p ∈ pool R) : p.Prime := (include_iff.mp hp).1

def full (y : ℝ) := signal (pool y) grid a (1/2) y

theorem stable (hy : y ≤ R) : full a y = signal (pool R) grid a (1/2) y := by
  have sub : pool y ⊆ pool R := by
    intro p hp
    obtain ⟨pr,le⟩ := include_iff.mp hp
    exact include_iff.mpr ⟨pr,by linarith⟩
  unfold full signal
  apply sum_subset sub
  intro p hp miss
  have pr := primes R p hp
  have big : 2*y < (p:ℝ) := lt_of_not_ge fun le => miss (include_iff.mpr ⟨pr,le⟩)
  have pos : 0 < grid p := Nat.cast_pos.mpr pr.pos
  have small : y / grid p ≤ 1/2 := (div_le_iff₀ pos).mpr (by unfold grid; linarith)
  rw [tent,max_eq_left (min_le_of_left_le (sub_nonpos.mpr small)),mul_zero]

def tests (b : ℝ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ((0 < a p ∧ b = p) ∨ (a p < 0 ∧ (b = (p:ℝ)/2 ∨ b = 2*p)))

theorem closed_interval (hl : 0 ≤ L) (hle : L ≤ R) (hm : 0 ≤ M)
    (left : within (full a) κ M L) (right : within (full a) κ M R)
    (test : ∀ b, tests a b → b ∈ Set.Icc L R → within (full a) κ M b) :
    ∀ y ∈ Set.Icc L R, within (full a) κ M y := by
  have pos : ∀ p ∈ pool R, 0 < grid p := fun i hi => Nat.cast_pos.mpr (primes R i hi).pos
  have eq (b : ℝ) (hb : b ≤ R) : within (full a) κ M b ↔
      within (signal (pool R) grid a (1/2)) κ M b := by
    unfold within
    rw [stable a hb]
  intro y hy
  rw [eq y hy.2]
  refine (transfer (pool R) grid a (by norm_num : (0:ℝ)<1/2) (by norm_num)
    pos hl hle hm).mpr ⟨(eq _ hle).mp left,(eq _ le_rfl).mp right,?_⟩ y hy
  intro b hb inside
  apply (eq b inside.2).mp
  refine test b ?_ inside
  obtain ⟨q,hq,h⟩ := locate (pool R) grid a (by norm_num : (0:ℝ)<1/2)
    (by norm_num) pos hb
  refine ⟨q,primes R q hq,?_⟩
  unfold grid at h
  rcases h with h|⟨neg,h|h⟩
  · exact .inl h
  · exact .inr ⟨neg,.inl (by linarith)⟩
  · exact .inr ⟨neg,.inr (by linarith)⟩

theorem sample_stable (ht : y+1/2 ≤ R) :
    sample (full a) y = sample (signal (pool R) grid a (1/2)) y := by
  rw [sample_eq,sample_eq,stable a (by linarith : y-1/2 ≤ R),stable a ht,
    stable a (by linarith : y ≤ R)]

theorem all_primes (hp : p.Prime) :
    sample (full a) (p/2) = a p / (4*p) ∧
    sample (full a) p = -3*a p / (8*p) ∧
    sample (full a) (2*p) = a p / (8*p) := by
  let T : ℝ := 2*p+1/2
  have pos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have mem : p ∈ pool T := include_iff.mpr ⟨hp,by dsimp [T]; linarith⟩
  rw [sample_stable a (by dsimp [T]; linarith : (p:ℝ)/2+1/2 ≤ T),
    sample_stable a (by dsimp [T]; linarith : (p:ℝ)+1/2 ≤ T),
    sample_stable a (le_refl T : 2*(p:ℝ)+1/2 ≤ T)]
  exact recover (pool T) a (primes T) mem

theorem positive (hp : p.Prime) :
    0 < sample (full a) p ↔ a p < 0 := by
  have pos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  rw [(all_primes a hp).2.1,lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end PrimeOrb.Knot
end
#print axioms PrimeOrb.Knot.stable
#print axioms PrimeOrb.Knot.closed_interval
#print axioms PrimeOrb.Knot.all_primes
#print axioms PrimeOrb.Knot.positive


/-! Eventual signed-envelope equivalence for the complete first-power sum.
For nonnegative weights the tests reduce to the contributing centres. -/
noncomputable section
namespace PrimeOrb.Knot
open Finset FieldTarget.CylinderThesis.TurnPulse
open scoped Classical
set_option maxHeartbeats 1100000
variable (a : ℕ → ℝ) {κ M : ℝ}

theorem bounded_tail (hk : 0 ≤ κ) (hm : 0 ≤ M)
    (short : ∃ B : ℝ, ∀ b, tests a b → b ≤ B) :
    ∃ Y : ℝ, ∀ y ≥ Y, within (full a) κ M y := by
  obtain ⟨B,bound⟩ := short
  have active (p : ℕ) (hp : p.Prime) (ne : a p ≠ 0) :
      ∃ b : ℝ, tests a b ∧ (p:ℝ) ≤ 2*b := by
    rcases lt_or_gt_of_ne ne with neg|pos
    · exact ⟨(p:ℝ)/2,⟨p,hp,.inr ⟨neg,.inl rfl⟩⟩,by linarith⟩
    · exact ⟨p,⟨p,hp,.inl ⟨pos,rfl⟩⟩,by linarith [Nat.cast_nonneg (α:=ℝ) p]⟩
  refine ⟨max 0 (4*B),fun y hy => ?_⟩
  obtain ⟨lo,hi⟩ := max_le_iff.mp hy
  have zero : full a y = 0 := by
    unfold full signal
    apply sum_eq_zero
    intro p hp
    by_cases ha : a p = 0
    · rw [ha,zero_mul]
    have pp := primes y p hp
    have big := KnotTail.bounded (tests a) a active B bound y hi p pp ha
    have pos : 0 < grid p := Nat.cast_pos.mpr pp.pos
    have two : 2 ≤ y/grid p := (le_div_iff₀ pos).mpr big
    rw [tent,max_eq_left (min_le_of_right_le (by linarith : 1-1/2*(y/grid p) ≤ 0)),mul_zero]
  unfold within
  rw [zero]
  exact add_nonneg (mul_nonneg hk lo) (mul_nonneg hm (Real.sqrt_nonneg _))

theorem eventual (hk : 0 ≤ κ) (hm : 0 ≤ M) :
    (∃ X : ℝ, ∀ x ≥ X, within (full a) κ M x) ↔
    (∃ X : ℝ, ∀ x ≥ X, tests a x → within (full a) κ M x) :=
  KnotTail.tail (tests a) (within (full a) κ M)
    (fun _ _ hl le => closed_interval a hl le hm) (bounded_tail a hk hm)

theorem eventual_nonneg (hk : 0 ≤ κ) (hm : 0 ≤ M) (ha : ∀ p, Nat.Prime p → 0 ≤ a p) :
    (∃ X : ℝ, ∀ x ≥ X, within (full a) κ M x) ↔
      ∃ X : ℝ, ∀ p : ℕ, p.Prime → X ≤ p → 0 < a p → within (full a) κ M p := by
  rw [eventual a hk hm]
  constructor
  · rintro ⟨X,h⟩
    exact ⟨X,fun p hp le pos => h p le ⟨p,hp,.inl ⟨pos,rfl⟩⟩⟩
  · rintro ⟨X,h⟩
    refine ⟨X,?_⟩
    rintro x hx ⟨p,hp,⟨pos,rfl⟩|⟨neg,_⟩⟩
    · exact h p hp hx pos
    · exact ((ha p hp).not_gt neg).elim
end PrimeOrb.Knot
end
#print axioms PrimeOrb.Knot.bounded_tail
#print axioms PrimeOrb.Knot.eventual
#print axioms PrimeOrb.Knot.eventual_nonneg

