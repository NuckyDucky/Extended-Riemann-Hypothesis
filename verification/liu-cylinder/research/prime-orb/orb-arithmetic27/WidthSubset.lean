import WidthOutside

/-! ## An arbitrary subset, robust to the displacement and a trim -/
noncomputable section
namespace OrbArithmetic.Sampling
open Filter Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open FieldTarget.AxisInterior
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

namespace Frame

variable (F : Frame)

variable {F} {u : ℝ} {p : Nat.Primes} {i c : ℕ} {a : ℕ → ℕ}

lemma Address.keep (h : F.Address p i c) (hu : F.Near u) (hc : a i = c) :
    Deep (F.band a) F.margin (F.atPrime u p) := by
  subst c
  intro y hy
  have e := h.inside hu
  have sub := (F.band a).interval_subset
    (i := F.cell i (a i)) (mem_image_of_mem (fun j => F.cell j (a j)) h.mem)
  refine (interior_mono sub) ?_
  rw [interior_Icc]
  constructor <;> linarith only [abs_le.mp hy,e]

lemma Address.forced (h : F.Address p i c) (hu : F.Near u)
    (hit : F.atPrime u p ∈ (F.band a).carrier) : a i = c := by
  obtain ⟨t,ht,lo,hi⟩ := (F.band a).mem_carrier.mp hit
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  have e := h.inside hu
  by_contra ne
  have diff : i ≠ j ∨ c ≠ a j := by
    by_cases ij : i = j
    · exact Or.inr (by rw [← ij]; exact Ne.symm ne)
    exact Or.inl ij
  rcases F.separate h.mem hj diff with v|v
  · linarith only [lo,e.2,v,F.margin_pos]
  · linarith only [hi,e.1,v,F.margin_pos]

theorem read_at (F : Frame) (S : Nat.Primes → Prop) (a : ℕ → ℕ)
    (ha : ∀ i, a i ≤ F.r)
    (select : ∀ p i j, F.Address p i j → (a i = j ↔ S p)) :
      ∀ u, F.Near u → ∀ p : Nat.Primes,
      (F.atPrime u p ∈ (F.band a).carrier → F.Target p ∧ S p) ∧
      (F.Target p ∧ S p → Deep (F.band a) F.margin (F.atPrime u p)) := by
  refine fun u hu p => ⟨fun h => ?_,fun ⟨target,inS⟩ => ?_⟩
  · have target := hu.target (F.region a ha h)
    obtain ⟨i,c,addr⟩ := target.address
    exact ⟨target,(select p i c addr).mp (addr.forced hu h)⟩
  · obtain ⟨i,c,addr⟩ := target.address
    exact addr.keep hu ((select p i c addr).mpr inS)

theorem exact_read (F : Frame) (S : Nat.Primes → Prop) :
    ∃ a : ℕ → ℕ, (∀ i, a i ≤ F.r) ∧
      ∀ u, F.Near u → ∀ p : Nat.Primes,
      (F.atPrime u p ∈ (F.band a).carrier → F.Target p ∧ S p) ∧
      (F.Target p ∧ S p → Deep (F.band a) F.margin (F.atPrime u p)) := by
  obtain ⟨a,ha,select⟩ := F.pick S
  exact ⟨a,ha,F.read_at S a ha select⟩

end Frame

#print axioms Frame.Address.keep
#print axioms Frame.Address.forced
#print axioms Frame.read_at
#print axioms Frame.exact_read
end OrbArithmetic.Sampling
