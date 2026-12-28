import WidthHard

/-! ## Exactly when two primes can give the same position -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

variable {P : Finset Nat.Primes} {ρ : ℝ} {r : ℕ}

/-- Arbitrary sets of real numbers, unrestricted by the geometry of a band. -/
def Separates (P : Finset Nat.Primes) (ρ : ℝ) : Prop :=
  ∀ S ⊆ P, ∃ A : Set ℝ, ∀ p ∈ P, ∀ u : ℝ, |u-1| ≤ ρ →
    (u*(p.val:ℝ) ∈ A ↔ p ∈ S)

/-- The full band and its core agree throughout the entire closed interval. -/
def Robust (s : Scale q sa) (r : ℕ) (ρ : ℝ) : Prop :=
  ∀ S ⊆ span s, ∃ t : Scale q sa, t.b = s.b ∧ t.m = s.m ∧ t.H = s.H ∧
    t.L.card ≤ r ∧ ∀ u : ℝ, |u-1| ≤ ρ →
      t.L.primes (u/t.X) = S ∧ t.core.primes (u/t.X) = S

lemma Robust.relax (law : Robust s r ρ) : Separates (span s) ρ := by
  intro S sub
  obtain ⟨t,_,_,_,_,read⟩ := law S sub
  refine ⟨(fun y : ℝ => y/t.X) ⁻¹' t.L.carrier,fun p _ u hu => ?_⟩
  rw [← (read u hu).1,Band.mem_primes,Set.mem_preimage]
  rw [div_mul_eq_mul_div]

theorem Separates.gap (h : Separates P ρ) {p t : Nat.Primes} (hp : p ∈ P) (ht : t ∈ P)
    (ne : p ≠ t) : ρ*((p.val:ℝ)+t.val) < |(t.val:ℝ)-p.val| := by
  obtain ⟨A,read⟩ := h {p} (singleton_subset_iff.mpr hp)
  have sp := add_pos (ppos p) (ppos t)
  let d := ((t.val:ℝ)-p.val)/(p.val+t.val)
  by_contra! e
  have hd : |d| ≤ ρ := by
    unfold d
    rw [abs_div,abs_of_pos sp,div_le_iff₀ sp]
    exact e
  have hit := (read p hp (1+d) (by simpa using hd)).mpr (mem_singleton_self _)
  have same : (1+d)*(p.val:ℝ) = (1-d)*(t.val:ℝ) := by
    unfold d
    field_simp
    ring
  rw [same] at hit
  have f := (read t ht (1-d) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg];exact hd)).mp hit
  exact ne (mem_singleton.mp f).symm

theorem separates_iff :
    Separates P ρ ↔ ∀ p ∈ P, ∀ t ∈ P, p ≠ t → ρ*((p.val:ℝ)+t.val) < |(t.val:ℝ)-p.val| := by
  refine ⟨fun h _ hp _ ht ne => h.gap hp ht ne,?_⟩
  intro h S sub
  refine ⟨{x | ∃ t ∈ S, ∃ v : ℝ, |v-1| ≤ ρ ∧ v*(t.val:ℝ) = x},?_⟩
  intro p hp u hu
  refine ⟨?_,fun ht => ⟨p,ht,u,hu,rfl⟩⟩
  rintro ⟨t,ht,v,hv,eq⟩
  by_contra no
  have ne : p ≠ t := by rintro rfl;exact no ht
  have edge {w z : ℝ} (a : |w-1| ≤ ρ) (b : 0 < z) : |w*z-z| ≤ ρ*z := by
    rw [← sub_one_mul,abs_mul,abs_of_pos b]
    exact mul_le_mul_of_nonneg_right a b.le
  have a := edge hu (ppos p)
  have b := edge hv (ppos t)
  rw [eq] at b
  have g := h p hp t (sub ht) ne
  apply g.not_ge
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a,b]

#print axioms Robust.relax
#print axioms Separates.gap
#print axioms separates_iff
end OrbArithmetic.Peak
