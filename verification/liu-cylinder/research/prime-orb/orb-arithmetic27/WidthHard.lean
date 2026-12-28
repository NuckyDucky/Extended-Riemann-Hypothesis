import WidthCompact
import WidthAlternating

/-! ## Near-optimal worst-case selection cost -/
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


open OrbArithmetic.Sampling

/-- The upper factor-q range of the primes physically available at the center. -/
def shell (s : Scale q sa) : Finset Nat.Primes :=
  (span s).filter (fun p => s.b*s.X < (p.val:ℝ)*q)

def Center (s : Scale q sa) (S : Finset Nat.Primes) :=
  s.L.primes (1/s.X) = S ∧ s.core.primes (1/s.X) = S

/-- The prescribed pattern is fixed before the competing band and its partition.
Even matching this one position needs a piece per prime of the upper shell. -/
theorem hard_selection (s : Scale q sa) (hq : q.Prime) :
    ∃ S ⊆ span s, ∀ t : Scale q sa, t.b = s.b → t.m = s.m →
      Center t S → (shell s).card ≤ t.L.card := by
  let : LinearOrder Nat.Primes := inferInstanceAs (LinearOrder {p : ℕ // Nat.Prime p})
  let n := (shell s).card
  let e : Fin n → Nat.Primes := fun i => (shell s).orderEmbOfFin rfl i.rev
  have dec : StrictAnti e := fun _ _ h =>
    ((shell s).orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr h)
  have mem (i : Fin n) : e i ∈ span s ∧ s.b*s.X < ((e i).val:ℝ)*q :=
    mem_filter.mp ((shell s).orderEmbOfFin_mem rfl i.rev)
  let S := (univ.filter fun i : Fin n => i.val%2 = 0).image e
  have tag (i : Fin n) : e i ∈ S ↔ i.val%2 = 0 := by
    unfold S
    rw [mem_image]
    constructor
    · rintro ⟨j,hj,h⟩
      exact dec.injective h ▸ (mem_filter.mp hj).2
    · exact fun h => ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  refine ⟨S,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact (mem i).1
  intro t b m reads
  have tx : t.X = s.X := by rw [t.X_eq,s.X_eq,b,m]
  have q1 : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  let x (i : Fin n) : ℝ := 1/t.X * (e i).val
  apply Alternating.count (x:=x) (Q:=(q:ℝ)) (b:=(s.b:ℝ))
  refine ⟨q1,t.regL.fundamental,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    rw [← b]
    exact (t.regL.subset hz).2
  · intro i j h
    exact mul_lt_mul_of_pos_left (by exact_mod_cast
      (show (e j).val < (e i).val from dec h)) (one_div_pos.mpr t.X_pos)
  · exact fun i => mul_pos (one_div_pos.mpr t.X_pos) (ppos (e i))
  · intro i
    dsimp only [x]
    rw [tx,one_div,inv_mul_eq_div,div_mul_eq_mul_div,lt_div_iff₀ s.X_pos]
    exact (mem i).2
  · intro i
    dsimp only [x]
    rw [tx,one_div,inv_mul_eq_div,div_lt_iff₀ s.X_pos]
    exact ((mem_span s).mp (mem i).1).2
  · intro i hi
    have core : e i ∈ t.core.primes (1/t.X) := reads.2.symm ▸ (tag i).mpr hi
    exact t.regL.buffer (x i) (t.core.mem_primes.mp core) _ (by rw [sub_self,abs_zero];positivity)
  · intro i hi h
    have on : e i ∈ t.L.primes (1/t.X) := t.L.mem_primes.mpr h
    rw [reads.1] at on
    exact hi ((tag i).mp on)

def Universal (s : Scale q sa) (r : ℕ) : Prop :=
  ∀ S ⊆ span s, ∃ t : Scale q sa, t.b = s.b ∧ t.m = s.m ∧ t.H = s.H ∧
    t.L.card ≤ r ∧ Reads t S

theorem upper_pieces (s : Scale q sa) (hq : q.Prime) :
    Universal s (max 1 (span s).card) := by
  intro S h
  obtain ⟨t,b,m,hH,_,read,le⟩ := compact_selection s hq S h
  exact ⟨t,b,m,hH,le,read⟩

theorem lower_pieces (hq : q.Prime) {r : ℕ} (law : Universal s r) :
    (shell s).card ≤ r := by
  obtain ⟨S,h,g⟩ := hard_selection s hq
  obtain ⟨t,b,m,_,size,eq⟩ := law S h
  exact (g t b m (eq 1 (phase_at _))).trans size

#print axioms hard_selection
#print axioms upper_pieces
#print axioms lower_pieces
end OrbArithmetic.Peak
