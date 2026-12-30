import OrbIntervals29

namespace PrimeOrb.Endpoints29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open PrimeOrb.Intervals29
variable {N : ℕ}

def zband (l r : ℤ) : Slice := fun i => decide (l ≤ (i : ℤ) ∧ (i : ℤ) < r)

theorem clipped (l r : ℤ) : zband l r = band l.toNat r.toNat := by
  funext i
  have h : (l ≤ (i : ℤ) ∧ (i : ℤ) < r) ↔ (l.toNat ≤ i ∧ i < r.toNat) := by omega
  exact decide_eq_decide.mpr h

def Both (q : Quad N) (f : Edge N → ℕ) : Prop :=
  q.horiz f ≤ q.cross f ∧ q.vert f ≤ q.cross f

theorem endpoints (q : Quad N) (l r : ℤ) : Both q (charge (zband l r)) := by
  rw [clipped]
  exact interval q _ _

theorem exterior (q : Quad N) (l r : ℤ) :
    Both q (charge (fun i => !(zband l r i))) := by
  rw [complement (zband l r)]
  exact endpoints q l r

/-- Counting the two cuts separately works even for overlapping intervals. -/
theorem additive (q : Quad N) (l r u v : ℤ) :
    Both q (fun e => charge (zband l r) e + charge (zband u v) e) := by
  have h := endpoints q l r
  have k := endpoints q u v
  simp only [Both, Quad.horiz, Quad.vert, Quad.cross] at h k ⊢
  omega

def unionBand (l r u v : ℤ) : Slice := fun i => zband l r i || zband u v i

/-- For ordered disjoint bands, the only obstruction is alternating membership.
The middle excluded letter is in the gap and the fourth excluded letter
is outside the two bands. -/
def Alternates (q : Quad N) (l r u v : ℤ) : Prop :=
  (l ≤ (q.a : ℤ) ∧ (q.a : ℤ) < r ∧ r ≤ (q.b : ℤ) ∧ (q.b : ℤ) < u ∧
    u ≤ (q.c : ℤ) ∧ (q.c : ℤ) < v ∧ v ≤ (q.d : ℤ)) ∨
  ((q.a : ℤ) < l ∧ l ≤ (q.b : ℤ) ∧ (q.b : ℤ) < r ∧ r ≤ (q.c : ℤ) ∧
    (q.c : ℤ) < u ∧ u ≤ (q.d : ℤ) ∧ (q.d : ℤ) < v)

private theorem alt_bits : ∀ a b c d : Bool,
    (a = c ∧ b = d ∧ a ≠ b) ↔
    ((a = true ∧ ¬ b = true ∧ c = true ∧ ¬ d = true) ∨
     (¬ a = true ∧ b = true ∧ ¬ c = true ∧ d = true)) := by decide

theorem disjoint_iff (q : Quad N) (l r u v : ℤ) (hr : r ≤ u) :
    Both q (charge (unionBand l r u v)) ↔ ¬ Alternates q l r u v := by
  have hab := q.ab
  have hbc := q.bc
  have hcd := q.cd
  unfold Both
  rw [criterion, alt_bits]
  apply not_congr
  simp only [unionBand, Bool.or_eq_true, zband, decide_eq_true_eq, Alternates]
  omega

theorem disjoint_complement_iff (q : Quad N) (l r u v : ℤ) (hr : r ≤ u) :
    Both q (charge (fun i => !(unionBand l r u v i))) ↔ ¬ Alternates q l r u v := by
  rw [complement (unionBand l r u v)]
  exact disjoint_iff q l r u v hr

theorem adjacent (q : Quad N) (l r v : ℤ) :
    Both q (charge (unionBand l r r v)) := by
  rw [disjoint_iff q l r r v le_rfl]
  unfold Alternates
  omega

#print axioms clipped
#print axioms endpoints
#print axioms exterior
#print axioms additive
#print axioms alt_bits
#print axioms disjoint_iff
#print axioms disjoint_complement_iff
#print axioms adjacent
end PrimeOrb.Endpoints29
