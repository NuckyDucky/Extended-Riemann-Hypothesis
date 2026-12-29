import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchPolygon
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchUncross

namespace PrimeOrb.Intervals29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

variable {N : ℕ}

/-- Charge a strand once when its endpoints are on opposite sides. -/
def charge (S : Slice) (e : Edge N) : ℕ := if Edge.cuts S e then 1 else 0

private def bit (x y : Bool) : ℕ := if x != y then 1 else 0

private theorem patterns : ∀ a b c d : Bool,
    (bit a b + bit c d ≤ bit a c + bit b d ∧
     bit b c + bit a d ≤ bit a c + bit b d) ↔
    ¬ (a = c ∧ b = d ∧ a ≠ b) := by decide

/-- For an arbitrary slice the only failures are the two alternating patterns. -/
theorem criterion (q : Quad N) (S : Slice) :
    (q.horiz (charge S) ≤ q.cross (charge S) ∧
     q.vert (charge S) ≤ q.cross (charge S)) ↔
    ¬ (S q.a = S q.c ∧ S q.b = S q.d ∧ S q.a ≠ S q.b) :=
  patterns (S q.a) (S q.b) (S q.c) (S q.d)

/-- The upstream band includes the left endpoint and excludes the right.
No range or order assumptions on the endpoints are necessary. -/
theorem interval (q : Quad N) (a b : ℕ) :
    q.horiz (charge (band a b)) ≤ q.cross (charge (band a b)) ∧
    q.vert (charge (band a b)) ≤ q.cross (charge (band a b)) := by
  apply (criterion q (band a b)).mpr
  rintro ⟨hac, hbd, hne⟩
  have hab := q.ab
  have hbc := q.bc
  have hcd := q.cd
  apply hne
  by_cases h : a ≤ q.a ∧ q.a < b
  · have ha : band a b q.a = true := by simp [band, h]
    have hc := hac.symm.trans ha
    simp only [band, decide_eq_true_eq] at hc
    have hb : a ≤ q.b ∧ q.b < b := by omega
    simp [band, h, hb]
  · by_cases k : a ≤ q.b ∧ q.b < b
    · have hb : band a b q.b = true := by simp [band, k]
      have hd := hbd.symm.trans hb
      simp only [band, decide_eq_true_eq] at hd
      have hc : a ≤ q.c ∧ q.c < b := by omega
      rw [hac]
      simp [band, hc, k]
    · simp [band, h, k]

theorem complement (S : Slice) :
    charge (N := N) (fun i => !(S i)) = charge S := by
  funext e
  cases hs : S e.src <;> cases ht : S e.tgt <;> simp [charge, Edge.cuts, hs, ht]

theorem outside (q : Quad N) (a b : ℕ) :
    let f := charge (N := N) (fun i => !(band a b i))
    q.horiz f ≤ q.cross f ∧ q.vert f ≤ q.cross f := by
  dsimp only
  rw [complement (band a b)]
  exact interval q a b

/-- A disjoint union of two singleton bands defeats both inequalities. -/
theorem alternating :
    let q : Quad 4 := ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide⟩
    let f := charge (N := 4) (fun i => band 0 1 i || band 2 3 i)
    q.horiz f = 2 ∧ q.vert f = 2 ∧ q.cross f = 0 := by decide

#print axioms criterion
#print axioms interval
#print axioms complement
#print axioms outside
#print axioms alternating
end PrimeOrb.Intervals29
