import Pair31

namespace PaintLaws.Products23
open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product
open S3Windows E31.Pair

variable {p q : ℕ}

theorem prime_cases (hp : p.Prime) (h : p ≠ 23) :
    (coeff true p = 2 ∧ coeff false p = 2) ∨
    (coeff true p = -1 ∧ coeff false p = 2) ∨
    (coeff true p = 0 ∧ coeff false p = 0) := by
  obtain ⟨g,hg⟩ := regular hp h
  obtain ⟨hm,ht⟩ := first_regular hp hg
  rw [hm, ht]
  by_cases hs : g.1 = true
  · norm_num [paint, parity, hs]
  · by_cases hr : g.2 = 0 <;> norm_num [paint, parity, hs, hr]

theorem split_iff (hp : p.Prime) (h : 23 < p) :
    coeff true p = 2 ↔ reps A p = 4 := by
  have hc : reps A p = 4 ↔ (reps A p : ℝ) = 4 := by norm_cast
  rw [hc, (counts hp.ne_zero).1]
  rcases prime_cases hp (by omega) with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> norm_num [a,b]

theorem signed (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q) :
    (reps A ↑(p*q : ℕ) : ℝ) - (reps B ↑(p*q : ℕ) : ℝ) =
      2 * coeff true p * coeff true q := by
  obtain ⟨a,b⟩ := counts (mul_ne_zero hp.ne_zero hq.ne_zero)
  rw [a,b,(multiplicative true).map_mul_of_coprime hc]
  ring

theorem table (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q)
    (hp' : 23 < p) (hq' : 23 < q) :
    (reps A ↑(p*q : ℕ) = 8 ↔ coeff true p = 2 ∧ coeff true q = 2) ∧
    (reps A ↑(p*q : ℕ) = 4 ↔ coeff true p = -1 ∧ coeff true q = -1) ∧
    (reps B ↑(p*q : ℕ) = 4 ↔
      (coeff true p = 2 ∧ coeff true q = -1) ∨ (coeff true p = -1 ∧ coeff true q = 2)) ∧
    (reps B ↑(p*q : ℕ) = 2 ↔ coeff true p = -1 ∧ coeff true q = -1) ∧
    (reps A ↑(p*q : ℕ) = 0 ∧ reps B ↑(p*q : ℕ) = 0 ↔ coeff true p = 0 ∨ coeff true q = 0) ∧
    ((reps A ↑(p*q : ℕ), reps B ↑(p*q : ℕ)) = (8,0) ∨
     (reps A ↑(p*q : ℕ), reps B ↑(p*q : ℕ)) = (4,2) ∨
     (reps A ↑(p*q : ℕ), reps B ↑(p*q : ℕ)) = (0,4) ∨
     (reps A ↑(p*q : ℕ), reps B ↑(p*q : ℕ)) = (0,0)) := by
  obtain ⟨a,b⟩ := counts (mul_ne_zero hp.ne_zero hq.ne_zero)
  rw [(multiplicative true).map_mul_of_coprime hc,
      (multiplicative false).map_mul_of_coprime hc] at a b
  rcases prime_cases hp (by omega) with ⟨s,t⟩ | ⟨s,t⟩ | ⟨s,t⟩ <;>
    rcases prime_cases hq (by omega) with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ <;>
    norm_num [s,t,u,v] at a b <;>
    norm_cast at a b <;>
    rw [a,b,s,u] <;> norm_num

theorem eight_iff (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q)
    (hp' : 23 < p) (hq' : 23 < q) :
    reps A ↑(p*q : ℕ) = 8 ↔ coeff true p = 2 ∧ coeff true q = 2 :=
  (table hp hq hc hp' hq').1

theorem eight_iff_counts (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q)
    (hp' : 23 < p) (hq' : 23 < q) :
    reps A ↑(p*q : ℕ) = 8 ↔ reps A p = 4 ∧ reps A q = 4 := by
  rw [eight_iff hp hq hc hp' hq', split_iff hp hp', split_iff hq hq']

theorem four_iff (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q)
    (hp' : 23 < p) (hq' : 23 < q) :
    reps A ↑(p*q : ℕ) = 4 ↔ coeff true p = -1 ∧ coeff true q = -1 :=
  (table hp hq hc hp' hq').2.1

#print axioms prime_cases
#print axioms split_iff
#print axioms signed
#print axioms table
#print axioms eight_iff
#print axioms eight_iff_counts
#print axioms four_iff
end PaintLaws.Products23
