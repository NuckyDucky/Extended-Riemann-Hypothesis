import Mathlib

/-!
# Two-sided tests on the cylinder crossing

The crossing target on ordered words is `Y((a,b),(c,d)) = [a = c ∧ b = d]`. Nick's
`CylinderProjection.project` lifts a projected vector with one fixed fourth letter:
`f(a,b,c,d) = [d = q] · g b · F(a,c)`. That test needs `r` linear conditions on the `N`
unknowns `g`, with `g q ≠ 0`. (`project`'s hypothesis bounds the rank of all `N · r`
columns, because `q` is not known in advance.)

The two-sided test `f(a,b,c,d) = F(a,c) · H(b,d)` needs `r` linear conditions on the
`N²` unknowns of `H`, with `tr H ≠ 0`. Its pairing with the target is `tr F · tr H`.
`project` is the case `H(b,d) = g b · [d = q]`. In both, the remaining difficulty is the
same: a short kernel vector must avoid one hyperplane. `two_sided` takes the existence of
`H` as a hypothesis.

The statement is over any finite alphabet and any integer readings. Instantiating it as
Nick's `Separates C t` (with `L := Label w`, `R j := read (t j)` and `M * M' ≤ 2^(C*w)`)
is a short corollary not yet written in Lean, since no 4.37 build of `CylinderRelation`
is available to this checker. It uses no OpenAI definitions.
-/

namespace ClassChebotarev.TwoSided
open Finset

variable {L : Type*} [Fintype L] [DecidableEq L] {r : ℕ}

abbrev Pair (L : Type*) := L × L
abbrev Quad (L : Type*) := Pair L × Pair L

def target (x : Quad L) : ℤ := if x.1.1 = x.2.1 ∧ x.1.2 = x.2.2 then 1 else 0

/-- Apply `F` to the first and third letters. -/
def measure (F : Pair L → ℤ) (Y : Quad L → ℤ) (b d : L) : ℤ :=
  ∑ p : Pair L, F p * Y ((p.1, b), (p.2, d))

def tr (F : Pair L → ℤ) : ℤ := ∑ a, F (a, a)

def twoTest (F H : Pair L → ℤ) (x : Quad L) : ℤ := F (x.1.1, x.2.1) * H (x.1.2, x.2.2)

theorem pairing (F H : Pair L → ℤ) (Y : Quad L → ℤ) :
    ∑ x, twoTest F H x * Y x = ∑ q : Pair L, H q * measure F Y q.1 q.2 := by
  have e : ∀ q : Pair L, H q * measure F Y q.1 q.2 =
      ∑ p : Pair L, twoTest F H ((p.1, q.1), (p.2, q.2)) * Y ((p.1, q.1), (p.2, q.2)) := by
    intro q
    simp only [measure, twoTest, mul_sum]
    exact sum_congr rfl fun p _ => by ring
  simp_rw [e]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun x : Quad L => ((x.1.2, x.2.2), (x.1.1, x.2.1)),
     fun y => ((y.2.1, y.1.1), (y.2.2, y.1.2)), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

theorem measure_target (F : Pair L → ℤ) (b d : L) :
    measure F target b d = if b = d then tr F else 0 := by
  by_cases h : b = d
  · subst h
    simp only [measure, target, Fintype.sum_prod_type, and_true, if_true, tr]
    refine sum_congr rfl fun a _ => ?_
    simp [mul_ite]
  · simp [measure, target, h]

theorem target_pairing (F H : Pair L → ℤ) :
    ∑ x, twoTest F H x * target x = tr F * tr H := by
  rw [pairing]
  simp only [measure_target, mul_ite, mul_zero]
  rw [Fintype.sum_prod_type]
  simp only [sum_ite_eq, mem_univ, ite_true]
  rw [← sum_mul]
  exact mul_comm _ _

/-- **Two-sided separation.** If `F` and `H` are bounded, both have nonzero trace, and `H` is
orthogonal to every projected reading, the two-sided test separates the target from the
readings with height at most `M * M'`. -/
theorem two_sided (R : Fin r → Quad L → ℤ) (F H : Pair L → ℤ) {M M' : ℤ}
    (hF : ∀ p, |F p| ≤ M) (hH : ∀ q, |H q| ≤ M')
    (kill : ∀ j, ∑ q : Pair L, H q * measure F (R j) q.1 q.2 = 0)
    (liveF : tr F ≠ 0) (liveH : tr H ≠ 0) :
    ∃ f : Quad L → ℤ, (∀ x, |f x| ≤ M * M') ∧ (∀ j, ∑ x, f x * R j x = 0) ∧
      ∑ x, f x * target x ≠ 0 := by
  refine ⟨twoTest F H, fun x => ?_, fun j => ?_, ?_⟩
  · unfold twoTest
    rw [abs_mul]
    exact mul_le_mul (hF _) (hH _) (abs_nonneg _) ((abs_nonneg _).trans (hF (x.1.1, x.2.1)))
  · rw [pairing]; exact kill j
  · rw [target_pairing]; exact mul_ne_zero liveF liveH

/-- `project`'s lift is the rank-one case `H(b,d) = g b · [d = q]`. -/
theorem lift_is_two_sided (F : Pair L → ℤ) (g : L → ℤ) (q : L) (x : Quad L) :
    twoTest F (fun p => if p.2 = q then g p.1 else 0) x =
      if x.2.2 = q then g x.1.2 * F (x.1.1, x.2.1) else 0 := by
  by_cases h : x.2.2 = q <;> simp [twoTest, h, mul_comm]

end ClassChebotarev.TwoSided

#print axioms ClassChebotarev.TwoSided.two_sided
#print axioms ClassChebotarev.TwoSided.target_pairing
#print axioms ClassChebotarev.TwoSided.lift_is_two_sided
