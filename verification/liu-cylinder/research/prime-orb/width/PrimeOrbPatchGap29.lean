import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchUncross
import Mathlib.Tactic.Ring

/-!
# Exact incidence and energy tests for a crossing replacement

We use the Quad, inc and potential of OpenAI math, Tensor/Diagonal/
PatchPolygon and PatchUncross (Apache-2.0, revision
0a7d702ba75db81ba09de7600adeefcd637588c1). The input widths are arbitrary
natural numbers. No width condition is inherited from a bundled Term.
-/

namespace PrimeOrb.PatchGap
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

variable {N u v k : ℕ} (q : Quad N)

def touches (i : ℕ) : Prop := i = q.a ∨ i = q.b ∨ i = q.c ∨ i = q.d

/-- Incidence is one at each of the four distinct sites and zero elsewhere. -/
theorem incident (i : ℕ) :
    (touches q i → q.cross (inc i) = 1) ∧
    (¬ touches q i → q.cross (inc i) = 0) := by
  have ab : q.a ≠ q.b := ne_of_lt q.ab
  have ac : q.a ≠ q.c := ne_of_lt (q.ab.trans q.bc)
  have ad : q.a ≠ q.d := ne_of_lt ((q.ab.trans q.bc).trans q.cd)
  have bc : q.b ≠ q.c := ne_of_lt q.bc
  have bd : q.b ≠ q.d := ne_of_lt (q.bc.trans q.cd)
  have cd : q.c ≠ q.d := ne_of_lt q.cd
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;>
      simp [Quad.cross, inc, Quad.e13, Quad.e24, ab, ac, ad, bc, bd, cd,
            Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd]
  · intro h
    simp only [touches, not_or] at h
    simp [Quad.cross, inc, Quad.e13, Quad.e24, h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem load_iff (core : ℕ → ℕ) :
    (∀ i, core i + (u * q.horiz (inc i) + v * q.vert (inc i)) ≤
            core i + k * q.cross (inc i)) ↔ u + v ≤ k := by
  constructor
  · intro h
    have ha := h q.a
    rw [q.horiz_inc, q.vert_inc, ← add_mul,
        (incident q q.a).1 (.inl rfl), mul_one, mul_one] at ha
    omega
  · intro h i
    rw [q.horiz_inc, q.vert_inc, ← add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- A fixed load ceiling permits any slack that is present at all four sites. -/
theorem ceiling_iff (core : ℕ → ℕ) (cap : ℕ) (hc : ∀ i, core i ≤ cap) :
    (∀ i, core i + (u * q.horiz (inc i) + v * q.vert (inc i)) ≤ cap) ↔
    ∀ i, touches q i → core i + (u + v) ≤ cap := by
  constructor
  · intro h i hi
    have hx := h i
    rwa [q.horiz_inc, q.vert_inc, ← add_mul, (incident q i).1 hi, mul_one] at hx
  · intro h i
    rw [q.horiz_inc, q.vert_inc, ← add_mul]
    by_cases hi : touches q i
    · rw [(incident q i).1 hi, mul_one]
      exact h i hi
    · rw [(incident q i).2 hi, mul_zero, add_zero]
      exact hc i

def A := q.b - q.a
def B := q.c - q.b
def C := q.d - q.c
def D := N - (q.d - q.a)

theorem positive : 0 < A q ∧ 0 < B q ∧ 0 < C q ∧ 0 < D q := by
  have := q.ab
  have := q.bc
  have := q.cd
  have := q.bound
  unfold A B C D
  omega

theorem gaps :
    q.horiz potential + 2 * (B q * D q) = q.cross potential ∧
    q.vert potential + 2 * (A q * C q) = q.cross potential ∧
    q.horiz potential + q.vert potential =
      q.cross potential + (A q + C q) * (B q + D q) := by
  have := q.ab
  have := q.bc
  have := q.cd
  have := q.bound
  have ra : q.b - q.a = A q := rfl
  have rb : q.c - q.b = B q := rfl
  have rc : q.d - q.c = C q := rfl
  have h₁ : q.c - q.a = A q + B q := by unfold A B; omega
  have h₂ : q.d - q.b = B q + C q := by unfold B C; omega
  have h₃ : q.d - q.a = A q + B q + C q := by unfold A B C; omega
  have h₄ : N - A q = B q + C q + D q := by unfold A B C D; omega
  have h₅ : N - B q = A q + C q + D q := by unfold A B C D; omega
  have h₆ : N - C q = A q + B q + D q := by unfold A B C D; omega
  have h₇ : N - (A q + B q) = C q + D q := by unfold A B C D; omega
  have h₈ : N - (B q + C q) = A q + D q := by unfold A B C D; omega
  have h₉ : N - (A q + B q + C q) = D q := by unfold A B C D; omega
  simp only [Quad.horiz, Quad.vert, Quad.cross, potential,
    Quad.e12, Quad.e23, Quad.e34, Quad.e14, Quad.e13, Quad.e24,
    h₁, h₂, h₃, ra, rb, rc, h₄, h₅, h₆, h₇, h₈, h₉]
  exact ⟨by ring, by ring, by ring⟩

/-- The legal update saves at least twice the local width. -/
theorem drop_two (h : u + v ≤ k) :
    (u * q.horiz potential + v * q.vert potential) + 2 * k ≤
      k * q.cross potential := by
  obtain ⟨ha, hb, hc, hd⟩ := positive q
  obtain ⟨hh, hv, _⟩ := gaps q
  have hd₁ := Nat.mul_pos hb hd
  have hd₂ := Nat.mul_pos ha hc
  have h₁ : q.horiz potential + 2 ≤ q.cross potential := by omega
  have h₂ : q.vert potential + 2 ≤ q.cross potential := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  calc
    _ = u * (q.horiz potential + 2) + v * (q.vert potential + 2) + r * 2 := by ring
    _ ≤ u * q.cross potential + v * q.cross potential + r * q.cross potential :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left u h₁) (Nat.mul_le_mul_left v h₂))
        (Nat.mul_le_mul_left r (by omega))
    _ = _ := by ring

/-- At positive width, a contraction requiring at least k bits in both
directions increases the energy in every placement of the four sites. -/
theorem both_large (hk : 0 < k) (hu : k ≤ u) (hv : k ≤ v) :
    k * q.cross potential < u * q.horiz potential + v * q.vert potential := by
  obtain ⟨ha, hb, hc, hd⟩ := positive q
  have h := (gaps q).2.2
  have : 0 < (A q + C q) * (B q + D q) := Nat.mul_pos (by omega) (by omega)
  calc
    _ < k * (q.horiz potential + q.vert potential) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hk
    _ = _ := Nat.mul_add _ _ _
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_right _ hv)

/-- Cyclic gaps 1, 1, 2k+1, 2k+1. -/
def placement (k : ℕ) : Quad (4*k + 4) :=
  ⟨0, 1, 2, 2*k+3, by decide, by decide, by omega, by omega⟩

theorem placement_cost (k : ℕ) :
    (placement k).horiz potential = (2*k+1)*(2*k+1)+4*(2*k+1)+1 ∧
    (placement k).vert potential = (placement k).horiz potential ∧
    (placement k).cross potential = (placement k).horiz potential + 2*(2*k+1) := by
  obtain ⟨hh, hv, _⟩ := gaps (placement k)
  have hA : A (placement k) = 1 := rfl
  have hB : B (placement k) = 1 := rfl
  have hC : C (placement k) = 2*k+1 := by simp [C, placement]
  have hD : D (placement k) = 2*k+1 := by simp [D, placement]; omega
  rw [hB, hD, one_mul] at hh
  rw [hA, hC, one_mul] at hv
  refine ⟨?_, by omega, hh.symm⟩
  simp only [Quad.horiz, Quad.e12, Quad.e34, potential, placement]
  rw [show 1 - 0 = (1 : ℕ) by decide, show 4*k+4-1 = 4*k+3 by omega,
      show 2*k+3-2 = 2*k+1 by omega, show 4*k+4-(2*k+1) = 2*k+3 by omega]
  ring

theorem increase (h : k < u + v) :
    k * (placement k).cross potential <
    u * (placement k).horiz potential + v * (placement k).vert potential := by
  obtain ⟨hh, hv, hx⟩ := placement_cost k
  rw [hv, ← add_mul, hx]
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right ((placement k).horiz potential)
    (show k + 1 ≤ u + v from h))
  rw [Nat.add_mul, one_mul, Nat.mul_add, Nat.add_lt_add_iff_left, hh]
  rw [show (2*k+1)*(2*k+1) = k*(2*(2*k+1))+(2*k+1) by ring]
  omega

theorem universal_iff (k u v : ℕ) :
    (∀ {n : ℕ} (p : Quad n), u * p.horiz potential + v * p.vert potential ≤
      k * p.cross potential) ↔ u + v ≤ k := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun e => (Nat.not_lt_of_ge (h (placement k))) (increase e))
  · intro h n p
    have := drop_two p h
    omega

/-- On the four-cycle all legal saturated updates attain the bound. -/
theorem square_sharp (h : u + v = k) :
    u * (placement 0).horiz potential + v * (placement 0).vert potential + 2*k =
    k * (placement 0).cross potential := by
  change u * 6 + v * 6 + 2*k = k * 8
  omega

theorem square_slack :
    7 * (placement 0).horiz potential + 0 * (placement 0).vert potential + 6 =
      6 * (placement 0).cross potential ∧ 6 < (7:ℕ) := by decide

end PrimeOrb.PatchGap

#print axioms PrimeOrb.PatchGap.load_iff
#print axioms PrimeOrb.PatchGap.ceiling_iff
#print axioms PrimeOrb.PatchGap.gaps
#print axioms PrimeOrb.PatchGap.drop_two
#print axioms PrimeOrb.PatchGap.both_large
#print axioms PrimeOrb.PatchGap.increase
#print axioms PrimeOrb.PatchGap.universal_iff
#print axioms PrimeOrb.PatchGap.square_sharp
#print axioms PrimeOrb.PatchGap.square_slack
