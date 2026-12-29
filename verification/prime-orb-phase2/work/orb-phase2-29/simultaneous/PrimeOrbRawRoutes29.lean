import PrimeOrbRawRank29

/-!
# Routing both diagonals through a square

Split each k-bit letter into a p-bit and q-bit part with q ≤ p.
The first parts meet on side 12, and the second parts meet on side 34.
The other two sides carry one part of each size. A smaller alphabet on
side 34 is embedded in the one on 12, as required by the Raw type.
-/

noncomputable section
namespace PrimeOrb.RawWitness.Routes
variable {k p q : ℕ}

def route (e : Label k ≃ Label p × Label q) (g : Pair q ↪ Label (2*p)) :
    Raw k where
  u := 2*p
  v := k
  t₁ a i t := if i = encode p ((e a).1,(e t).1) ∧ (e a).2 = (e t).2 then 1 else 0
  t₂ b i s := if i = encode p ((e s).1,(e b).1) ∧ (e b).2 = (e s).2 then 1 else 0
  t₃ c j s := if j = g ((e c).2,(e s).2) ∧ (e c).1 = (e s).1 then 1 else 0
  t₄ d j t := if j = g ((e t).2,(e d).2) ∧ (e d).1 = (e t).1 then 1 else 0

variable (e : Label k ≃ Label p × Label q) (g : Pair q ↪ Label (2*p))

theorem bits : Bits (route e g) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro x i a <;> simp only [route] <;> split <;> simp

theorem binary : Binary (route e g) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro x i a <;> simp only [route] <;> split <;> simp

private theorem summand (a b c d : Label k) (i j : Label (2*p)) (s t : Label k) :
    (route e g).t₁ a i t * (route e g).t₂ b i s *
      (route e g).t₃ c j s * (route e g).t₄ d j t =
    if i = encode p ((e a).1,(e b).1) ∧ j = g ((e a).2,(e b).2) ∧
        s = e.symm ((e a).1,(e b).2) ∧ t = e.symm ((e b).1,(e a).2)
      then target ((a,b),(c,d)) else 0 := by
  split
  · next h =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      have ea : a = c ↔ (e c).2 = (e a).2 ∧ (e c).1 = (e a).1 := by
        rw [eq_comm, ← e.injective.eq_iff, Prod.ext_iff, and_comm]
      have eb : b = d ↔ (e d).2 = (e b).2 ∧ (e d).1 = (e b).1 := by
        rw [eq_comm, ← e.injective.eq_iff, Prod.ext_iff, and_comm]
      simp [route, target, ea, eb, eq_comm (a := (e a).2), eq_comm (a := (e b).2),
        mul_ite, ite_and]
      split_ifs <;> rfl
  · next h =>
      simp only [route]
      split
      · next h₁ =>
          split
          · next h₂ =>
              split
              · next h₃ =>
                  split
                  · next h₄ =>
                      obtain ⟨has,htb⟩ := Prod.mk.inj ((encode p).injective (h₁.1.symm.trans h₂.1))
                      obtain ⟨hct,_⟩ := Prod.mk.inj (g.injective (h₃.1.symm.trans h₄.1))
                      exact (h ⟨by rw [h₁.1,htb], by rw [h₃.1,hct,← h₁.2,← h₂.2],
                        e.injective (by rw [e.apply_symm_apply, ← has.symm, h₂.2]),
                        e.injective (by rw [e.apply_symm_apply, ← htb, h₁.2])⟩).elim
                  · simp
              · simp
          · simp
      · simp

theorem exact_read (x : Quad k) : read (route e g) x = target x := by
  rcases x with ⟨⟨a,b⟩,c,d⟩
  let i₀ := encode p ((e a).1,(e b).1)
  let j₀ := g ((e a).2,(e b).2)
  let s₀ := e.symm ((e a).1,(e b).2)
  let t₀ := e.symm ((e b).1,(e a).2)
  trans ∑ i : Label (2*p), ∑ j : Label (2*p), ∑ s : Label k, ∑ t : Label k,
    if i = i₀ ∧ j = j₀ ∧ s = s₀ ∧ t = t₀ then target ((a,b),(c,d)) else 0
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    exact summand e g a b c d i j s t
  · simp [ite_and, Finset.sum_ite_irrel]

theorem exists_route (h : k = p + q) (hq : q ≤ p) :
    ∃ t : Raw k, t.u = 2*p ∧ t.v = k ∧ Bits t ∧ Binary t ∧ ∀ x, read t x = target x := by
  let e : Label k ≃ Label p × Label q :=
    Fintype.equivOfCardEq (by simp [Label, h, pow_add])
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (α := Pair q) (β := Label (2*p)) (by
      simp only [Pair, Label, Fintype.card_prod, Fintype.card_fin, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨route e g, rfl, rfl, bits e g, binary e g, exact_read e g⟩

theorem optimal_even (n : ℕ) :
    ∃ t : Raw (2*n), t.u = 2*n ∧ t.v = 2*n ∧ Bits t ∧ Binary t ∧
      (∀ x, read t x = target x) ∧
      ∀ s : Raw (2*n), (∀ x, read s x = target x) → t.u ≤ s.u ∧ t.v ≤ s.v := by
  obtain ⟨t,hu,hv,hb,hs,he⟩ := exists_route (two_mul n) (le_refl n)
  exact ⟨t,hu,hv,hb,hs,he,fun s h => by rw [hu,hv]; exact exact_widths s h⟩

theorem upper_odd (n : ℕ) :
    ∃ t : Raw (2*n+1), t.u = 2*n+2 ∧ t.v = 2*n+1 ∧ Bits t ∧ Binary t ∧
      ∀ x, read t x = target x := by
  obtain ⟨t,hu,hv,hb,hs,he⟩ := exists_route (k := 2*n+1) (p := n+1) (q := n)
    (by omega) (by omega)
  exact ⟨t,by omega,hv,hb,hs,he⟩

end PrimeOrb.RawWitness.Routes
end

#print axioms PrimeOrb.RawWitness.Routes.exact_read
#print axioms PrimeOrb.RawWitness.Routes.optimal_even
#print axioms PrimeOrb.RawWitness.Routes.upper_odd
