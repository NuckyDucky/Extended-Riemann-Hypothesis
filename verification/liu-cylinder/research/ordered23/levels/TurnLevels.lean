import TurnBasket
import Mass23
/-! Application to the actual Synthesis23.level sets.
The cardinality argument refines Synthesis23.fits using Residual23.width.
PF.criterion identifies the arithmetic class in the quadratic subfield. -/
namespace Plane23.Patch23
open Synthesis23 Finset

theorem protect_level {h y t : ℝ} (hh : h ≤ 1/10) :
    let S := level h y t
    ∃ k : ℕ → ℕ, (∀ p ∈ S, k p < 2*S.card+1) ∧
      (∀ p ∈ S, 0 < raw p ∧ raw p < nextRow p (k p)) ∧
      ∀ l ∈ S, ¬ (l:ℤ) ∣ ((ratio S k).den:ℤ) ∧
        ∀ e : ℕ, (l:ℤ)^e ∣ (ratio S k).num ↔ (l:ℤ)^e ∣ ∏ p ∈ S, residual p := by
  let S := level h y t
  change ∃ k : ℕ → ℕ, (∀ p ∈ S, k p < 2*S.card+1) ∧
      (∀ p ∈ S, 0 < raw p ∧ raw p < nextRow p (k p)) ∧
      ∀ l ∈ S, ¬ (l:ℤ) ∣ ((ratio S k).den:ℤ) ∧
        ∀ e : ℕ, (l:ℤ)^e ∣ (ratio S k).num ↔ (l:ℤ)^e ∣ ∏ p ∈ S, residual p
  by_cases two : 2 ∈ S
  · have eq : S = {2} := by
      ext p
      rw [mem_singleton]
      refine ⟨fun hp => ?_,fun e => e.symm ▸ two⟩
      have a := Residual23.width hh hp two
      have b := (support hp).1.choose.two_le
      omega
    rw [eq]
    refine ⟨fun _ => 0,fun _ _ => by simp,fun p hp =>
      increasing p _ (by simp at hp; omega),?_⟩
    intro l hl
    simp only [mem_singleton] at hl
    subst l
    simp only [ratio,prod_singleton]
    apply reduced (by decide : Nat.Prime 2) (a := residual 2)
      (b := shifted (left 2) (right 2) 0)
    · simp only [shifted,form]; decide +kernel
    · simp only [raw,residual,nextRow,shifted,form]; decide +kernel
  apply protect_all
  intro p hp
  obtain ⟨prime,hn,rest⟩ := (support hp).1
  refine ⟨prime,hn,(PF.criterion prime hn).mp ⟨prime,hn,rest⟩,?_⟩
  have ne : S.Nonempty := ⟨p,hp⟩
  let m := S.min' ne
  let N := S.max' ne
  have hm : m ∈ S := S.min'_mem ne
  have mn : m ≤ p := S.min'_le _ hp
  have small : 4*N < 5*m := Residual23.width hh (S.max'_mem ne) hm
  have lo : 3 ≤ m := by
    have := (support hm).1.choose.two_le
    have nm : m ≠ 2 := fun eq => two (eq ▸ hm)
    omega
  have sub : S ⊆ Icc m N := fun _ a => mem_Icc.mpr ⟨S.min'_le _ a,S.le_max' _ a⟩
  have bound := card_le_card sub
  rw [Nat.card_Icc] at bound
  omega

#print axioms protect_level
end Plane23.Patch23
