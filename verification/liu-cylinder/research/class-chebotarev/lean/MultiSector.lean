import GreenQuatGuardPair

/-!
# The m-block sector expansion (Liu, Lemma 32.3, the 2^m sectors)

Let T₀ be a four-leg block tensor on sector-tagged indices α ⊕ β that vanishes whenever its four legs
are not all in the same sector. That holds for T₀₁,₂₃ ⊕ T₀₃,₁₂ (`SectorSplit.T`, `split_T_mixed`). Its
m-th tensor power is T^{⊗m}(y) = Π_t T₀(y₀ t, y₁ t, y₂ t, y₃ t), with leg indices y_v : ι → α ⊕ β and
blocks ι.

* `pow_mixed`: T^{⊗m}(y) = 0 unless the four legs carry the same sector pattern W : ι → Bool.
* `sector_sum`: for **any** contraction weight G, Σ_y T^{⊗m}(y)·G(y) = Σ_W Σ_{y : all patterns = W}
  T^{⊗m}(y)·G(y). This is the decomposition into 2^{|ι|} sectors used in Lemma 32.3.
* `split_T_mixed`: the direct sum of `SectorSplit` satisfies the hypothesis.

On each sector W, the one-block identity (`SectorSplit.sector_split`) applies blockwise and gives a
four-cycle summand with alphabets of sizes L·|W| and L·(m − |W|). That last identification, and the
assembly into Liu's count J·2^{m+2r}, remain to be formalized.

No OpenAI definitions. Tensor geometry: none.
-/
noncomputable section
namespace ClassChebotarev.MultiSector
open Finset
open scoped Classical

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]

/-- The sector pattern of a leg index. -/
def pat (y : ι → α ⊕ β) : ι → Bool := fun t => (y t).isLeft

/-- The m-th tensor power of a four-leg block tensor. -/
def tpow (T₀ : α ⊕ β → α ⊕ β → α ⊕ β → α ⊕ β → ℤ) (y : Fin 4 → ι → α ⊕ β) : ℤ :=
  ∏ t, T₀ (y 0 t) (y 1 t) (y 2 t) (y 3 t)

/-- The block tensor vanishes on mixed sectors. -/
def Unmixed (T₀ : α ⊕ β → α ⊕ β → α ⊕ β → α ⊕ β → ℤ) : Prop :=
  ∀ a b c d, ¬ (b.isLeft = a.isLeft ∧ c.isLeft = a.isLeft ∧ d.isLeft = a.isLeft) → T₀ a b c d = 0

theorem pow_mixed (T₀ : α ⊕ β → α ⊕ β → α ⊕ β → α ⊕ β → ℤ) (hT : Unmixed T₀)
    (y : Fin 4 → ι → α ⊕ β) (h : ¬ ∀ v, pat (y v) = pat (y 0)) : tpow T₀ y = 0 := by
  push_neg at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨t, ht⟩ : ∃ t, (y v t).isLeft ≠ (y 0 t).isLeft := by
    by_contra hc
    push_neg at hc
    exact hv (funext hc)
  apply prod_eq_zero (mem_univ t)
  apply hT
  intro ⟨h1, h2, h3⟩
  apply ht
  fin_cases v
  · rfl
  · exact h1
  · exact h2
  · exact h3

/-- **The 2^m sectors.** -/
theorem sector_sum (T₀ : α ⊕ β → α ⊕ β → α ⊕ β → α ⊕ β → ℤ) (hT : Unmixed T₀)
    (G : (Fin 4 → ι → α ⊕ β) → ℤ) :
    ∑ y, tpow T₀ y * G y =
      ∑ W : ι → Bool, ∑ y, (if ∀ v, pat (y v) = W then tpow T₀ y * G y else 0) := by
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : ∀ v, pat (y v) = pat (y 0)
  · rw [sum_eq_single (pat (y 0))]
    · rw [if_pos h]
    · intro W _ hW
      rw [if_neg]
      intro hall
      exact hW ((hall 0).symm)
    · intro hn; exact absurd (mem_univ _) hn
  · rw [pow_mixed T₀ hT y h, zero_mul]
    symm
    apply sum_eq_zero
    intro W _
    split_ifs <;> simp

/-- The direct sum T₀₁,₂₃ ⊕ T₀₃,₁₂ is unmixed. -/
def splitT {q : ℕ} : Fin q ⊕ Fin q → Fin q ⊕ Fin q → Fin q ⊕ Fin q → Fin q ⊕ Fin q → ℤ
  | .inl a, .inl b, .inl c, .inl d => if a = b ∧ c = d then 1 else 0
  | .inr a, .inr b, .inr c, .inr d => if a = d ∧ b = c then 1 else 0
  | _, _, _, _ => 0

theorem split_T_mixed {q : ℕ} : Unmixed (splitT (q := q)) := by
  intro a b c d h
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d <;>
    simp_all [splitT]

end ClassChebotarev.MultiSector
end

#print axioms ClassChebotarev.MultiSector.pow_mixed
#print axioms ClassChebotarev.MultiSector.sector_sum
#print axioms ClassChebotarev.MultiSector.split_T_mixed
