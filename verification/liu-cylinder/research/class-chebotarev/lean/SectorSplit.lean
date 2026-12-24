import GreenQuatGuardPair

/-!
# The sector expansion behind Liu's Lemma 32.3, for one block

T = T₀₁,₂₃(q) ⊕ T₀₃,₁₂(q) carries a sector tag in every leg index (Fin q ⊕ Fin q). The direct sum is
zero on mixed sectors. A signed contraction with arbitrary matrices A_v (any integers, in particular
0, ±1) therefore splits into exactly two four-cycle terms of Liu's form (182):

  Σ_y T(y) Π_v A_v(y_v) = Σ_{i,j} A₀(inl i)A₁(inl i)A₂(inl j)A₃(inl j)
                         + Σ_{k,b} A₀(inr k)A₁(inr b)A₂(inr b)A₃(inr k).

The first is the term with alphabets (l, n − l) = (L, 0), the second (0, L). The matrices read the
sector tag, so each sector's slice is independent: this is why the shared-matrix correlation was
illusory. The general m uses distributivity of ⊗ over ⊕ (2^m sectors) and is not formalized here.

No OpenAI definitions. Tensor geometry: none.
-/
noncomputable section
namespace ClassChebotarev.SectorSplit

variable {q : ℕ}

/-- The direct sum T₀₁,₂₃(q) ⊕ T₀₃,₁₂(q) on sector-tagged indices. -/
def T : (Fin q ⊕ Fin q) → (Fin q ⊕ Fin q) → (Fin q ⊕ Fin q) → (Fin q ⊕ Fin q) → ℤ
  | .inl a, .inl b, .inl c, .inl d => if a = b ∧ c = d then 1 else 0
  | .inr a, .inr b, .inr c, .inr d => if a = d ∧ b = c then 1 else 0
  | _, _, _, _ => 0

/-- **Sector split.** One contraction of T equals one four-cycle term per sector. -/
theorem sector_split (A₀ A₁ A₂ A₃ : Fin q ⊕ Fin q → ℤ) :
    (∑ y₀, ∑ y₁, ∑ y₂, ∑ y₃, T y₀ y₁ y₂ y₃ * (A₀ y₀ * A₁ y₁ * A₂ y₂ * A₃ y₃)) =
      (∑ i, ∑ j, A₀ (.inl i) * A₁ (.inl i) * A₂ (.inl j) * A₃ (.inl j)) +
      (∑ k, ∑ b, A₀ (.inr k) * A₁ (.inr b) * A₂ (.inr b) * A₃ (.inr k)) := by
  simp only [Fintype.sum_sum_type, T, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    ite_mul, one_mul, ite_and]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    rw [Finset.sum_eq_single k (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp

end ClassChebotarev.SectorSplit
end

#print axioms ClassChebotarev.SectorSplit.sector_split
