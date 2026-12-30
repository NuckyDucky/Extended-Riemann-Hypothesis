import GreenQuatGuardPair

/-!
# What a strict-gap valuation forces, with every axiom explicit

Liu (2612.04369, §32.2) defines admissible valuations F(T; y) by:
* (A1) F = 0 on the zero tensor and when the positions coincide;
* (A2) monotone under restriction ≼ (nonzero tensors);
* (A3) additive under ⊗;
* (A4) monotone under the approximate order ≼_a (integral tensors);
* (A5) invariant under grouping legs;
* (A6) F(S + T) ≤ max(F(S), F(T)) + F(D_V(2)).
The pair distance is d(u, v) = F(D_uv(2))/log 2, and F(D_uv(q)) = d log q (Lemma 32.A).

Write S_L = T₀₂,₁₃(2^L) and T_L = T₀₁,₂₃(2^L) ⊕ T₀₃,₁₂(2^L), as in Lemma 32.3. Tensors are not
formalized here. Each axiom enters as the real inequality it yields, as a named hypothesis:
* `hS`: F(S_L) = L(d₀₂ + d₁₃) log 2, from (A3) and Lemma 32.A;
* `hT`: F(T_L) ≤ L·max(d₀₁ + d₂₃, d₀₃ + d₁₂)·log 2 + K, from (A2) and (A6), with K = F(D_V(2));
* `hK`: K ≤ M log 2 with M a spanning-tree length, from the Lemma 32.A contraction argument;
* `hA4`: S_L ≼_a T_L ⇒ F(S_L) ≤ F(T_L), from (A4).

`strict_gap_forces_M`: if the gap g is positive, then S_L ⋠_a T_L for every L with M < L·g.
`exists_block`: some such L exists.

So existence of any strict-gap admissible valuation implies the field-free statement
(M) ∃ L, S_L ⋠_a T_L.
Conversely, (M) together with Liu's Input 32.2 (separation) gives a strict-gap valuation; that is the
argument of his Prop. 32.4. That converse is not formalized here.

No OpenAI definitions. Tensor geometry: none (the tensor facts are hypotheses, named above).
-/
noncomputable section
namespace ClassChebotarev.AdmissibleSkeleton

theorem strict_gap_forces_M (d01 d02 d03 d12 d13 d23 K M : ℝ) (FS FT : ℕ → ℝ) (le : ℕ → Prop)
    (hA4 : ∀ L, le L → FS L ≤ FT L)
    (hS : ∀ L, FS L = L * (d02 + d13) * Real.log 2)
    (hT : ∀ L, FT L ≤ L * max (d01 + d23) (d03 + d12) * Real.log 2 + K)
    (hK : K ≤ M * Real.log 2)
    (L : ℕ) (hL : M < L * (d02 + d13 - max (d01 + d23) (d03 + d12))) :
    ¬ le L := by
  intro h
  have h1 := hA4 L h
  rw [hS L] at h1
  have h2 := hT L
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : (L : ℝ) * (d02 + d13 - max (d01 + d23) (d03 + d12)) * Real.log 2 ≤ M * Real.log 2 := by
    nlinarith
  have h4 := le_of_mul_le_mul_right h3 hlog
  linarith

theorem exists_block (d01 d02 d03 d12 d13 d23 M : ℝ)
    (hgap : 0 < d02 + d13 - max (d01 + d23) (d03 + d12)) :
    ∃ L : ℕ, M < L * (d02 + d13 - max (d01 + d23) (d03 + d12)) := by
  obtain ⟨L, hL⟩ := exists_nat_gt (M / (d02 + d13 - max (d01 + d23) (d03 + d12)))
  exact ⟨L, by rwa [div_lt_iff₀ hgap] at hL⟩

/-- **A strict-gap valuation forces (M).** -/
theorem strict_gap_gives_M (d01 d02 d03 d12 d13 d23 K M : ℝ) (FS FT : ℕ → ℝ) (le : ℕ → Prop)
    (hA4 : ∀ L, le L → FS L ≤ FT L)
    (hS : ∀ L, FS L = L * (d02 + d13) * Real.log 2)
    (hT : ∀ L, FT L ≤ L * max (d01 + d23) (d03 + d12) * Real.log 2 + K)
    (hK : K ≤ M * Real.log 2)
    (hgap : 0 < d02 + d13 - max (d01 + d23) (d03 + d12)) :
    ∃ L : ℕ, ¬ le L := by
  obtain ⟨L, hL⟩ := exists_block d01 d02 d03 d12 d13 d23 M hgap
  exact ⟨L, strict_gap_forces_M d01 d02 d03 d12 d13 d23 K M FS FT le hA4 hS hT hK L hL⟩

end ClassChebotarev.AdmissibleSkeleton
end

#print axioms ClassChebotarev.AdmissibleSkeleton.strict_gap_forces_M
#print axioms ClassChebotarev.AdmissibleSkeleton.exists_block
#print axioms ClassChebotarev.AdmissibleSkeleton.strict_gap_gives_M
