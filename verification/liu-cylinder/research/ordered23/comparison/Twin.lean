import OrbitStep
/- Two separately eligible outputs. Each of them can use a read of the other.
   No change to the originally installed low family. -/
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [IsGalois ℚ K] {q : ℕ} {P : ScaleParams}
  {s : Scale q P} {V : View Plane L} {n : ℕ} {S : Sensors (𝓞 K) L}

def twin (g : Gal(K/ℚ)) (y : Fin n → L → 𝓞 K) (j : Fin (n+n)) : L → 𝓞 K :=
  Sum.elim (fun k => g • y k) (fun k => g⁻¹ • y k) (finSumFinEquiv.symm j)

def both (g : Gal(K/ℚ)) (p : Nat.Primes) := primeWeight (1 : Gal(K/ℚ)) p + primeWeight g p

theorem lanes (g : Gal(K/ℚ)) (hn : g ≠ 1) (hc : g^3 = 1)
    (eq : primeWeight g⁻¹ = primeWeight g)
    (y : Fin n → L → 𝓞 K)
    (cert : ∀ (t : Gal(K/ℚ)) j, Eligible s t⁻¹ V S (t • y j))
    (j : Fin (n+n)) :
    ∃ (a : Gal(K/ℚ)) (F : Finset Gal(K/ℚ)),
      primeWeight a = primeWeight g ∧ pooled F = both g ∧
      (∀ t ∈ F, ∃ k, t • twin g y j = twin g y k) ∧ Eligible s a V S (twin g y j) := by
  have sq : g*g = g⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    exact (show g*g*g = g^3 by rw [pow_succ,pow_two]).trans hc
  have rev : g⁻¹*g⁻¹ = g := by simpa using congrArg Inv.inv sq
  obtain ⟨i,rfl⟩ := (@finSumFinEquiv n n).surjective j
  cases i with
  | inl i =>
    refine ⟨g⁻¹,{1,g},eq,?_,?_,by simpa only [twin,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,inv_inv] using cert g i⟩
    · funext p
      simp [pooled,both,Ne.symm hn]
    · intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with ht|ht <;> subst t
      · exact ⟨(@finSumFinEquiv n n) (.inl i),by funext l; simp [Pi.smul_apply]⟩
      · exact ⟨(@finSumFinEquiv n n) (.inr i),by
          simp only [twin,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
          funext l
          simp only [Pi.smul_apply,← mul_smul,sq]⟩
  | inr i =>
    refine ⟨g,{1,g⁻¹},rfl,?_,?_,by simpa only [twin,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,inv_inv] using cert g⁻¹ i⟩
    · funext p
      simp [pooled,both,Ne.symm (inv_ne_one.mpr hn),eq]
    · intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with ht|ht <;> subst t
      · exact ⟨(@finSumFinEquiv n n) (.inr i),by funext l; simp [Pi.smul_apply]⟩
      · exact ⟨(@finSumFinEquiv n n) (.inl i),by
          simp only [twin,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
          funext l
          simp only [Pi.smul_apply,← mul_smul,rev]⟩

#print axioms lanes
end Orbit23
