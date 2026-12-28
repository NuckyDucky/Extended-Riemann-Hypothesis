/- Private Lean 4.37 adaptation of OAI.NumberTheory.Transcendence.Arith.Local.CpEmb.
OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1. Apache 2.0. See classical/LICENSE.
Private import names. See classical/sources.tsv. -/
module

public import OAI.NumberTheory.Transcendence.Arith.Local.Action
public import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
# Embeddings into the p-adic complex field
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

variable {p : ℕ} [Fact p.Prime]

variable {K : Type*} [Field K]

lemma exists_qpbar_comp [CharZero K] [Algebra.IsAlgebraic ℚ K] (i : K →+* ℂ_[p]) :
    ∃ j : K →+* Qpbar p, (algebraMap (Qpbar p) ℂ_[p]).comp j = i := by
  obtain ⟨j,hj⟩ := (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits ℂ_[p] (Qpbar p)
    (fun _ => IsAlgClosed.splits _)).surjective i.toRatAlgHom
  exact ⟨j.toRingHom, RingHom.ext fun x => DFunLike.congr_fun hj x⟩

variable [NumberField K]

lemma ofHom_cp_comp (j : K →+* Qpbar p) :
    PPlace.ofHom p ((algebraMap (Qpbar p) ℂ_[p]).comp j) = PPlace.ofHom p j :=
  PPlace.ofHom_postcomp j (IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) ℂ_[p])

lemma ofHom_cp_eq_iff (i i' : K →+* ℂ_[p]) :
    PPlace.ofHom p i = PPlace.ofHom p i' ↔ ∃ g : GQp p, ∀ x, g • i x = i' x := by
  obtain ⟨j,rfl⟩ := exists_qpbar_comp i
  obtain ⟨j',rfl⟩ := exists_qpbar_comp i'
  simp only [ofHom_cp_comp, PPlace.ofHom_eq_iff_exists_aut, RingHom.comp_apply,
    ← algebraMap_gqp_apply, (algebraMap (Qpbar p) ℂ_[p]).injective.eq_iff]

end OAI.NumberTheory.Transcendence.Arith.Local
