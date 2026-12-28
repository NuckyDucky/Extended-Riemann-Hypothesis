import OrbEmbedded
import DedekindSolvableClosure

/-! A pair of rational readings and a single irrational reading.
Either test can be used in the normal closure of the target itself. -/
noncomputable section
namespace PrimeOrb.Embedded
open FieldTarget NumberField
open FieldTarget.PrimePairs FieldTarget.PrimePairs.RelativeSelector
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open ArtinPrimitiveRootsConjecture
open scoped Classical
set_option linter.concreteInstances false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [IsGalois ℚ K] [Fintype Gal(K/ℚ)] (i : k →+* K)

theorem two {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1)
    (different : a ≠ b)
    (left : Single.Quiet (Module.finrank ℚ K) (weight i a))
    (right : Single.Quiet (Module.finrank ℚ K) (weight i b)) :
    DedekindZetaRH k := by
  apply RelativeERH.from_right
  intro f hf z hl hu hit
  obtain ⟨F,hF,_⟩ := existsContinuation ℚ
  have num (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
      (cap : Single.Quiet (Module.finrank ℚ K) (weight i t)) :
      (t:ℂ) * orderPerDegree k f z = orderPerDegree ℚ F z := by
    have e := Single.zero (analytic i ht ht' hf hF) (sign K ht ht' hf hF) cap hl hu
    have hn : (normal k K t:ℂ) ≠ 0 := by exact_mod_cast (normal_pos k K ht ht').ne'
    rw [residue,div_eq_zero_iff] at e
    exact sub_eq_zero.mp (e.resolve_right hn)
  have eq := (num a ha ha' left).trans (num b hb hb' right).symm
  exact different (Complex.ofReal_injective (mul_right_cancel₀ (order_detects hf hit) eq))

end

def canonical (k : Type) [Field k] [NumberField k] (t : ℝ) : Prop :=
  let K := RationalNormalClosure k
  letI : Fintype Gal(K/ℚ) := Fintype.ofFinite _
  Single.Quiet (Module.finrank ℚ K) (weight (algebraMap k K) t)

theorem single_field (k : Type) [Field k] [NumberField k] (test : canonical k LiuOneWeight.θ) :
    DedekindZetaRH k := by
  let K := RationalNormalClosure k
  let : Fintype Gal(K/ℚ) := Fintype.ofFinite _
  exact one (algebraMap k K) test

theorem pair_field (k : Type) [Field k] [NumberField k]
    (test : canonical k (1/2)) (test' : canonical k (1/3)) : DedekindZetaRH k := by
  let K := RationalNormalClosure k
  let : Fintype Gal(K/ℚ) := Fintype.ofFinite _
  exact two (algebraMap k K) (a := 1/2) (b := 1/3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) test test'

theorem conclusion (tests : ∀ (k : Type) [Field k] [NumberField k], canonical k LiuOneWeight.θ) :
    _root_.ExtendedRiemannHypothesis.Statement := by
  intro k _ _
  obtain ⟨f,hf,_⟩ := existsContinuation k
  refine ⟨f,hf.entire,hf.eqOn,fun z hp hz => ?_⟩
  rcases lt_or_ge z.re 1 with hu|hu
  · have hne : z ≠ 1 := by rintro rfl; simp at hu
    exact single_field k (tests k) _ (continuation_dedekind hf) z hp hu
      ((meromorphicZeta_zero_iff hne).mpr hz)
  · exact (AxisLayer.right hf hu hz).elim

#print axioms two
#print axioms single_field
#print axioms pair_field
#print axioms conclusion
end PrimeOrb.Embedded
