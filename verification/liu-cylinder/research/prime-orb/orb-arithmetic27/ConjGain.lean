import ConjPlaces

/-! ## Every rotated label backed in the same band contributes to the gain -/
noncomputable section
namespace OrbArithmetic.Directions
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points OrbArithmetic.Layers
open OAI.NumberTheory.Transcendence.Arith

variable {K L A : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}

lemma gain {j : ℕ} {g : Gal(K/ℚ)} {gain : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (back : Backs T z B j) (keep : Preserves S T)
    {Ω : Finset (Gal(K/ℚ))} {l : Fin n}
    (avail : ∀ u ∈ Ω, ∃ l', u • z l = z l')
    (dis : Disjoint s.core.carrier B.carrier)
    (enough : ∀ x ∈ Set.Icc a (9*b),
      h + gain ≤ s.m * s.core.weight x (primeWeight g) + ∑ u ∈ Ω, B.weight x (primeWeight u) ∧
      ∀ p ∈ s.core.primes x, s.m < p.val)
    (he : Eligible s g V S (z l)) :
    Gain.Gains T V (z l) (strip j ha hb) a (9*b) (h+gain) := by
  obtain ⟨η,hη,old⟩ := back
  obtain ⟨ρ,hρ,cert⟩ := he T keep
  refine ⟨min ρ η,lt_min hρ hη,a,ha,?_⟩
  intro x hx
  have hx₀ := ha.trans_le hx.1
  obtain ⟨D,tag,weight,places⟩ := select s.core B dis g Ω s.m x
  refine ⟨D,tag,(enough x hx).1.trans_eq weight.symm,?_⟩
  intro v hv
  rcases places v hv with ⟨htag,hp,hf⟩ | ⟨htag,hp,u,hu,hf⟩
  · have cut := (enough x hx).2 v.resPrime hp
    rw [htag]
    refine ⟨cut.le,?_⟩
    apply Bose.VTag.mono (@cert v hf cut x hx₀ (s.core.mem_primes.mp hp))
    intro f hcert y hy hnear
    have hy₀ := ha.trans_le hy.1
    exact (strip_upper j ha hb _).trans ((mul_le_mul_of_nonneg_right
      (by linarith only [slope_high j] : slope j ≤ 3/4) hy₀.le).trans
      (hcert y hy₀ (le_min_iff.mp hnear).1))
  · rw [htag]
    refine ⟨v.resPrime.property.one_lt.le,?_⟩
    obtain ⟨l',e⟩ := avail u hu
    obtain ⟨t,ht,hs⟩ := old _ (B.mem_primes.mp hp) l'
    have held : T.Has (u • z l) t := by rw [e]; exact ht
    apply Bose.VTag.of_tag (held.frobTag V hf)
    intro y hy hnear
    rw [PL.rescale_apply,Tent.mask_profile]
    exact (strip_upper j ha hb _).trans (pull_slope hs hx₀
      (by exact_mod_cast v.resPrime.property.pos) (ha.trans_le hy.1) (le_min_iff.mp hnear).2)

#print axioms gain
end OrbArithmetic.Directions
