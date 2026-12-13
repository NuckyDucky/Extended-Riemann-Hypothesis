import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Box
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A fixed price for enlarging a width box

For an archimedean radius R, the boxes of radii 2R and 3R have a simple
comparison. In each residue class modulo three take a point of the
larger box as origin and divide the differences by three. This injects
the class into the smaller box. The cost depends only on the degree.

The interface Box and WidthLE are from OpenAI math, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.OrbitResidueBox
open Real NumberField Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Activation.Extraction

variable (K : Type) [Field K] [NumberField K]

/-- All radii, all fields, with the full residue ring retained. -/
theorem count (h : ℝ) :
    Nat.card (WidthBox K (h + log 3)) ≤
      3 ^ Module.finrank ℚ K * Nat.card (WidthBox K (h + log 2)) := by
  classical
  let I : Ideal (𝓞 K) := Ideal.span {((3:ℕ) : 𝓞 K)}
  have hc : Nat.card (𝓞 K ⧸ I) = 3 ^ Module.finrank ℚ K := by
    change Ideal.absNorm (Ideal.span {((3:ℕ) : 𝓞 K)}) = _
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have : Finite (𝓞 K ⧸ I) := (Nat.card_pos_iff.mp (show 0 < Nat.card (𝓞 K ⧸ I) by
    rw [hc]; positivity)).2
  let q : WidthBox K (h + log 3) → (𝓞 K ⧸ I) := fun z => Ideal.Quotient.mk I z.val
  let base := Function.invFun q
  have diff (x : WidthBox K (h + log 3)) :
      ∃ y : WidthBox K (h + log 2), x.val - (base (q x)).val = 3 * y.val := by
    have he : q x = q (base (q x)) := (Function.invFun_eq ⟨x,rfl⟩).symm
    have hm : x.val - (base (q x)).val ∈ I := Ideal.Quotient.eq.mp he
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hm
    norm_num at hy
    refine ⟨⟨y,?_⟩,hy⟩
    intro σ
    have ht := (x.prop.sub_same (base (q x)).prop) σ
    rw [hy,map_mul,map_ofNat,norm_mul,exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<3),
      exp_log (by norm_num : (0:ℝ)<2)] at ht
    rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    norm_num at ht
    linarith only [ht]
  choose y hy using diff
  let f := fun x => (q x, y x)
  have hi : Function.Injective f := by
    intro x z he
    obtain ⟨hq,hy'⟩ := Prod.mk.inj he
    have hd := hy x
    rw [hq,hy',← hy z] at hd
    exact Subtype.ext (sub_left_inj.mp hd)
  have hcard := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod,hc] at hcard
  exact hcard

theorem log_count (h : ℝ) :
    log (Nat.card (WidthBox K (h + log 3))) ≤
      log (Nat.card (WidthBox K (h + log 2))) + Module.finrank ℚ K * log 3 := by
  have he := log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le (α := ℝ) |>.mpr (count K h))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity)
    (Nat.cast_pos.mpr Nat.card_pos).ne',log_pow,add_comm (_ * log 3)] at he
  exact he

end FieldTarget.OrbitResidueBox

#print axioms FieldTarget.OrbitResidueBox.count
#print axioms FieldTarget.OrbitResidueBox.log_count
