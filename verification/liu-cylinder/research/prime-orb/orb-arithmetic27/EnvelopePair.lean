import EnvelopeLaw

/-! ## The exact full alphabet, residue and second digit of each low pulse

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Envelope
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}



/-- The two input digits of a low pulse. The residue keeps the first coordinate. -/
def encode (Q : DigitPrime K) (x : ZMod Q.q × ZMod Q.q) :=
  Q.repOne x.1 + Q.α * Q.repOne x.2

@[simp] lemma encode_res (Q : DigitPrime K) (x : ZMod Q.q × ZMod Q.q) :
    Q.res (encode Q x) = x.1 := by simp [encode]

lemma second (Q : DigitPrime K) : Function.Injective (Q.red 2 ∘ encode Q) := by
  intro x y h
  have ha : x.1 = y.1 := by
    have e : Q.res (encode Q x) = Q.res (encode Q y) := by
      rw [← sub_eq_zero,← map_sub,Q.res_eq_zero]
      exact (Q.α_dvd_β (show 0 < 2 by decide)).trans
        (Q.red_eq_zero.mp ((map_sub (Q.red 2) _ _).trans (sub_eq_zero.mpr h)))
    simpa using e
  refine Prod.ext ha ?_
  change Q.red 2 (encode Q x) = Q.red 2 (encode Q y) at h
  rw [encode,encode,ha,map_add,map_add,add_right_inj] at h
  have eq := (Q.red_β_mul_eq (j:=1)).mp h
  simpa using eq

lemma encode_injective (Q : DigitPrime K) : Function.Injective (encode Q) :=
  (second Q).of_comp

def valuesAt (t : Low Q E) (u : ZMod Q.q) := {x ∈ Set.range t.x | Q.res x = u}

def Pair (t : Low Q E) : Prop := Set.range t.x = Set.range (encode Q)

variable {t : Low Q E}

lemma Pair.card (h : Pair t) : fullCount t = Q.q^2 := by
  rw [fullCount,h]
  rw [Nat.card_congr (Equiv.ofInjective (encode Q) (encode_injective Q)).symm,Nat.card_prod,
    Nat.card_zmod,pow_two]

lemma Pair.layer (h : Pair t) (u : ZMod Q.q) :
    Nat.card (valuesAt t u) = Q.q := by
  have eq : valuesAt t u = Set.range (fun y => encode Q (u,y)) := by
    unfold valuesAt
    rw [h]
    ext x
    constructor
    · rintro ⟨⟨⟨a,b⟩,rfl⟩,hx⟩
      rw [encode_res] at hx
      exact ⟨b,by rw [← hx]⟩
    · rintro ⟨b,rfl⟩
      exact ⟨⟨_,rfl⟩,encode_res Q (u,b)⟩
  have hi : Function.Injective (fun y => encode Q (u,y)) :=
    fun _ _ e => congrArg Prod.snd (encode_injective Q e)
  rw [eq,Nat.card_congr (Equiv.ofInjective _ hi).symm,Nat.card_zmod]

lemma Pair.residue (h : Pair t) : Nat.card (Set.range t.res) = Q.q := by
  have onto : Function.Surjective t.res := by
    intro u
    have mem : encode Q (u,0) ∈ Set.range t.x := by rw [h]; exact ⟨_,rfl⟩
    obtain ⟨e,he⟩ := mem
    exact ⟨e,by rw [Low.res,Function.comp_apply,he,encode_res]⟩
  rw [Set.range_eq_univ.mpr onto,Nat.card_univ,Nat.card_zmod]

lemma Pair.hidden_eq (h : Pair t) : hidden t = log Q.q := by
  rw [hidden,h.card,h.residue,Nat.cast_pow,log_pow]
  norm_num
  ring

lemma Pair.surplus_eq (h : Pair t) : surplus t = t.charge := by
  rw [surplus,h.card,Nat.cast_pow,log_pow,Low.charge_eq,Channel.widthGain]
  norm_num
  ring

#print axioms second
#print axioms Pair.card
#print axioms Pair.layer
#print axioms Pair.residue
#print axioms Pair.hidden_eq
#print axioms Pair.surplus_eq
end OrbArithmetic.Envelope
