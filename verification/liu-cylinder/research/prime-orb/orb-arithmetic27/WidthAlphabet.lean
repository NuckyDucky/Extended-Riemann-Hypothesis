import WidthCylinder

/-! ## The exact number of messages distinguished by the first cylinder

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Spectrum
open OrbArithmetic.Thin OrbArithmetic.Radix
open scoped Classical
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

open OrbDelay OrbDelay.SignCount
open OrbArithmetic.Cylinders OrbArithmetic.Signed
variable {d b k n : ℕ}

/-- Classes of one signed block and the unaltered tail. -/
abbrev Alphabet (d b : ℕ) :=
    (Slots d b → Set.range (obs (d := d) true)) × Tail d b

def room (d b : ℕ) :=
    (6*7^(3^d-1))^(b / 3^(d+1)) * 2^(b % 3^(d+1))

def key (e : Packing d b) (x : ZMod (2^b)) : Alphabet d b :=
  (fun j => ⟨obs true ((e x).1 j), _,rfl⟩, (e x).2)

private lemma cardinality {X : Type} {i : Fintype X} {n : ℕ}
    (h : @Fintype.card X i = n) : Nat.card X = n :=
  (@Nat.card_eq_fintype_card X i).trans h

theorem size (d b : ℕ) : Fintype.card (Alphabet d b) = room d b := by
  rw [Fintype.card_prod,Fintype.card_fun,← Nat.card_eq_fintype_card
    (α := Set.range (obs (d := d) true)), cardinality (classCount d)]
  simp [Slots,Tail,room]

theorem onto_key (e : Packing d b) : Function.Surjective (key e) := by
  rintro ⟨f,t⟩
  choose u hu using fun j => (f j).property
  refine ⟨e.symm (u,t), ?_⟩
  refine Prod.ext (funext fun j => Subtype.ext ?_) ?_
  · change obs true ((e (e.symm (u,t))).1 j) = (f j).val
    rw [e.apply_symm_apply]
    exact hu j
  · change (e (e.symm (u,t))).2 = t
    rw [e.apply_symm_apply]

def sends (d b k : ℕ) (e : Packing d b) :=
  ∃ enc : ZMod (2^k) → ZMod (2^b), Function.Injective (key e ∘ enc)

theorem capacity (e : Packing d b) : sends d b k e ↔ 2^k ≤ room d b := by
  rw [← size,← ZMod.card (2^k)]
  constructor
  · rintro ⟨enc,hi⟩
    exact Fintype.card_le_of_injective _ hi
  intro h
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le h
  obtain ⟨u,hu⟩ := (onto_key e).hasRightInverse
  exact ⟨u ∘ j,fun x y hxy => j.injective ((hu (j x)).symm.trans (hxy.trans (hu (j y))))⟩

variable (P R : Type) [Field P] [Field R] [IsAlgClosed P] [IsAlgClosed R]
  [CharP P 277] [CharP R 139]

theorem same_report (e : Packing d b) (t u : Choices d b n) (x y : Words b n) :
    first P R e t x = first P R e u y ↔ ∀ i, key e (x i) = key e (y i) := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [first_eq,first_eq]
  unfold report key
  rw [Prod.mk.injEq,Prod.mk.injEq,funext_iff,funext_iff]
  refine and_congr (forall_congr' fun j => ?_) Iff.rfl
  rw [Signed.agree]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem robust (e : Packing d b) {enc : ZMod (2^k) → ZMod (2^b)}
    (hi : Function.Injective (key e ∘ enc)) (t u : Choices d b n)
    {x y : Words k n} (h : first P R e t (enc ∘ x) = first P R e u (enc ∘ y)) : x = y :=
  funext fun i => hi ((same_report P R e t u _ _).mp h i)

include P R in
theorem operational (e : Packing d b) :
    (∃ enc : ZMod (2^k) → ZMod (2^b), ∀ (n : ℕ) (t u : Choices d b n) (x y : Words k n),
      first P R e t (enc ∘ x) = first P R e u (enc ∘ y) → x = y) ↔ 2^k ≤ room d b := by
  rw [← capacity e]
  constructor
  · rintro ⟨enc,valid⟩
    refine ⟨enc,fun x y h => ?_⟩
    let t : Choices d b 1 := fun _ _ _ => ordinary d
    exact congrFun (valid 1 t t (fun _ => x) (fun _ => y)
      ((same_report P R e t t _ _).mpr (fun _ => h))) 0
  rintro ⟨enc,hi⟩
  exact ⟨enc,fun _ t u _ _ h => robust P R e hi t u h⟩

theorem sizes : room 3 81 = 56324882025886525833894 ∧
    2^75 ≤ room 3 81 ∧ room 3 81 < 2^76 ∧
    room 3 86 < 2^81 ∧ 2^81 ≤ room 3 87 ∧
    2^151 ≤ room 3 162 ∧ room 3 162 < 2^152 := by decide +kernel

theorem coding (e : Packing 3 81) (v : Packing 3 87) (p : Packing 3 162) :
    sends 3 81 75 e ∧ ¬ sends 3 81 76 e ∧ sends 3 87 81 v ∧ sends 3 162 151 p := by
  obtain ⟨_,a,b,_,c,d,_⟩ := sizes
  exact ⟨(capacity e).mpr a, fun h => b.not_ge ((capacity e).mp h),
    (capacity v).mpr c,(capacity p).mpr d⟩

#print axioms size
#print axioms onto_key
#print axioms capacity
#print axioms same_report
#print axioms robust
#print axioms operational
#print axioms sizes
#print axioms coding
end OrbArithmetic.Spectrum
