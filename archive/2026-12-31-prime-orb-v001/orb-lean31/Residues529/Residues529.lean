import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace PrimeOrb.Residues529
open TrivSqZeroExt
abbrev F := ZMod 23
abbrev D := DualNumber F

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem mod_cubic : ∀ x : ZMod 529, x^3-x-1=0 ↔ x=348 := by decide

theorem base_no_sixth : ∀ a : F, a^2-a+1≠0 := by decide

theorem mod_no_sixth (x : ZMod 529) : x^2-x+1 ≠ 0 := by
  let π := ZMod.castHom (show 23 ∣ 529 by decide) (ZMod 23)
  intro h
  apply base_no_sixth (π x)
  simpa only [map_add,map_sub,map_pow,map_one,map_zero] using congrArg π h

theorem dual_no_sixth (x : D) : x^2-x+1 ≠ 0 := by
  intro h
  apply base_no_sixth (fst x)
  simpa only [pow_two,fst_add,fst_sub,fst_mul,fst_one,fst_zero] using congrArg fst h

lemma coordinates (x : D) :
    x^3-x-1=0 ↔ fst x^3-fst x-1=0 ∧ (3*fst x^2-1)*snd x=0 := by
  have he : ∀ y : D, y=0 ↔ fst y=0 ∧ snd y=0 := by
    intro y
    exact ⟨fun h => by rw [h]; exact ⟨rfl,rfl⟩,fun h => TrivSqZeroExt.ext h.1 h.2⟩
  rw [he]
  simp only [pow_succ,pow_zero,one_mul,fst_sub,snd_sub,DualNumber.snd_mul,fst_mul,fst_one,snd_one]
  ring_nf

theorem dual_cubic (x : D) :
    x^3-x-1=0 ↔ (fst x=3 ∧ snd x=0) ∨ fst x=10 := by
  have er : ∀ a : F, a^3-a-1=0 ↔ a=3 ∨ a=10 := by decide
  have e3 : ∀ b : F, (3*(3:F)^2-1)*b=0 ↔ b=0 := by decide
  have e10 : 3*(10:F)^2-1=0 := by decide
  rw [coordinates,er]
  by_cases ha : fst x=3
  · rw [ha,e3]
    simp [show (3:F) ≠ 10 by decide]
  by_cases hb : fst x=10
  · simp [hb,e10]
  simp [ha,hb]

theorem dual_card : Nat.card D=529 := by
  change Nat.card (F × F)=529
  rw [Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card]

def point (a b : F) : D := (a,b)
def roots := {x : D // x^3-x-1=0}

def encode : Option F → roots
  | none => ⟨point 3 0,(dual_cubic _).mpr (Or.inl ⟨rfl,rfl⟩)⟩
  | some b => ⟨point 10 b,(dual_cubic _).mpr (Or.inr rfl)⟩

def decode (x : roots) : Option F :=
  if fst x.val = 3 then none else some (snd x.val)

theorem dual_count : Nat.card {x : D // x^3-x-1=0}=24 := by
  have e : Option F ≃ roots := {
    toFun := encode
    invFun := decode
    left_inv := by
      intro b
      cases b with
      | none => simp [decode,encode,point]
      | some b => simp [decode,encode,point,show (10:F) ≠ 3 by decide]
    right_inv := by
      intro x
      apply Subtype.ext
      rcases (dual_cubic x.val).mp x.property with ⟨ha,hb⟩|ha
      · rw [decode,ite_eq_left ha]
        exact TrivSqZeroExt.ext ha.symm hb.symm
      · have hn : fst x.val≠3 := by rw [ha]; decide
        rw [decode,ite_eq_right hn]
        exact TrivSqZeroExt.ext ha.symm rfl }
  change Nat.card roots=24
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,ZMod.card]

#print axioms mod_cubic
#print axioms mod_no_sixth
#print axioms dual_no_sixth
#print axioms coordinates
#print axioms dual_cubic
#print axioms dual_card
#print axioms dual_count

end PrimeOrb.Residues529
