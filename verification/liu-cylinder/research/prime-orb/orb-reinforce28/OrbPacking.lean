module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Box
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Residue

/-!
## Packing actual carries

A representative separates the copies. Multiplication by the generator
retains the smaller carry inside each copy. The same code packs differences,
placing the representative on one of the two endpoints. Uses the digit
prime and box APIs of OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. No price, analytic estimate or tensor law is needed here.
-/

@[expose] public section
noncomputable section
namespace PrimeOrb.Packing
open NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) {h H : ℝ} {j : ℕ}

abbrev Difference (K : Type) [Field K] [NumberField K] (h : ℝ) :=
  ↥(Set.range fun x : WidthBox K h × WidthBox K h => x.1.val - x.2.val)

def space (j : ℕ) (h H : ℝ) : Prop :=
  j * Q.c + Q.C + log 2 ≤ H - h

def label (j : ℕ) (r : ZMod (Q.q^j)) (x : 𝓞 K) := Q.rep j r + Q.β j * x

theorem recover (r : ZMod (Q.q^j)) (x : 𝓞 K) : Q.red j (label Q j r x) = r := by
  rw [label,map_add,Q.red_rep,Q.red_eq_zero.mpr (dvd_mul_right _ _),add_zero]

theorem split {r t : ZMod (Q.q^j)} {x y : 𝓞 K}
    (e : label Q j r x = label Q j t y) : r = t ∧ x = y := by
  have a := congrArg (Q.red j) e
  rw [recover,recover] at a
  subst t
  exact ⟨rfl,mul_left_cancel₀ (Q.β_ne_zero j) (add_left_cancel e)⟩

theorem fits (hh : 0 ≤ h) (room : space Q j h H)
    (r : ZMod (Q.q^j)) (x : WidthBox K h) : WidthLE (label Q j r x.val) H := by
  have a := (Q.width_rep j r).mono (le_add_of_nonneg_right hh)
  exact (a.add_same ((Q.width_β j).mul x.property)).mono (by unfold space at room; linarith)

def pack (hh : 0 ≤ h) (room : space Q j h H) :
    ZMod (Q.q^j) × WidthBox K h → WidthBox K H :=
  fun v => ⟨_,fits Q hh room v.1 v.2⟩

theorem pack_injective (hh : 0 ≤ h) (room : space Q j h H) :
    Function.Injective (pack Q hh room) := by
  intro x y e
  have z := split Q (show label Q j x.1 x.2.val = label Q j y.1 y.2.val from
    congrArg Subtype.val e)
  exact Prod.ext z.1 (Subtype.ext z.2)

def packDiff (hh : 0 ≤ h) (room : space Q j h H) :
    ZMod (Q.q^j) × Difference K h → Difference K H := by
  intro v
  refine ⟨label Q j v.1 v.2.val,?_⟩
  obtain ⟨⟨x,y⟩,e⟩ := v.2.property
  have fit : WidthLE (Q.β j * y.val) H := ((Q.width_β j).mul y.property).mono (by
    unfold space at room
    linarith only [room,log_nonneg (by norm_num : (1:ℝ) ≤ 2)])
  refine ⟨(pack Q hh room (v.1,x),⟨_,fit⟩),?_⟩
  change label Q j v.1 x.val - Q.β j*y.val = label Q j v.1 v.2.val
  change x.val - y.val = v.2.val at e
  rw [← e,label,label,mul_sub,add_sub_assoc]

theorem packDiff_injective (hh : 0 ≤ h) (room : space Q j h H) :
    Function.Injective (packDiff Q hh room) := by
  intro x y e
  have z := split Q (show label Q j x.1 x.2.val = label Q j y.1 y.2.val from
    congrArg Subtype.val e)
  exact Prod.ext z.1 (Subtype.ext z.2)

theorem count {X Y : Type} [Finite X] [Nonempty X] [Finite Y]
    (f : ZMod (Q.q^j) × X → Y) (inj : Function.Injective f) :
    Q.q^j * Nat.card X ≤ Nat.card Y ∧
    log (Nat.card X) + j * log Q.q ≤ log (Nat.card Y) := by
  have : NeZero Q.q := ⟨Q.prime_q.ne_zero⟩
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ZMod (Q.q ^ j)),ZMod.card] at h
  refine ⟨h,?_⟩
  have hp : 0 < (Q.q:ℝ) := by exact_mod_cast Q.q_pos
  have hx : 0 < (Nat.card X:ℝ) := by exact_mod_cast (Nat.card_pos (α:=X))
  have hreal : (Q.q:ℝ)^j * Nat.card X ≤ Nat.card Y := by exact_mod_cast h
  have take := log_le_log (mul_pos (pow_pos hp _) hx) hreal
  rwa [log_mul (pow_pos hp _).ne' hx.ne',log_pow,add_comm] at take

theorem boxes (hh : 0 ≤ h) (room : space Q j h H) :
    Q.q^j * Nat.card (WidthBox K h) ≤ Nat.card (WidthBox K H) ∧
    log (Nat.card (WidthBox K h)) + j * log Q.q ≤ log (Nat.card (WidthBox K H)) :=
  count Q _ (pack_injective Q hh room)

theorem differences (hh : 0 ≤ h) (room : space Q j h H) :
    Q.q^j * Nat.card (Difference K h) ≤ Nat.card (Difference K H) ∧
    log (Nat.card (Difference K h)) + j * log Q.q ≤ log (Nat.card (Difference K H)) :=
  count Q _ (packDiff_injective Q hh room)

#print axioms recover
#print axioms pack_injective
#print axioms packDiff_injective
#print axioms boxes
#print axioms differences
end PrimeOrb.Packing
