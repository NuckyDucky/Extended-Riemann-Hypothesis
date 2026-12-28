module
public import OrbPacking

/-!
## A converse to digit packing

The remainder is computed from the given difference itself. The two
endpoints only witness membership in the smaller difference set. A
second choice of endpoints leaves the code unchanged.
-/
@[expose] public section
noncomputable section
namespace PrimeOrb.Packing
open NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) {h H : ℝ} {j : ℕ}

def enough (j : ℕ) (h H : ℝ) : Prop :=
  H - h + Q.C + log 2 ≤ j * Q.c

def rest (j : ℕ) (z : 𝓞 K) := Q.div j (z - Q.rep j (Q.red j z))

theorem divides (j : ℕ) (z : 𝓞 K) : Q.β j ∣ z - Q.rep j (Q.red j z) := by
  rw [← Q.red_eq_zero,map_sub,Q.red_rep,sub_self]

theorem reassemble (j : ℕ) (z : 𝓞 K) :
    label Q j (Q.red j z) (rest Q j z) = z := by
  rw [label,rest,Q.mul_div (divides Q j z)]
  abel

theorem determine {x y : 𝓞 K} (a : Q.red j x = Q.red j y)
    (b : rest Q j x = rest Q j y) : x = y :=
  (reassemble Q j x).symm.trans (by rw [a,b,reassemble])

lemma bounded {x y : 𝓞 K} (hx : WidthLE x H) {d : ℝ}
    (hy : WidthLE y (j * Q.c + Q.C + d)) (top : enough Q j h H)
    (floor : 2*Q.C + log 2 + d ≤ h) : WidthLE (Q.div j (x-y)) h := by
  apply (Q.width_div j (hx.sub hy)).mono
  unfold enough at top
  rcases le_total H (j * Q.c + Q.C + d) with e | e
  · rw [max_eq_right e]
    linarith
  · rw [max_eq_left e]
    linarith

def encode (top : enough Q j h H) (floor : 2*Q.C + log 2 ≤ h) :
    WidthBox K H → ZMod (Q.q^j) × WidthBox K h := fun x =>
  (Q.red j x.val, ⟨rest Q j x.val, bounded Q x.property (d := 0)
    (by rw [add_zero]; exact Q.width_rep _ _) top (by simpa using floor)⟩)

theorem encode_injective (top : enough Q j h H) (floor : 2*Q.C + log 2 ≤ h) :
    Function.Injective (encode Q top floor) := by
  intro x y e
  exact Subtype.ext (determine Q (j:=j) (congrArg Prod.fst e)
    (congrArg (fun p => p.2.val) e))

theorem rest_diff (top : enough Q j h H) (floor : 2*Q.C + log 2 + log 2 ≤ h)
    (z : Difference K H) : rest Q j z.val ∈
      Set.range (fun x : WidthBox K h × WidthBox K h => x.1.val-x.2.val) := by
  obtain ⟨⟨x,y⟩,e⟩ := z.property
  change x.val - y.val = z.val at e
  let a := Q.rep j (Q.red j x.val)
  let b := a - Q.rep j (Q.red j z.val)
  have ha : Q.β j ∣ x.val-a := divides Q j x.val
  have hb : Q.β j ∣ y.val-b := by
    rw [← Q.red_eq_zero,map_sub]
    unfold b a
    rw [map_sub,Q.red_rep,Q.red_rep,← e,map_sub]
    abel
  have h₁ : WidthLE (Q.div j (x.val-a)) h :=
    bounded Q x.property (d:=0) (by rw [add_zero]; exact Q.width_rep _ _) top
      (by linarith only [floor, log_nonneg (by norm_num : (1:ℝ) ≤ 2)])
  have h₂ : WidthLE (Q.div j (y.val-b)) h :=
    bounded Q y.property (d:=log 2) ((Q.width_rep _ _).sub_same (Q.width_rep _ _)) top floor
  refine ⟨(⟨_,h₁⟩,⟨_,h₂⟩),?_⟩
  change Q.div j (x.val-a) - Q.div j (y.val-b) = rest Q j z.val
  apply mul_left_cancel₀ (Q.β_ne_zero j)
  rw [mul_sub,Q.mul_div ha,Q.mul_div hb,rest,Q.mul_div (divides Q j z.val)]
  unfold b
  rw [← e]
  abel

def encodeDiff (top : enough Q j h H) (floor : 2*Q.C + log 2 + log 2 ≤ h) :
    Difference K H → ZMod (Q.q^j) × Difference K h := fun z =>
  (Q.red j z.val, ⟨rest Q j z.val, rest_diff Q top floor z⟩)

theorem encodeDiff_injective (top : enough Q j h H) (floor : 2*Q.C + log 2 + log 2 ≤ h) :
    Function.Injective (encodeDiff Q top floor) := by
  intro x y e
  exact Subtype.ext (determine Q (j:=j) (congrArg Prod.fst e)
    (congrArg (fun p => p.2.val) e))

theorem count_upper {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (f : Y → ZMod (Q.q^j) × X) (inj : Function.Injective f) :
    Nat.card Y ≤ Q.q^j * Nat.card X ∧
    log (Nat.card Y) ≤ log (Nat.card X) + j * log Q.q := by
  have : NeZero Q.q := ⟨Q.prime_q.ne_zero⟩
  have a := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ZMod (Q.q ^ j)),ZMod.card] at a
  refine ⟨a,?_⟩
  have hp : 0 < (Q.q:ℝ) := by exact_mod_cast Q.q_pos
  have hx : 0 < (Nat.card X:ℝ) := by exact_mod_cast (Nat.card_pos (α:=X))
  have hy : 0 < (Nat.card Y:ℝ) := by exact_mod_cast (Nat.card_pos (α:=Y))
  have b : (Nat.card Y:ℝ) ≤ (Q.q:ℝ)^j * Nat.card X := by exact_mod_cast a
  have t := log_le_log hy b
  rwa [log_mul (pow_pos hp _).ne' hx.ne',log_pow,add_comm] at t

theorem boxes_upper (top : enough Q j h H) (floor : 2*Q.C + log 2 ≤ h) :
    Nat.card (WidthBox K H) ≤ Q.q^j * Nat.card (WidthBox K h) ∧
    log (Nat.card (WidthBox K H)) ≤ log (Nat.card (WidthBox K h)) + j * log Q.q :=
  count_upper Q _ (encode_injective Q top floor)

theorem differences_upper (top : enough Q j h H) (floor : 2*Q.C + log 2 + log 2 ≤ h) :
    Nat.card (Difference K H) ≤ Q.q^j * Nat.card (Difference K h) ∧
    log (Nat.card (Difference K H)) ≤ log (Nat.card (Difference K h)) + j * log Q.q :=
  count_upper Q _ (encodeDiff_injective Q top floor)

#print axioms reassemble
#print axioms encode_injective
#print axioms encodeDiff_injective
#print axioms boxes_upper
#print axioms differences_upper
end PrimeOrb.Packing
