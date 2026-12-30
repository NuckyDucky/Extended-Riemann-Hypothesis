import ChannelSupply
import ChannelSum
import SectorCarry

/-! ## Preserving a prescribed label and its surrounding views

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Channel
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
open OrbArithmetic.Thin

open OrbArithmetic.Radix (limit)
open OrbArithmetic.Half (Frame wordQuota)
variable {D : ℕ} {r : ReadFrame} {X : Type} [Finite X] [Nonempty X] {n : ℕ}

variable (p : Plan) (slots : ℕ)
structure Progress (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (j : ℕ) (B : View Plane X) (u : X → Fin n → ZMod (Q.q^slots))
    {E : Type} [Finite E] (V : View Plane E) {ι : Type} [Fintype ι] (lows : ι → Low Q E)
    (y w : Fin n → E → 𝓞 K) (proj : E → X) : Prop where
  base : B.comap proj ≤ V
  high (i e) : Sectors.high Q s.m slots (y i e) = u (proj e) i
  low : LowOK V n lows
    ((j : ℝ) * ((s.m : ℝ) * (s.b : ℝ) ^ 10))
    ((j : ℝ) * (s.m : ℝ) ^ D)
  has (i) (u) (hu : u ∈ r.anchors) : V.Has u (y i)
  output (i e) : WidthLE (y i e) (limit slots Q s.m)
  width (i e) : WidthLE (w i e) (widthAt p Q s j)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (w i - y i)) (Momentum.of P)
  onto : Function.Surjective proj
  price (U : View Plane X) :
    J.center (B ⊔ U) - H.center B + n * Half.wordQuota p r Q s D j ≤
      J.center (V.withLows lows ⊔ U.comap proj) - H.center V - charge lows +
      J.readCost (V.withLows lows ⊔ U.comap proj) (residue Q j w) r.F

def Reach (Q : DigitPrime K) (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (n j : ℕ) (B : View Plane X) (u : X → Fin n → ZMod (Q.q^slots)) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E)
    (y w : Fin n → E → 𝓞 K) (proj : E → X), Progress p slots s H J D r j B u V lows y w proj

theorem start [FiniteRead] (hp : p.bits = 0)
    (fit : limit slots Q s.m ≤ widthAt p Q s s.m) (hr : Frame s r)
    (B : View Plane X) (u : X → Fin n → ZMod (Q.q^slots)) (held : ∀ t ∈ r.anchors, B.Has t u) :
    Reach p slots Q s H J D r n s.m B u := by
  let L := Fin n → ZMod (Q.q^s.m)
  let y := fun i (e : L × X) => AxisRadix.join Q (e.1 i) (u e.2 i)
  let V := (View.copies r.anchors (id : L → L)).prod B
  let a : Empty → Low Q (L × X) := Empty.elim
  have hw : ∀ i e, WidthLE (y i e) (limit slots Q s.m) := fun i e => AxisRadix.width Q _ _
  refine ⟨L × X, inferInstance, inferInstance, Empty, inferInstance, V, a, y, y, Prod.snd, {
      base := le_sup_right
      high := ?_
      low := ?_
      has := ?_
      output := hw
      width i e := (hw i e).mono fit
      tag _ _ _ _ _ := by simp
      onto x := ⟨(0,x),rfl⟩
      price := ?_
    }⟩
  · intro i e
    unfold y Sectors.high
    rw [AxisRadix.packed_read, Nat.add_mul_div_left _ _ (pow_pos Q.q_pos _),
      Nat.div_eq_of_lt (e.1 i).val_lt,zero_add,ZMod.natCast_zmod_val]
  · constructor
    · exact fun i => i.elim
    · rw [Fintype.sum_empty]; positivity
    · rw [Fintype.card_empty, Nat.cast_zero]; positivity
    all_goals exact fun i => i.elim
  · intro i t ht e e' h
    have he : e.1 = e'.1 := h.1 ht
    have hu : u e.2 = u e'.2 := held t ht h.2
    simp only [y,he,hu]
  intro U
  have prod : V.withLows a ⊔ U.comap Prod.snd =
      (View.copies r.anchors (id : L → L)).prod (B ⊔ U) := by
    ext
    constructor
    · rintro ⟨⟨⟨h,b⟩,_⟩,t⟩
      exact ⟨h,b,t⟩
    · rintro ⟨h,b,t⟩
      exact ⟨⟨⟨h,b⟩,fun i => i.elim⟩,t⟩
  have e : residue Q s.m y = id ∘ Prod.fst := funext fun _ => funext fun _ => AxisRadix.prefix_read Q _ _
  rw [prod,e,J.readCost_prod_fst,J.readCost_diag,J.center_prod]
  unfold V L
  rw [H.center_prod, Price.center_copies_width, Price.center_copies_width, log_card_vec,
    charge,Fintype.sum_empty,sub_zero]
  have block := hr.integral
  unfold Half.wordQuota
  rw [hp,Nat.cast_zero]
  have := log_q_pos Q
  have loss := mul_nonneg (credit_nonneg s.m_le_N) (penalty_nonneg Q D)
  have hn : 0 < (s.N:ℝ) := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  have hcost : (s.m : ℝ) * (s.N:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hn]
    exact_mod_cast s.m_le_N
  linear_combination (n : ℝ) * s.m * log Q.q * block +
    (n : ℝ) * loss + (n : ℝ) * log Q.q * hcost

#print axioms start
end OrbArithmetic.Channel
