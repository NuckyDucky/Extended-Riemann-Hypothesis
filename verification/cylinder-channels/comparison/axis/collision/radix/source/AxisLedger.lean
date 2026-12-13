import AxisRadix
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.ApertureMass
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.FrameExistence
import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Invariant
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Width
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Box
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Residue
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Representation
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
/-!
# Packed digits and a smaller closing box
Adapts DigitSum/Diagonal and DigitSum/Carry from OpenAI math,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Price identities use the same independent coordinates. Their field
value comes from one combined residue and the carry uses the larger
of the two contributions in place of their sum.
-/
namespace FieldTarget.AxisLedger
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)

section label

variable (m n : ℕ)

/-- Two blocks of fresh digits. -/
private abbrev Label : Type :=
  (Fin n → ZMod (Q.q ^ m)) × (Fin n → ZMod (Q.q ^ extra m))

variable {n}

private noncomputable def output (i : Fin n) (t : Label Q m n) : 𝓞 K :=
  AxisRadix.join Q (t.1 i) (t.2 i)

private lemma red_output (t : Label Q m n) (i : Fin n) :
    Q.red m (output Q m i t) = t.1 i := by
  exact AxisRadix.prefix_read Q _ _

private lemma output_injective : Function.Injective
    (fun t : Label Q m n => fun i => output Q m i t) := by
  intro t u h
  have pair (i : Fin n) : t.1 i = u.1 i ∧ t.2 i = u.2 i :=
    AxisRadix.separate Q (congrFun h i)
  exact Prod.ext (funext fun i => (pair i).1) (funext fun i => (pair i).2)

private lemma output_width (i : Fin n) (t : Label Q m n) :
    WidthLE (output Q m i t) (outputWidth Q m) := by
  obtain ⟨h, pos⟩ := AxisRadix.saving Q m
  exact (AxisRadix.width Q (t.1 i) (t.2 i)).mono ((le_add_of_nonneg_right pos.le).trans_eq h)

variable (n)

/-- Diagonal product, with a given set of holdings. -/
private def diagonal (a : Finset Plane) : View Plane (Label Q m n) :=
  (View.copies a id).prod (View.copies a id)

private def emptyLows : Empty → Low Q (Label Q m n) := Empty.elim

variable (a : Finset Plane)

private lemma rel_diagonal (u : Plane) (x y : Label Q m n) :
    (diagonal Q m n a).rel u x y ↔ (u ∈ a → x = y) := by
  simp only [diagonal, View.rel_prod, View.rel_copies, id_eq, Prod.ext_iff, imp_and]

private lemma final_diagonal :
    (diagonal Q m n a).withFinal (emptyLows Q m n) (output Q m) =
      diagonal Q m n (insert finalSite a) := by
  ext
  simp only [View.withFinal, View.rel_sup, View.rel_withLows, rel_diagonal,
    IsEmpty.forall_iff, and_true, View.rel_copy, (output_injective Q m).eq_iff,
    Finset.mem_insert, or_imp]
  exact and_comm

private lemma price_diagonal {k : Type} [Field k] (p : ColdPrice k) :
    p.center (diagonal Q m n a) =
      (Cell.hull a).width * (n * (m * log Q.q)) +
        (Cell.hull a).width * (n * (extra m * log Q.q)) := by
  rw [diagonal, p.center_prod, p.center_copies, p.center_copies, Cell.width_hull,
    log_card_vec, log_card_vec]

private lemma price_read {k : Type} [Field k] (p : ColdPrice k) [FiniteRead] (f : Profile) :
    p.readCost (diagonal Q m n a) (residue Q m (output Q m)) f =
      n * (m * log Q.q) * ((f ⊔ Profile.span a).mass - (Profile.span a).mass) := by
  have e : residue (n := n) Q m (output Q m) = id ∘ Prod.fst :=
    funext fun _ => funext fun _ => red_output ..
  rw [e, diagonal, p.readCost_prod_fst, p.readCost_diag, log_card_vec]

end label

private lemma span_mass (a : Finset Plane) :
    (Profile.span a).mass = (Cell.hull a).width :=
  (Cell.width_eq_angular _).symm

variable {Q} {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {D n : ℕ} {r : ReadFrame}

/-- Initialize with two blocks, held on the same set of anchors. -/
theorem start [FiniteRead] (fit : Fits Q D s) (hr : r.Good) :
    Attainable Q s H J D r n s.m := by
  refine ⟨Label Q s.m n, inferInstance, inferInstance, Empty, inferInstance,
    diagonal Q s.m n r.anchors, emptyLows Q s.m n, output Q s.m, output Q s.m, {
      low := ?_
      has i u hu := fun _ _ h => congrArg _ ((rel_diagonal ..).mp h hu)
      output := output_width Q s.m
      width i e := (output_width Q s.m i e).mono fit.initial
      tag _ _ _ _ _ _ := by simp
      price := ?_
    }⟩
  · constructor
    · exact fun i => i.elim
    · rw [Fintype.sum_empty]; positivity
    · rw [Fintype.card_empty, Nat.cast_zero]; positivity
    all_goals exact fun i => i.elim
  rw [final_diagonal, price_diagonal, price_diagonal, price_read, span_mass, charge,
    Fintype.sum_empty, sub_zero]
  -- Initial block: the gain from holding at the final site, plus
  -- the cost of reading afterwards, together collect at least one aperture.
  have block :
      apertureMass ≤
        (r.F ⊔ Profile.span (insert finalSite r.anchors)).mass - (Cell.hull r.anchors).width := by
    rw [← span_mass]
    exact hr.integral.trans <| sub_le_sub (Profile.mass_mono
      (sup_le_sup le_rfl (Profile.span_mono (Finset.subset_insert _ _)))) le_rfl
  -- Extra digits: only the holding gain.
  have extraBlock :
      (Cell.hull r.anchors).width + apertureMass / 100 ≤
        (Cell.hull (insert finalSite r.anchors)).width := by
    rw [Cell.hull_insert, sup_comm]
    exact hr.width
  unfold quota
  have := log_q_pos Q
  have loss := mul_nonneg (credit_nonneg s.m_le_N) (penalty_nonneg Q D)
  linear_combination (n : ℝ) * s.m * log Q.q * block +
    (n : ℝ) * extra s.m * log Q.q * extraBlock + (n : ℝ) * loss

end FieldTarget.AxisLedger

namespace FieldTarget.AxisLedger
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {D n : ℕ} {r : ReadFrame}
variable {E ι : Type}

noncomputable section

def carryOverhead (Q : DigitPrime K) : ℝ := AxisRadix.allowance Q (log 3)

def carryWidth (Q : DigitPrime K) (m : ℕ) : ℝ :=
  slack m + carryOverhead Q

theorem carryWidth_nonneg (Q : DigitPrime K) (m : ℕ) :
    0 ≤ carryWidth Q m :=
  add_nonneg (slack_nonneg _) (AxisRadix.allowance_nonneg Q _)

/-- Labels of the extended tensor. -/
abbrev Extended (Q : DigitPrime K) (s : Scale Q.q sa) (w : Fin n → E → 𝓞 K) :=
  Shares (Fin 3) (residue Q s.N w)

/-- Alphabet for a carry (one lane). -/
abbrev Box (Q : DigitPrime K) (s : Scale Q.q sa) :=
  WidthBox K (carryWidth Q s.m)

variable {y w : Fin n → E → 𝓞 K}

/-- Lift of a share into the number ring, in a given lane. -/
def liftPart (i : Fin n) (j : Fin 3) (z : Extended Q s w) : 𝓞 K :=
  Q.rep s.N (z.part j i)

def Decomposition (c : Extended Q s w → Fin n → Box Q s) : Prop :=
  ∀ i, w i ∘ Shares.base =
    (∑ j : Fin 3, liftPart i j) + fun z => Q.β s.N * (c z i).val

/-- A carry fits in the box and completes the residue read
into an integer decomposition. -/
theorem exists_carry (hw : ∀ i t, WidthLE (w i t) (accWidth Q s s.N)) :
    ∃ c : Extended Q s w → Fin n → Box Q s, Decomposition c := by
  suffices hc : ∀ (z : Extended Q s w) (i), ∃ b : Box Q s,
      w i z.base = (∑ j, liftPart i j z) + Q.β s.N * b.val by
    choose c hc using hc
    refine ⟨c, fun i => funext fun z => ?_⟩
    rw [Pi.add_apply, Finset.sum_apply]
    exact hc z i
  intro z i
  let x := w i z.base - ∑ j, liftPart i j z
  have hd : Q.β s.N ∣ x := by
    rw [← Q.red_eq_zero]
    unfold x
    rw [map_sub, map_sum]
    simp_rw [liftPart, Q.red_rep]
    rw [← Finset.sum_apply, ← finsum_eq_sum_of_fintype, z.sum_part, residue, sub_self]
  have hu : WidthLE (∑ j, liftPart i j z) (s.N * Q.c + Q.C + log 3) := by
    simpa using WidthLE.sum (f := fun j => liftPart i j z) (s := Finset.univ)
      (fun _ _ => Q.width_rep _ _)
  have ht : WidthLE (Q.div s.N x) (carryWidth Q s.m) := by
    refine AxisRadix.close_bound Q s.N (slack_nonneg s.m) ?_ hu
    have bound := hw i z.base
    rw [accWidth, credit_end] at bound
    simpa using bound
  refine ⟨⟨Q.div s.N x, ht⟩, ?_⟩
  change _ = _ + Q.β s.N * Q.div s.N x
  rw [Q.mul_div hd]
  exact (add_sub_cancel ..).symm

end
end FieldTarget.AxisLedger

#print axioms FieldTarget.AxisLedger.start
#print axioms FieldTarget.AxisLedger.carryWidth_nonneg
#print axioms FieldTarget.AxisLedger.exists_carry
