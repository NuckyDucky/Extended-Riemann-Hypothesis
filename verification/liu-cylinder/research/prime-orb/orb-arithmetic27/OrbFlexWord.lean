import OrbThinWord
import OrbPrecision

/-!
## The word induction at a variable test depth

Adapted from OrbThinWord, the earlier word source and OpenAI math
DigitSum (revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Thin
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

open FieldTarget.WordTrial (rate)
open private low_sum charge_sum from OrbPrior
open private Label diag emptyLows output output_width decode_output rel_diag final_diag
  price_diag price_read from OrbThinWord
variable (p : Plan)
variable {D : ℕ} {d : Digit s} {r : ReadFrame} {pr : Prec d}

theorem start_fixed {n : ℕ} [FiniteRead] (fit : outWidth p Q s.m ≤ widthAt p Q s s.m) (hr : r.Good) :
    WordReach p Q s H J D r n s.m := by
  refine ⟨Label p Q s.m n, inferInstance, inferInstance, Empty, inferInstance,
    diag p Q s.m n r.anchors r.anchors, emptyLows p Q s.m n, output p Q s.m, output p Q s.m, {
      rich := fun v => ⟨(0,v), fun i => decode_output ..⟩
      low := ?_
      has i u hu := fun x y h => congrArg _ (Prod.ext (((rel_diag ..).mp h).1 hu)
                                                   (((rel_diag ..).mp h).2 hu))
      output := output_width p Q s.m
      width i e := (output_width p Q s.m i e).mono fit
      tag _ _ _ _ _ _ := by simp
      price := ?_
    }⟩
  · constructor
    · exact fun i => i.elim
    · rw [Fintype.sum_empty]; positivity
    · rw [Fintype.card_empty, Nat.cast_zero]; positivity
    all_goals exact fun i => i.elim
  rw [final_diag, price_diag, price_diag, price_read, charge, Fintype.sum_empty, sub_zero]
  have block := hr.integral
  rw [Cell.hull_insert, sup_comm (Cell.seg finalSite)]
  unfold wordQuota rate ReadFrame.cell
  have := log_q_pos Q
  have lt : 0 < log 2 := log_pos (by norm_num)
  have loss := mul_nonneg (credit_nonneg s.m_le_N) (penalty_nonneg Q D)
  linear_combination (n : ℝ) * s.m * log Q.q * block +
    (n : ℝ) * loss

private noncomputable def payment (Q : DigitPrime K) (D : ℕ)
    {s : Scale Q.q sa} {d : Digit s} (pr : Prec d) : ℝ :=
  apertureMass * log Q.q - pr.τ * (D + log Q.q)
private lemma schedule (r : ReadFrame) (Q : DigitPrime K) (D : ℕ) {s : Scale Q.q sa} (d : Digit s) (pr : Prec d) :
    wordQuota p r Q s D (d.j + 1) + D * pr.τ ^ 2 ≤ wordQuota p r Q s D d.j + payment Q D pr := by
  have hloss : D * pr.τ ^ 2 ≤ pr.τ * D := by
    rw [mul_comm pr.τ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_of_le_one pr.pos.le pr.one (by decide)
  have hcredit := mul_le_mul_of_nonneg_right pr.credit_le (penalty_nonneg Q D)
  unfold penalty at hcredit
  unfold wordQuota penalty payment
  push_cast
  linear_combination hcredit + hloss

variable {E F : Type} {n : ℕ}

section read_flex

variable [ReadKnowledge] [Finite E] [Nonempty E] [Finite F] [Nonempty F]
variable {W : View Plane F}
variable {o z : Fin n → F → 𝓞 K}

/-- Standalone saturation is enough to collect the due amount,
even after perturbing by a carry generated in a separate context. -/
private lemma collect (hr : r.Good) (hs : Sat Q J D pr.τ r.F W o)
    (V : View Plane E) (u : E → Fin n → ZMod Q.q) :
    n * payment Q D pr ≤
      J.readCost (V.prod W) (fun t => u t.1 + fun i => Q.res (o i t.2)) r.F := by
  have h := readCost_add_lower_bound J V W u (fun t i => Q.res (o i t)) r.F pr.pos.le pr.one
  rw [log_card_fin_fun, Nat.card_zmod] at h
  have hm : r.F.mass ≤ 1 := hr.aperture_profile.integral_le_one r.F.integrable
  have h₁ := le_trans hs h
  unfold payment
  have := log_q_pos Q
  apply le_of_mul_le_mul_left _ pr.pos
  linear_combination h₁ + n * log Q.q * pr.τ ^ 2 * hm

/-- Read with Peel already applied: the top digit in this read is just `o`,
up to carry. -/
private lemma collect_layer (hr : r.Good) (hs : Sat Q J D pr.τ r.F W o)
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    J.readCost V (residue Q d.j w) r.F + n * payment Q D pr ≤
      J.readCost (V.prod W)
        (residue Q (d.j + 1) (fun i t => w i t.1 + Q.β d.j * o i t.2)) r.F := by
  -- Exact sequence on vectors
  let f := (Q.layer d.j).compLeft (Fin n)
  let g := (Q.trunc (Nat.le_succ d.j)).toAddMonoidHom.compLeft (Fin n)
  have hf : Function.Injective f := (Q.layer_injective _).comp_left
  have hg : Function.Surjective g := (Q.trunc_surjective (Nat.le_succ d.j)).comp_left
  have hex : Function.Exact f g := by
    intro x
    constructor
    · intro hx
      choose a ha using fun i => (Q.layer_exact d.j (x i)).mp (congrFun hx i)
      exact ⟨a, funext ha⟩
    · rintro ⟨a, rfl⟩
      exact funext fun i => (Q.layer_exact d.j).apply_apply_eq_zero (a i)
  -- Express the reads in this language.
  let x := residue Q (d.j + 1) w
  let y t i := Q.res (o i t)
  have shallow : residue Q d.j w = g ∘ x :=
    funext fun _ => funext fun _ => (Q.trunc_red (Nat.le_succ d.j) _).symm
  have deep : residue Q (d.j + 1) (fun i (t : E × F) => w i t.1 + Q.β d.j * o i t.2) =
      fun t => x t.1 + f (y t.2) := by
    funext t i
    rw [residue, map_add, ← Q.layer_res]
    rfl
  rw [shallow, deep]
  obtain ⟨u, hu⟩ := exists_carry_readCost_le hf hg hex V W x y r.shares J
  exact le_trans (add_le_add le_rfl (collect hr hs _ u)) hu

/-- Lower bound at the next depth. -/
private lemma read_flex (hr : r.Good) (hs : Sat Q J D pr.τ r.F W o)
    (hp : ∀ i, W.Knows Q.q (fun t => Q.red s.N (z i t - Q.β d.j * o i t)) r.F)
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    J.readCost V (residue Q d.j w) r.F + n * payment Q D pr ≤
      J.readCost (V.prod W)
        (residue Q (d.j + 1) (fun i t => w i t.1 + z i t.2)) r.F := by
  refine (collect_layer hr hs V w).trans (J.readCost_eq_of_sub_valid ?_).ge
  -- Peel projected to our shallower precision and grouped into a vector
  -- certifies knowledge of the difference of these reads' signals.
  apply View.Knows.valid (q := Q.q)
  apply View.Knows.pi
  intro i
  have hi := (hp i).map (Q.trunc (show d.j + 1 ≤ s.N from d.lt)).toAddMonoidHom
  have hprod : W.comap Prod.snd ≤ (V.prod W).center :=
    le_sup_right.trans le_sup_left
  apply (hi.comap_of_le _ hprod).congr
  intro t
  simp only [Function.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    Q.trunc_red, Pi.sub_apply, residue, ← map_sub, add_sub_add_left_eq_sub]

end read_flex

lemma WordReach.flex {height : ℝ} [ReadKnowledge]
    [Finite F] [Nonempty F] {W : View Plane F}
    {κ : Type} [Fintype κ] {b : κ → Low Q F} {o z : Fin n → F → 𝓞 K}
    (reach : WordReach p Q s H J D r n d.j)
    (fit : exp (widthAt p Q s d.j) + exp height ≤ exp (widthAt p Q s (d.j+1))) (hr : r.Good)
    (digit : Flex Q H J D d pr height r.F W b o z) :
    WordReach p Q s H J D r n (d.j + 1) := by
  obtain ⟨E, _, _, ι, _, V, a, y, w, prog⟩ := reach
  let lows : ι ⊕ κ → Low Q (E × F) :=
    Sum.elim (fun i => (a i).comap Prod.fst) (fun j => (b j).comap Prod.snd)
  have hfst : V.comap Prod.fst ≤ (V.prod W).center := le_sup_left.trans le_sup_left
  have hsnd : W.comap Prod.snd ≤ (V.prod W).center := le_sup_right.trans le_sup_left
  refine ⟨E × F, inferInstance, inferInstance, ι ⊕ κ, inferInstance,
    V.prod W, lows, fun i => y i ∘ Prod.fst, fun i t => w i t.1 + z i t.2, {
      rich := by
        intro v
        obtain ⟨e,hv⟩ := prog.rich v
        exact ⟨(e,Classical.arbitrary F),hv⟩
      low := ?_
      has i u hu := fun _ _ h => prog.has i u hu h.1
      output i t := prog.output i t.1
      width i t := (prog.width i t.1).add_of_le (digit.height i t.2) fit
      tag := ?_
      price := ?_
    }⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, one_mul]
    exact low_sum (prog.low.pull hfst) (digit.low.pull hsnd) (by positivity) (by positivity)
  · -- Tag on `(w+z)-y` by separate tests on the two factors.
    intro k _ A t ht i P hP hs
    change A.Pass _ (t.eval (w i ∘ Prod.fst + z i ∘ Prod.snd - _)) _
    rw [add_sub_right_comm, map_add]
    apply SpectralAlgebra.Pass.add
    · exact prog.tag (t.project _) (ht.project_of_mem hfst fun j => ⟨.inl j, rfl⟩) i P hP hs
    · exact digit.tag (t.project _) (ht.project_of_mem hsnd fun j => ⟨.inr j, rfl⟩) i P hP hs
  · -- The context with all final copies is a product by design.
    have hp :
        (V.prod W).withFinal lows (visible p Q s.m (fun i => y i ∘ Prod.fst)) =
        (V.withFinal a (visible p Q s.m y)).prod (W.withLows b) := by
      ext
      constructor
      · rintro ⟨⟨⟨hv, hw⟩, hab⟩, hy⟩
        exact ⟨⟨⟨hv, fun i => hab (.inl i)⟩, hy⟩, hw, fun j => hab (.inr j)⟩
      · rintro ⟨⟨⟨hv, ha⟩, hy⟩, hw, hb⟩
        exact ⟨⟨⟨hv, hw⟩, Sum.forall.mpr ⟨ha, hb⟩⟩, hy⟩
    rw [hp, J.center_prod, H.center_prod]
    unfold lows
    rw [charge_sum, charge_comap, charge_comap]
    have hrw := read_flex hr digit.standalone digit.peel (V.withFinal a (visible p Q s.m y)) w
    linear_combination prog.price + digit.birth + hrw + (n : ℝ) * schedule p r Q D d pr

#print axioms start_fixed
#print axioms WordReach.flex
end OrbArithmetic.Thin
