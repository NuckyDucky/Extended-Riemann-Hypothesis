import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-
Signed terminal variant of the digit argument. Adapted from OpenAI math,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0),
DigitSum/Invariant, Diagonal, Successor, Carry and UnboundedGain,
and the project's AxisLedger and OrbitContext proofs.
The price sees only the binary suffix. The tag test still uses the full carrier.
-/
import OrbitContext
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Reveal
import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ExactSequence
import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Triangular
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.ApertureMass
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Representation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Soundness
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.CostComparison
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Residue
namespace FieldTarget.WordTrial
open Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open AxisLedger (carryOverhead carryWidth_nonneg Box Extended exists_carry Decomposition liftPart)
noncomputable section
-- Keep the read hypotheses visible in the lemmas that use them.
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
abbrev Word (m : ℕ) := ZMod (2 ^ extra m)

def word (Q : DigitPrime K) (m : ℕ) (x : 𝓞 K) : Word m :=
  ((Q.red (m + extra m) x).val / Q.q ^ m : ℕ)

def visible (Q : DigitPrime K) (m : ℕ) {n : ℕ} {E : Type}
    (y : Fin n → E → 𝓞 K) (i : Fin n) (e : E) : 𝓞 K :=
  ((word Q m (y i e)).val : 𝓞 K)

def allWords (Q : DigitPrime K) (m : ℕ) {n : ℕ} {E : Type}
    (y : Fin n → E → 𝓞 K) : Prop :=
  ∀ v : Fin n → Word m, ∃ e, ∀ i, word Q m (y i e) = v i

def rate (r : ReadFrame) : ℝ :=
  (r.cell ⊔ Cell.seg finalSite).width - r.cell.width

theorem rate_lower {r : ReadFrame} (hr : r.Good) : apertureMass / 100 ≤ rate r :=
  le_sub_iff_add_le'.mpr hr.width

def wordQuota (r : ReadFrame) (Q : DigitPrime K) (s : Scale Q.q sa) (D j : ℕ) : ℝ :=
  (j : ℝ) * log Q.q * apertureMass + rate r * extra s.m * log 2 -
    credit s.N j * penalty Q D

section
variable {Q : DigitPrime K}
structure WordProgress (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (j : ℕ)
    {E : Type} [Finite E] (V : View Plane E) {ι : Type} [Fintype ι] (lows : ι → Low Q E)
    {n : ℕ} (y w : Fin n → E → 𝓞 K) : Prop where
  rich : allWords Q s.m y
  low : LowOK V n lows
    ((j : ℝ) * ((s.m : ℝ) * (s.b : ℝ) ^ 10))
    ((j : ℝ) * (s.m : ℝ) ^ D)
  has (i) (u) (hu : u ∈ r.anchors) : V.Has u (y i)
  output (i e) : WidthLE (y i e) (outputWidth Q s.m)
  width (i e) : WidthLE (w i e) (accWidth Q s j)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hP : P ∈ aperturePlus) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (w i - y i)) (Momentum.of P)
  price :
    n * wordQuota r Q s D j ≤
      J.center (V.withFinal lows (visible Q s.m y)) - H.center V - charge lows +
      J.readCost (V.withFinal lows (visible Q s.m y)) (residue Q j w) r.F

variable (Q)

/-- WordProgress to depth `j`, at fixed lane count. -/
def WordReach (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (n j : ℕ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E)
    (y w : Fin n → E → 𝓞 K), WordProgress s H J D r j V lows y w
end

section
variable (Q : DigitPrime K)
section label
variable (m n : ℕ)
private abbrev Label : Type := (Fin n → ZMod (Q.q ^ m)) × (Fin n → Word m)
variable {n}

private def embedWord (v : Word m) : ZMod (Q.q ^ extra m) := (v.val : ℕ)

private lemma embed_val (v : Word m) : (embedWord Q m v).val = v.val := by
  have h : v.val < Q.q ^ extra m :=
    v.val_lt.trans_le (Nat.pow_le_pow_left Q.prime_q.two_le _)
  rw [embedWord, ZMod.val_natCast, Nat.mod_eq_of_lt h]

private def output (i : Fin n) (t : Label Q m n) : 𝓞 K :=
  AxisRadix.join Q (t.1 i) (embedWord Q m (t.2 i))

private lemma red_output (t : Label Q m n) (i : Fin n) :
    Q.red m (output Q m i t) = t.1 i := AxisRadix.prefix_read Q _ _

private lemma decode_output (t : Label Q m n) (i : Fin n) :
    word Q m (output Q m i t) = t.2 i := by
  unfold output word
  rw [AxisRadix.packed_read, embed_val, Nat.add_mul_div_left _ _ (pow_pos Q.q_pos _),
      Nat.div_eq_of_lt (t.1 i).val_lt, zero_add, ZMod.natCast_zmod_val]


private lemma output_width (i : Fin n) (t : Label Q m n) :
    WidthLE (output Q m i t) (outputWidth Q m) := by
  obtain ⟨h, pos⟩ := AxisRadix.saving Q m
  exact (AxisRadix.width Q (t.1 i) (embedWord Q m (t.2 i))).mono
    ((le_add_of_nonneg_right pos.le).trans_eq h)

variable (n)
private def diag (a b : Finset Plane) : View Plane (Label Q m n) :=
  (View.copies a id).prod (View.copies b id)
private def emptyLows : Empty → Low Q (Label Q m n) := Empty.elim
variable (a b : Finset Plane)
private lemma rel_diag (u : Plane) (x y : Label Q m n) :
    (diag Q m n a b).rel u x y ↔ (u ∈ a → x.1 = y.1) ∧ (u ∈ b → x.2 = y.2) := by
  simp only [diag, View.rel_prod, View.rel_copies, id_eq]

private lemma final_diag :
    (diag Q m n a a).withFinal (emptyLows Q m n) (visible Q m (output Q m)) =
      diag Q m n a (insert finalSite a) := by
  ext u x y
  have iff2 : (fun i => visible Q m (output Q m) i x) =
      (fun i => visible Q m (output Q m) i y) ↔ x.2 = y.2 := by
    simp only [visible, decode_output, funext_iff, Nat.cast_inj, (ZMod.val_injective _).eq_iff]
  simp only [View.withFinal, View.rel_sup, View.rel_withLows, rel_diag,
    IsEmpty.forall_iff, and_true, View.rel_copy, iff2, Finset.mem_insert, or_imp]
  tauto

private lemma price_diag {k : Type} [Field k] (p : ColdPrice k) :
    p.center (diag Q m n a b) =
      (Cell.hull a).width * (n * (m * log Q.q)) +
        (Cell.hull b).width * (n * (extra m * log 2)) := by
  rw [diag, p.center_prod, p.center_copies, p.center_copies, Cell.width_hull,
    Cell.width_hull, log_card_vec, log_card_vec]
  norm_num

private lemma price_read {k : Type} [Field k] (p : ColdPrice k) [FiniteRead] (f : Profile) :
    p.readCost (diag Q m n a b) (residue Q m (output Q m)) f =
      n * (m * log Q.q) * ((f ⊔ Profile.span a).mass - (Profile.span a).mass) := by
  have e : residue (n := n) Q m (output Q m) = id ∘ Prod.fst :=
    funext fun _ => funext fun _ => red_output ..
  rw [e, diag, p.readCost_prod_fst, p.readCost_diag, log_card_vec]
end label
variable {Q} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {D n : ℕ} {r : ReadFrame}

theorem start [FiniteRead] (fit : Fits Q D s) (hr : r.Good) :
    WordReach Q s H J D r n s.m := by
  refine ⟨Label Q s.m n, inferInstance, inferInstance, Empty, inferInstance,
    diag Q s.m n r.anchors r.anchors, emptyLows Q s.m n, output Q s.m, output Q s.m, {
      rich := fun v => ⟨(0,v), fun i => decode_output ..⟩
      low := ?_
      has i u hu := fun x y h => congrArg _ (Prod.ext (((rel_diag ..).mp h).1 hu)
                                                   (((rel_diag ..).mp h).2 hu))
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
  rw [final_diag, price_diag, price_diag, price_read, charge, Fintype.sum_empty, sub_zero]
  have block := hr.integral
  rw [Cell.hull_insert, sup_comm (Cell.seg finalSite)]
  unfold wordQuota rate ReadFrame.cell
  have := log_q_pos Q
  have lt : 0 < log 2 := log_pos (by norm_num)
  have loss := mul_nonneg (credit_nonneg s.m_le_N) (penalty_nonneg Q D)
  linear_combination (n : ℝ) * s.m * log Q.q * block +
    (n : ℝ) * loss
end


section
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {D : ℕ} {d : Digit s} {r : ReadFrame}

/-- WordProgress due from a digit's saturation. -/
private noncomputable def due (Q : DigitPrime K) (D : ℕ)
    {s : Scale Q.q sa} (d : Digit s) : ℝ :=
  apertureMass * log Q.q - d.τ * (D + log Q.q)

/-- We're on schedule if we receive the due amount and pay the birth loss. -/
private lemma on_schedule (r : ReadFrame) (Q : DigitPrime K) (D : ℕ) {s : Scale Q.q sa} (d : Digit s) :
    wordQuota r Q s D (d.j + 1) + D / d.R ≤ wordQuota r Q s D d.j + due Q D d := by
  have hloss : D / d.R ≤ d.τ * D := by
    rw [div_eq_mul_inv, ← d.τ_sq, mul_comm d.τ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_of_le_one d.τ_pos.le d.τ_le_one (by decide)
  have hcredit := mul_le_mul_of_nonneg_right (credit_step_τ d) (penalty_nonneg Q D)
  unfold penalty at hcredit
  unfold wordQuota penalty due
  push_cast
  linear_combination hcredit + hloss

variable {E F : Type} {n : ℕ}

section read_step

variable [ReadKnowledge] [Finite E] [Nonempty E] [Finite F] [Nonempty F]
variable {W : View Plane F}
variable {o z : Fin n → F → 𝓞 K}

/-- Standalone saturation is enough to collect the due amount,
even after perturbing by a carry generated in a separate context. -/
private lemma collect (hr : r.Good) (hs : Saturation Q J D d r.F W o)
    (V : View Plane E) (u : E → Fin n → ZMod Q.q) :
    n * due Q D d ≤
      J.readCost (V.prod W) (fun t => u t.1 + fun i => Q.res (o i t.2)) r.F := by
  have h := readCost_add_lower_bound J V W u (fun t i => Q.res (o i t)) r.F d.τ_pos.le d.τ_le_one
  rw [log_card_fin_fun, Nat.card_zmod] at h
  have hm : r.F.mass ≤ 1 := hr.aperture_profile.integral_le_one r.F.integrable
  have h₁ := le_trans hs h
  rw [div_eq_mul_inv, ← d.τ_sq] at h₁
  unfold due
  have := log_q_pos Q
  apply le_of_mul_le_mul_left _ d.τ_pos
  linear_combination h₁ + n * log Q.q * d.τ ^ 2 * hm

/-- Read with Peel already applied: the top digit in this read is just `o`,
up to carry. -/
private lemma collect_layer (hr : r.Good) (hs : Saturation Q J D d r.F W o)
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    J.readCost V (residue Q d.j w) r.F + n * due Q D d ≤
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
private lemma read_step (hr : r.Good) (hs : Saturation Q J D d r.F W o)
    (hp : ∀ i, W.Knows Q.q (fun t => Q.red s.N (z i t - Q.β d.j * o i t)) r.F)
    (V : View Plane E) (w : Fin n → E → 𝓞 K) :
    J.readCost V (residue Q d.j w) r.F + n * due Q D d ≤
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

end read_step

section sum

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private lemma charge_sum (a : ι → Low Q E) (b : κ → Low Q E) :
    charge (Sum.elim a b) = charge a + charge b :=
  Fintype.sum_sum_type _

variable {a : ι → Low Q E} {b : κ → Low Q E}

/-- Combining two batches, with added budgets. -/
private lemma low_sum {V : View Plane E} {M B M' B' : ℝ}
    (ha : LowOK V n a M B) (hb : LowOK V n b M' B')
    (hB : 0 ≤ B) (hB' : 0 ≤ B') :
    LowOK V n (Sum.elim a b) (M + M') (B + B') := by
  have ha' := ha.mono le_rfl (le_add_of_nonneg_right hB')
  have hb' := hb.mono le_rfl (le_add_of_nonneg_left hB)
  exact {
    holds := Sum.forall.mpr ⟨ha.holds, hb.holds⟩
    budget := by rw [Fintype.sum_sum_type, mul_add]; exact add_le_add ha.budget hb.budget
    card := by rw [Fintype.card_sum, Nat.cast_add, mul_add]; exact add_le_add ha.card hb.card
    v_le := Sum.forall.mpr ⟨ha'.v_le, hb'.v_le⟩
    inv_s_le := Sum.forall.mpr ⟨ha'.inv_s_le, hb'.inv_s_le⟩
    card_S_le := Sum.forall.mpr ⟨ha'.card_S_le, hb'.card_S_le⟩
  }

end sum

/-- Multiply in one digit tensor, advancing the ledger. -/
lemma WordReach.step [ReadKnowledge]
    [Finite F] [Nonempty F] {W : View Plane F}
    {κ : Type} [Fintype κ] {b : κ → Low Q F} {o z : Fin n → F → 𝓞 K}
    (reach : WordReach Q s H J D r n d.j)
    (fit : Fits Q D s) (hr : r.Good)
    (digit : FullDigit Q H J D d r.F W b o z) :
    WordReach Q s H J D r n (d.j + 1) := by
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
      width i t := (prog.width i t.1).add_of_le (digit.height i t.2) (fit.step d)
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
        (V.prod W).withFinal lows (visible Q s.m (fun i => y i ∘ Prod.fst)) =
        (V.withFinal a (visible Q s.m y)).prod (W.withLows b) := by
      ext
      constructor
      · rintro ⟨⟨⟨hv, hw⟩, hab⟩, hy⟩
        exact ⟨⟨⟨hv, fun i => hab (.inl i)⟩, hy⟩, hw, fun j => hab (.inr j)⟩
      · rintro ⟨⟨⟨hv, ha⟩, hy⟩, hw, hb⟩
        exact ⟨⟨⟨hv, hw⟩, Sum.forall.mpr ⟨ha, hb⟩⟩, hy⟩
    rw [hp, J.center_prod, H.center_prod]
    unfold lows
    rw [charge_sum, charge_comap, charge_comap]
    have hrw := read_step hr digit.standalone digit.peel (V.withFinal a (visible Q s.m y)) w
    linear_combination prog.price + digit.birth + hrw + (n : ℝ) * on_schedule r Q D d

end


/-- Cost per lane of sending the carry alphabet on the unit axis. -/
def fee (Q : DigitPrime K) (s : Scale Q.q sa) : ℝ :=
  log (Nat.card (WidthBox K (slack s.m + carryOverhead Q)))

/-- A terminal block has only the final low and output budgets, and
a single joint price comparison on the same residue read. -/
structure Block (Q : DigitPrime K) (s : Scale Q.q sa)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (C : ℕ) (R : ℝ)
    (f : Fin 3 → Finset Plane) {E : Type} [Finite E] (V : View Plane E)
    {ι : Type} [Fintype ι] (a : ι → Low Q E) {n : ℕ} (y w : Fin n → E → 𝓞 K) : Prop where
  rich : allWords Q s.m y
  low : LowOK V n a ((s.m : ℝ)^2 * (s.b : ℝ)^50) ((s.m : ℝ)^C)
  output (i e) : WidthLE (y i e) (s.m * Q.c + C * √(log s.m))
  width (i e) : WidthLE (w i e) (accWidth Q s s.N)
  route {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V a) (i : Fin n) (P : Momentum) (hs : P.s = 1) :
    (∃ u, V.Has u (y i) ∧ ((3 / 4 : ℝ) : EReal) < P.coord u) ∨
    (A.Pass s.m (t.eval (w i - y i)) P ∧
      ∀ j, ∃ u ∈ f j, ((3 / 4 : ℝ) : EReal) < P.coord u)
  price :
    n * (R + fee Q s) ≤ J.center ((V.withFinal a (visible Q s.m y)).read (residue Q s.N w) f) -
      H.center (V.read (residue Q s.N w) f) - charge a

def err (Q : DigitPrime K) (D m : ℕ) : ℝ :=
  2 * penalty Q D + log Q.q +
    Module.finrank ℚ K * (slack m + carryOverhead Q + log 3)

def floorPrice (Q : DigitPrime K) (D m : ℕ) (r : ReadFrame) : ℝ :=
  rate r * extra m * log 2 - err Q D m

/-- One positive lane count and one placement suffice. No common rate
of divergence or intermediate precision estimates are imposed. -/
def Supply (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C D : ℕ, ∀ R : ℝ, ∀ᶠ s in Scale.large Q.q sa,
    ∃ (r : ReadFrame) (E : Type) (_ : Finite E) (_ : Nonempty E)
      (ι : Type) (_ : Fintype ι) (n : ℕ) (_ : NeZero n)
      (V : View Plane E) (a : ι → Low Q E) (y w : Fin n → E → 𝓞 K),
      r.Good ∧ R ≤ floorPrice Q D s.m r ∧
      (∀ i u, u ∈ r.anchors → V.Has u (y i)) ∧
      Block Q s H J C (floorPrice Q D s.m r) r.shares V a y w

/-- The upper bound can depend on the output size constant. -/
def Bounded (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∀ C : ℕ, ∃ R : ℝ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y → gain H J V lows y ≤ R

variable {Q : DigitPrime K} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {C n : ℕ} {R : ℝ} {f : Fin 3 → Finset Plane}

section
variable {E ι : Type} {y w : Fin n → E → 𝓞 K}
variable [Finite E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}

private def carryView (V : View Plane E) (f : Fin 3 → Finset Plane)
    (c : Extended Q s w → Fin n → Box Q s) : View Plane (Extended Q s w) :=
  V.read (residue Q s.N w) f ⊔ View.copy axis c

private theorem admissible (b : Block Q s H J C R f V a y w)
    {c : Extended Q s w → Fin n → Box Q s} (hc : Decomposition c) :
    Admissible Q s C (carryView V f c) (fun i => (a i).comap Shares.base)
      (fun i => y i ∘ Shares.base) := by
  have hclose : V.comap Shares.base ≤ (carryView V f c).center :=
    (V.comap_le_read _ _).trans (le_sup_left.trans le_sup_left)
  refine ⟨b.low.pull hclose, fun i z => b.output i z.base, ?_⟩
  intro k _ A t ht i P hP
  rcases b.route (t.project _) (ht.project hclose) i P hP with
    ⟨u, hu, hg⟩ | ⟨hdiff, hj⟩
  · exact ht.available.pass (View.Has.holds fun _ _ h => hu (hclose h)) hg
  change A.Pass s.m (t.eval ((w i - y i) ∘ Shares.base)) P at hdiff
  suffices hw : A.Pass s.m (t.eval (w i ∘ Shares.base)) P by
    have h := hw.sub hdiff
    rw [← map_sub] at h
    convert h using 2
    exact funext fun _ => (sub_sub_cancel ..).symm
  rw [hc i, map_add, map_sum]
  apply SpectralAlgebra.Pass.add
  · refine A.pass_sum fun j _ => ?_
    obtain ⟨u, hu, hg⟩ := hj j
    refine ht.available.pass (View.Has.holds fun z z' h => ?_) hg
    have ez : z.part j = z'.part j := V.has_read_part _ _ j u hu h.1.1
    rw [liftPart, liftPart, ez]
  · have haxis : ((3 / 4 : ℝ) : EReal) < P.coord axis := by
      have he : P.coord axis = P.s := by
        rw [Momentum.s, show axis = EuclideanSpace.single 0 1 by ext i; fin_cases i <;> simp]
      rw [he,hP]
      exact EReal.coe_lt_coe_iff.mpr (by norm_num : (3:ℝ) / 4 < 1)
    refine ht.available.pass (View.Has.holds fun z z' h => ?_) haxis
    rw [h.1.2 rfl]

/-- The exact price comparison survives the carry. No read estimate is
used here. The carry is discarded in the lower estimate for J. -/
theorem Block.realize [Nonempty E] [NeZero n] (b : Block Q s H J C R f V a y w)
    {r : ReadFrame} (hx : ∀ i u, u ∈ r.anchors → V.Has u (y i)) :
    ∃ W : View Plane (Shares (Fin 3) (residue Q s.N w)),
      Admissible Q s C W (fun i => (a i).comap Shares.base)
        (fun i => y i ∘ Shares.base) ∧
      allWords Q s.m (E := Shares (Fin 3) (residue Q s.N w)) (fun i => y i ∘ Shares.base) ∧
      (∀ i u, u ∈ r.anchors → W.center.Has u (y i ∘ Shares.base)) ∧
      R ≤ gain H J W (fun i => (a i).comap Shares.base)
        (visible Q s.m (fun i => y i ∘ Shares.base)) := by
  obtain ⟨c,hc⟩ := exists_carry b.width
  refine ⟨carryView V f c, admissible b hc, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨e,he⟩ := b.rich v
    obtain ⟨z,hz⟩ := Shares.base_surjective (ι := Fin 3) (x := residue Q s.N w) e
    exact ⟨z, fun i => by simpa [Function.comp_apply, hz] using he i⟩
  · intro i u hu
    have hclose : V.comap Shares.base ≤ (carryView V f c).center :=
      (V.comap_le_read _ _).trans (le_sup_left.trans le_sup_left)
    exact fun _ _ h => hx i u hu (hclose h)
  have hH := (H.center_sup_le (V.read (residue Q s.N w) f) _).trans
    (add_le_add le_rfl (H.center_copy_le axis c))
  rw [OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.width_pair, dist_zero_left, norm_axis, one_mul,
    log_card_fin_fun] at hH
  have hJ :
      J.center ((V.withFinal a (visible Q s.m y)).read (residue Q s.N w) f) ≤
        J.center ((carryView V f c).withFinal (fun i => (a i).comap Shares.base)
          (visible Q s.m (fun i => y i ∘ Shares.base))) := by
    apply J.center_mono
    rintro _ _ _ ⟨⟨⟨⟨hV, hshare⟩, _⟩, hl⟩, hy⟩
    exact ⟨⟨⟨hV, hl⟩, hy⟩, hshare⟩
  have hp := b.price
  change n * (R + log (Nat.card (Box Q s))) ≤ _ at hp
  rw [gain, le_div_iff₀ (by exact_mod_cast NeZero.pos n), charge_comap]
  unfold carryView at hJ ⊢
  linear_combination hH + hJ + hp

end
/-! ## Supplying the block from individual digit circuits -/

attribute [local instance] readKnowledge

private theorem finite_width (Q : DigitPrime K) {c : ℝ} (h : Q.c < c) :
    ∀ᶠ m : ℕ in atTop, outputWidth Q m ≤ m * Q.c + c * √(log m) := by
  filter_upwards [OrbitSurplus.width Q.c_pos.le h (2 * Q.C + log 2)] with m hm
  simp only [outputWidth, extra, add_mul, add_assoc]
  exact add_le_add_right hm _

private theorem margin (Q : DigitPrime K) (D : ℕ) (R : ℝ) :
    ∀ᶠ s in Scale.large Q.q sa, ∃ r : ReadFrame, r.Good ∧
      R ≤ floorPrice Q D s.m r ∧
      floorPrice Q D s.m r + fee Q s + s.N * log Q.q * r.F.mass ≤ wordQuota r Q s D s.N := by
  have hq := log_q_pos Q
  have hv : 0 < apertureMass * log 2 / 100 := by
    have := apertureMass_pos
    positivity
  have hres : ∀ᶠ m : ℕ in atTop,
      R + 2 * penalty Q D + log Q.q + Module.finrank ℚ K * (carryOverhead Q + log 3) +
        Module.finrank ℚ K * slack m ≤ apertureMass * log 2 / 100 * extra m :=
    OrbitSurplus.reserve _ _ hv
  filter_upwards [Scale.tendsto_m.eventually hres] with s hs
  have hN : (0 : ℝ) < s.N := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  obtain ⟨r,hr,h⟩ := ReadFrame.exists_good (one_div_pos.mpr hN)
  refine ⟨r,hr,?_,?_⟩
  · have lt : 0 < log 2 := log_pos (by norm_num)
    unfold floorPrice err
    linear_combination hs + (extra s.m : ℝ) * log 2 * rate_lower hr
  rw [← sub_le_iff_le_add', le_div_iff₀ hN] at h
  have hc : fee Q s ≤ Module.finrank ℚ K * (slack s.m + carryOverhead Q + log 3) :=
    log_card_widthBox_le K (carryWidth_nonneg _ _)
  rw [wordQuota, credit_end]
  unfold floorPrice err
  linear_combination log Q.q * h + hc

/-- One way to verify the contextual comparison is to overestimate H's
read using the entire profile. The shared baseline then cancels. -/
theorem of_progress {D : ℕ} {r : ReadFrame} {E ι : Type}
    [Finite E] [Nonempty E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}
    {y w : Fin n → E → 𝓞 K}
    (p : WordProgress s H J D r s.N V a y w) (hr : r.Good) (hC : D + 3 ≤ C)
    (hy : outputWidth Q s.m ≤ s.m * Q.c + C * √(log s.m))
    (hm : R + fee Q s + s.N * log Q.q * r.F.mass ≤ wordQuota r Q s D s.N) :
    Block Q s H J C R r.shares V a y w := by
  refine ⟨p.rich,p.low.mono ?_ ?_, fun i e => (p.output i e).mono hy, p.width, ?_, ?_⟩
  · rw [Scale.N, Nat.cast_mul, Nat.cast_pow, mul_mul_mul_comm, ← pow_two, ← pow_add]
    have : (1 : ℝ) ≤ s.b := by exact_mod_cast s.b_pos
    gcongr
    norm_num
  · calc
      _ ≤ (s.m : ℝ) ^ 3 * (s.m : ℝ) ^ D := by gcongr; exact s.N_le
      _ ≤ _ := by
        rw [mul_comm, ← pow_add]
        exact pow_le_pow_right₀ (by exact_mod_cast s.m_pos) hC
  · intro k _ A t ht i P hP
    rcases hr.placement P hP with ⟨u, hu, hg⟩ | ⟨x, hx, rfl, hs, hj⟩
    · exact Or.inl ⟨u,p.has i u hu,hg⟩
    exact Or.inr ⟨p.tag t ht i x hx hs, hj⟩
  · have hread := H.readCost_le V (residue Q s.N w) r.F
    rw [log_card_vec] at hread
    have base : ∀ G : Type, [AddCommGroup G] → [Finite G] →
        H.baseline G r.shares = J.baseline G r.shares := by
      intro G _ _
      rw [H.baseline_eq, J.baseline_eq]
    have hp := p.price
    rw [ReadFrame.F, H.readCost_mask, Price.maskCost, base] at hread
    rw [ReadFrame.F, J.readCost_mask, Price.maskCost] at hp
    rw [ReadFrame.F] at hm
    have hcost := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)
    linear_combination hcost + hread + hp

theorem from_circuits (h : HasDigitCircuits Q sa H J) : Supply Q sa H J := by
  obtain ⟨D,hd⟩ := h
  obtain ⟨C,hC⟩ := exists_nat_gt (max Q.c (D + 3 : ℝ))
  rw [max_lt_iff] at hC
  refine ⟨C, D, fun R => ?_⟩
  filter_upwards [hd, OrbitFits.eventually_fits Q D, margin Q D R,
    Scale.tendsto_m.eventually (finite_width Q hC.1)] with s hs fit hw hy
  obtain ⟨r,hr,large,hm⟩ := hw
  obtain ⟨n,hn,hdigits⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.mpr fun d => hs d _ hr.aperture_profile)).exists
  let : NeZero n := ⟨hn.ne'⟩
  have full : ∀ j, s.m ≤ j → j ≤ s.N → WordReach Q s H J D r n j := by
    intro j hlo
    induction j, hlo using Nat.le_induction with
    | base => exact fun _ => start fit hr
    | succ j hlo ih =>
      intro hj
      obtain ⟨_,_,_,_,_,_,_,_,_,digit⟩ := hdigits ⟨j,hlo,hj⟩
      exact (ih (Nat.le_of_lt hj)).step fit hr digit
  obtain ⟨E,_,_,ι,_,V,a,y,w,p⟩ := full _ s.m_le_N le_rfl
  exact ⟨r,E,inferInstance,inferInstance,ι,inferInstance,n,inferInstance,V,a,y,w,
    hr,large,p.has,of_progress p hr (by exact_mod_cast hC.2.le) hy hm⟩


/-- The label supplied to the final site is just the packed sign word.
The larger tagged value is a witness for arithmetic recovery. -/
theorem sharp (h : HasDigitCircuits Q sa H J) :
    ∃ C D : ℕ, ∀ R : ℝ, ∀ᶠ s in Scale.large Q.q sa,
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (n : ℕ) (_ : NeZero n) (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      ∃ r : ReadFrame, r.Good ∧ R ≤ floorPrice Q D s.m r ∧
      Admissible Q s C V a y ∧ allWords Q s.m y ∧
      (∀ i u, u ∈ r.anchors → V.center.Has u (y i)) ∧
      floorPrice Q D s.m r ≤ gain H J V a (visible Q s.m y) := by
  obtain ⟨C,D,hC⟩ := from_circuits h
  refine ⟨C,D,fun R => ?_⟩
  filter_upwards [hC R] with s hs
  obtain ⟨r,E,_,_,ι,_,n,_,V,a,y,w,hr,large,hx,b⟩ := hs
  obtain ⟨W,adm,rich,has,hg⟩ := b.realize (r := r) hx
  exact ⟨_,inferInstance,inferInstance,ι,inferInstance,n,inferInstance,W,_,_,r,hr,large,adm,rich,has,hg⟩

theorem expensive (h : HasDigitCircuits Q sa H J) :
    ∃ C : ℕ, ∀ R : ℝ, ∀ᶠ s in Scale.large Q.q sa,
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (n : ℕ) (_ : NeZero n) (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Admissible Q s C V a y ∧ allWords Q s.m y ∧
      R ≤ gain H J V a (visible Q s.m y) := by
  obtain ⟨C,D,hC⟩ := sharp h
  refine ⟨C,fun R => ?_⟩
  filter_upwards [hC R] with s hs
  obtain ⟨E,_,_,ι,_,n,_,V,a,y,_,_,large,adm,rich,_,hg⟩ := hs
  exact ⟨E,inferInstance,inferInstance,ι,inferInstance,n,inferInstance,V,a,y,adm,rich,large.trans hg⟩

theorem projected_le (m : ℕ) {E ι : Type} [Finite E] [Fintype ι]
    (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K) :
    gain H J V a (visible Q m y) ≤ gain H J V a y := by
  unfold gain
  apply div_le_div_of_nonneg_right _ (by positivity)
  gcongr
  intro u e f h
  refine ⟨h.1, fun hu => ?_⟩
  funext i
  exact congrArg (fun z : 𝓞 K => ((word Q m z).val : 𝓞 K))
    (show y i e = y i f from congrFun (h.2 hu) i)

section observed
variable {m : ℕ} {E ι X : Type} [Finite E] [Nonempty E] [Fintype ι]
variable {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}
variable {r : ReadFrame}

def tuple (Q : DigitPrime K) (m : ℕ) (y : Fin n → E → 𝓞 K)
    (e : E) (i : Fin n) : Word m := word Q m (y i e)

def observation (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K)
    (f : (Fin n → Word m) → X) : View Plane E :=
  V.withLows a ⊔ View.copy finalSite (f ∘ tuple Q m y)

def observedGain (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K)
    (f : (Fin n → Word m) → X) : ℝ :=
  (J.center (observation V a y f) - H.center V - charge a) / n

omit [Finite E] [Nonempty E] in
lemma visible_eq :
    V.withFinal a (visible Q m y) = observation V a y (id : (Fin n → Word m) → _) := by
  ext u e e'
  simp only [View.withFinal, observation, View.rel_sup, View.rel_copy, Function.comp_apply,
    id_eq, funext_iff, tuple, visible, Nat.cast_inj, (ZMod.val_injective _).eq_iff]

omit [Finite E] [Nonempty E] in
/-- What the anchors hold is preserved under any deterministic re-encoding. -/
lemma held_tuple (hx : ∀ i u, u ∈ r.anchors → V.center.Has u (y i)) :
    V.center.HoldsOn r.cell (tuple Q m y) := by
  refine View.holdsOn_hull_iff.mpr fun u hu => View.Has.holds ?_
  intro e e' h
  funext i
  exact congrArg (word Q m) (hx i u hu h)

omit [Nonempty E] in
lemma observed_le (f : (Fin n → Word m) → X) :
    observedGain H J V a y f ≤ gain H J V a (visible Q m y) := by
  unfold observedGain gain
  rw [visible_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  gcongr
  intro u e e' h
  exact ⟨h.1, fun hu => congrArg f (h.2 hu)⟩

/-- Outcome f and a supplementary label of M values determine the full word. -/
lemma supplement (hx : ∀ i u, u ∈ r.anchors → V.center.Has u (y i))
    (f : (Fin n → Word m) → X) {M : ℕ} (b : (Fin n → Word m) → Fin M)
    (dec : ∀ v w, f v = f w → b v = b w → v = w) :
    gain H J V a (visible Q m y) - rate r * log M / n ≤ observedGain H J V a y f := by
  have hinc : V ≤ observation V a y f := le_sup_left.trans le_sup_left
  have hheld := ((held_tuple (Q := Q) (m := m) hx).map b).mono (View.center_mono hinc)
  have h := J.center_reveal_width (observation V a y f) (b ∘ tuple Q m y)
    r.cell {finalSite} hheld
  rw [View.copies_singleton, Cell.hull_singleton, Nat.card_fin] at h
  have hle : observation V a y (id : (Fin n → Word m) → _) ≤
      observation V a y f ⊔ View.copy finalSite (b ∘ tuple Q m y) := by
    intro u e e' he
    exact ⟨he.1.1, fun hu => dec _ _ (he.1.2 hu) (he.2 hu)⟩
  have hp := (J.center_mono hle).trans h
  unfold gain observedGain rate
  rw [visible_eq, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linear_combination hp

/-- M counts distinct input words per observation, not underlying states. -/
theorem fiber_bound (hx : ∀ i u, u ∈ r.anchors → V.center.Has u (y i))
    (f : (Fin n → Word m) → X) {M : ℕ}
    (bound : ∀ x, Nat.card {w // f w = x} ≤ M) :
    gain H J V a (visible Q m y) - rate r * log M / n ≤ observedGain H J V a y f ∧
    observedGain H J V a y f ≤ gain H J V a (visible Q m y) := by
  classical
  have em (x : X) : Nonempty ({w // f w = x} ↪ Fin M) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using bound x
  let b (x : X) := Classical.choice (em x)
  refine ⟨supplement hx f (fun w => b (f w) ⟨w,rfl⟩) ?_, observed_le f⟩
  intro v w h h'
  change b (f v) ⟨v,rfl⟩ = b (f w) ⟨w,rfl⟩ at h'
  have he : b (f w) ⟨v,h⟩ = b (f w) ⟨w,rfl⟩ := by
    refine Eq.trans ?_ h'
    exact (show ∀ x (p : f v = x), b x ⟨v,p⟩ = b (f v) ⟨v,rfl⟩ by
      intro x p
      subst x
      rfl) _ h
  exact congrArg Subtype.val ((b (f w)).injective he)

/-- Absolute upper bound on the extra price of this one observation. -/
theorem reveal [Finite X] (hx : ∀ i u, u ∈ r.anchors → V.center.Has u (y i))
    (f : (Fin n → Word m) → X) :
    J.center (observation V a y f) - J.center (V.withLows a) ≤ rate r * log (Nat.card X) := by
  have hinc : V ≤ V.withLows a := le_sup_left
  have hheld := ((held_tuple (Q := Q) (m := m) hx).map f).mono (View.center_mono hinc)
  have h := J.center_reveal_width (V.withLows a) (f ∘ tuple Q m y)
    r.cell {finalSite} hheld
  rw [View.copies_singleton, Cell.hull_singleton] at h
  exact sub_le_iff_le_add'.mpr h

end observed

/-- An excess need only buy an observation removing a fixed fraction
of log ambiguity. It may depend on the configuration and direction. -/
def PartialCap (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∀ C : ℕ, ∃ B δ : ℝ, 0 < δ ∧ ∀ᶠ s in Scale.large Q.q sa,
    ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V a y → allWords Q s.m y →
      ∃ (X : Type) (f : (Fin n → Word s.m) → X) (M : ℕ),
        (∀ x, Nat.card {w // f w = x} ≤ M) ∧
        log M ≤ (n : ℝ) * (1 - δ) * extra s.m * log 2 ∧
        observedGain H J V a y f ≤ B

theorem no_excess_of_partial (h : HasDigitCircuits Q sa H J) (cap : PartialCap Q sa H J) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨C,D,lower⟩ := sharp h
  obtain ⟨B,δ,hδ,upper⟩ := cap C
  have hΔ := apertureMass_pos
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have hres : ∀ᶠ m : ℕ in atTop,
      B + 1 + 2 * penalty Q D + log Q.q + Module.finrank ℚ K * (carryOverhead Q + log 3) +
        Module.finrank ℚ K * slack m ≤ δ * apertureMass * log 2 / 100 * extra m :=
    OrbitSurplus.reserve _ _ (by positivity)
  filter_upwards [lower 0, upper, Scale.tendsto_m.eventually hres] with s hs hu budget
  obtain ⟨E,_,_,ι,_,n,_,V,a,y,r,hr,_,ha,rich,hx,hg⟩ := hs
  intro g he
  obtain ⟨X,f,M,mult,loss,cost⟩ := hu g he ha rich
  have hpos : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hrate : 0 ≤ rate r := (by positivity : 0 ≤ apertureMass / 100).trans (rate_lower hr)
  have lost : rate r * log M / n ≤ rate r * (1 - δ) * extra s.m * log 2 := by
    rw [div_le_iff₀ hpos]
    linear_combination rate r * loss
  have step := (fiber_bound (H := H) (J := J) (a := a) hx f mult).1.trans cost
  unfold floorPrice err at hg
  have contra : B+1 ≤ B := by
    linear_combination budget + δ * (extra s.m : ℝ) * log 2 * rate_lower hr + hg + lost + step
  exact (lt_add_one B).not_ge contra

theorem Bounded.partialCap (cap : Bounded Q sa H J) : PartialCap Q sa H J := by
  intro C
  obtain ⟨B,h⟩ := cap C
  refine ⟨B,1,one_pos,?_⟩
  filter_upwards [h] with s hs
  intro g he E _ _ ι _ n _ V a y adm _
  refine ⟨Fin n → Word s.m, id, 1, ?_, by simp,
    (observed_le id).trans ((projected_le s.m V a y).trans (hs g he adm))⟩
  intro x
  have : Subsingleton {w : Fin n → Word s.m // id w = x} :=
    ⟨fun v w => Subtype.ext (v.property.trans w.property.symm)⟩
  have : Nonempty {w : Fin n → Word s.m // id w = x} := ⟨⟨x,rfl⟩⟩
  exact Nat.card_unique.le

namespace Turns
abbrev Pair := Bool × Bool
def turn (a : Fin 3) (t : Bool) : Fin 3 := a + if t then 1 else 2
def next (a : Fin 3) (p : Pair) := turn (turn a p.1) p.2
def readPair (d a : Fin 3) (p : Pair) : Pair :=
  (decide (turn a p.1 = d), decide (next a p = d))
def hint (d a : Fin 3) (p : Pair) : Bool := if a = d then p.1 else p.2

theorem two_steps : ∀ (d a : Fin 3) (p q : Pair),
    readPair d a p = readPair d a q → hint d a p = hint d a q → p = q := by decide

variable {k : ℕ}
def pos (v : Fin k → Pair) : ℕ → Fin 3
  | 0 => 0
  | j+1 => if h : j < k then next (pos v j) (v ⟨j,h⟩) else 0

def record (d : Fin 3) (v : Fin k → Pair) (j : Fin k) : Pair :=
  readPair d (pos v j.val) (v j)
def hints (d : Fin 3) (v : Fin k → Pair) (j : Fin k) : Bool :=
  hint d (pos v j.val) (v j)

theorem decode {d : Fin 3} (v w : Fin k → Pair)
    (hr : record d v = record d w) (hh : hints d v = hints d w) : v = w := by
  have one (j : Fin k) (e : pos v j.val = pos w j.val) : v j = w j := by
    apply two_steps d (pos w j.val)
    · simpa only [record, e] using congrFun hr j
    · simpa only [hints, e] using congrFun hh j
  have eq (j : ℕ) : pos v j = pos w j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      by_cases hj : j < k
      · simp only [pos, dite_eq_left hj, ih, one ⟨j,hj⟩ ih]
      · simp only [pos, dite_eq_right hj]
  exact funext fun j => one j (eq _)

/-- A choice of spelling by pairs of successive turns and at most one trailing bit. -/
def spell (m : ℕ) : Word m ≃
    (Fin (extra m / 2) → Pair) × Fin (2 ^ (extra m % 2)) := by
  apply Fintype.equivOfCardEq
  simp only [Word, Pair, ZMod.card, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rw [show (2 : ℕ) * 2 = 2^2 by decide, ← pow_mul, ← pow_add]
  congr 1
  omega

variable {m : ℕ}
/-- Occupancy after each of the first 2⌊r/2⌋ turns. No last unpaired turn is needed. -/
def camera (d : Fin 3) (z : Fin n → Word m) (i : Fin n) :=
  record d (spell m (z i)).1

def advice (d : Fin 3) (z : Fin n → Word m) (i : Fin n) :=
  (hints d (spell m (z i)).1, (spell m (z i)).2)

theorem ambiguity (d : Fin 3)
    (x : Fin n → Fin (extra m / 2) → Pair) :
    Nat.card {z : Fin n → Word m // camera d z = x} ≤
      2 ^ ((extra m / 2 + extra m % 2) * n) := by
  let a : {z : Fin n → Word m // camera d z = x} →
      (Fin n → (Fin (extra m / 2) → Bool) × Fin (2 ^ (extra m % 2))) :=
    fun z => advice d z.val
  have ha : Function.Injective a := by
    intro v w h
    apply Subtype.ext
    funext i
    apply (spell m).injective
    have e := congrFun (v.property.trans w.property.symm) i
    have tailBit := congrArg Prod.snd (congrFun h i)
    exact Prod.ext (decode _ _ (d := d) e (congrArg Prod.fst (congrFun h i))) tailBit
  have h := Nat.card_le_card_of_injective a ha
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ← pow_add, ← pow_mul] using h

/-- It suffices to bound one corner's occupancy trace, even if the
corner is selected after seeing the configuration. -/
def Cap (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∀ C : ℕ, ∃ B : ℝ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V a y → allWords Q s.m y →
      ∃ d : Fin 3, observedGain H J V a y (camera (m := s.m) d) ≤ B

theorem Cap.partialCap (h : Cap Q sa H J) : PartialCap Q sa H J := by
  intro C
  obtain ⟨B,hu⟩ := h C
  have ev : ∀ᶠ m : ℕ in atTop, (2 : ℝ) + 0 * slack m ≤ 1 * extra m :=
    OrbitSurplus.reserve _ _ one_pos
  refine ⟨B,1/3,by norm_num,?_⟩
  filter_upwards [hu,Scale.tendsto_m.eventually ev] with s hs hm
  intro g he E _ _ ι _ n _ V a y adm all
  obtain ⟨d,cost⟩ := hs g he adm all
  refine ⟨_,camera d,_,ambiguity d,?_,cost⟩
  simp only [zero_mul, add_zero, one_mul] at hm
  have large : 2 ≤ extra s.m := by exact_mod_cast hm
  have hnat : 3 * (extra s.m / 2 + extra s.m % 2) ≤ 2 * extra s.m := by omega
  have hreal : (3 : ℝ) * ↑(extra s.m / 2 + extra s.m % 2) ≤ 2 * extra s.m := by
    exact_mod_cast hnat
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul]
  have l2 : 0 < log 2 := log_pos (by norm_num)
  linear_combination (n : ℝ) * log 2 / 3 * hreal

theorem Bounded_to_camera (h : Bounded Q sa H J) : Cap Q sa H J := by
  intro C
  obtain ⟨B,hu⟩ := h C
  refine ⟨B,?_⟩
  filter_upwards [hu] with s hs
  intro g he E _ _ ι _ n _ V a y adm _
  exact ⟨0, (observed_le _).trans ((projected_le s.m V a y).trans (hs g he adm))⟩

theorem no_excess_of_camera (h : HasDigitCircuits Q sa H J) (cap : Cap Q sa H J) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g :=
  no_excess_of_partial h cap.partialCap

end Turns

theorem no_excess (h : HasDigitCircuits Q sa H J) (cap : Bounded Q sa H J) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨C,lower⟩ := expensive h
  obtain ⟨B,upper⟩ := cap C
  filter_upwards [lower (B+1), upper] with s hs hu
  obtain ⟨_,_,_,_,_,_,_,V,a,y,ha,_,hg⟩ := hs
  intro g he
  exact (lt_add_one B).not_ge (hg.trans ((projected_le s.m V a y).trans (hu g he ha)))

end
end FieldTarget.WordTrial
#print axioms FieldTarget.WordTrial.start
#print axioms FieldTarget.WordTrial.sharp
#print axioms FieldTarget.WordTrial.expensive
#print axioms FieldTarget.WordTrial.projected_le
#print axioms FieldTarget.WordTrial.fiber_bound
#print axioms FieldTarget.WordTrial.reveal
#print axioms FieldTarget.WordTrial.Bounded.partialCap
#print axioms FieldTarget.WordTrial.no_excess_of_partial
#print axioms FieldTarget.WordTrial.no_excess
#print axioms FieldTarget.WordTrial.Turns.ambiguity
#print axioms FieldTarget.WordTrial.Turns.Bounded_to_camera
#print axioms FieldTarget.WordTrial.Turns.no_excess_of_camera

namespace FieldTarget.WordTrial
open Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.Transcendence.Tensor (Plane)
noncomputable section
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
  {m n k M : ℕ} {E ι : Type} [Finite E] [Nonempty E] [Fintype ι]
  {V U : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}
  {r : ReadFrame}

theorem jointColor (J : ColdPrice (ZMod Q.q))
    (hx : ∀ i u, u ∈ r.anchors → V.center.Has u (y i))
    (hu : V.withLows a ≤ U)
    (b : (Fin k → Fin n → Word m) → Fin M)
    (dec : ∀ e e' : Fin k → E, (∀ i, U.rel finalSite (e i) (e' i)) →
      b (tuple Q m y ∘ e) = b (tuple Q m y ∘ e') →
      tuple Q m y ∘ e = tuple Q m y ∘ e') :
    (k : ℝ) * J.center (V.withFinal a (visible Q m y)) ≤
      k * J.center U + rate r * log M := by
  let c : (Fin k → E) → Fin M := fun e => b (tuple Q m y ∘ e)
  have hv : V ≤ U := le_sup_left.trans hu
  have held : (U.pow k).center.HoldsOn r.cell c := by

    refine View.holdsOn_hull_iff.mpr fun u h => View.Has.holds ?_
    intro e e' he
    rw [View.center_pow] at he
    apply congrArg b
    funext i j
    exact congrArg (word Q m) (hx j u h (View.center_mono hv (he i)))
  have h := J.center_reveal_width (U.pow k) c r.cell {finalSite} held
  rw [View.copies_singleton, Cell.hull_singleton, Nat.card_fin, J.center_pow] at h
  have le : (V.withFinal a (visible Q m y)).pow k ≤
      U.pow k ⊔ View.copy finalSite c := by
    rw [visible_eq]
    intro u e e' he i
    refine ⟨hu (he.1 i), ?_⟩
    intro eq
    subst u
    exact congrFun (dec e e' he.1 (he.2 rfl)) i
  have z := (J.center_mono le).trans h
  rw [J.center_pow] at z
  simpa [rate, mul_comm] using z

#print axioms jointColor
end
end FieldTarget.WordTrial

open Finset Real
namespace OrbBalance
noncomputable section
abbrev G (k : ℕ) := Fin k → ZMod 3
variable {k : ℕ}

def cross (k : ℕ) : G k × G k ≃ G k × G k where
  toFun p := (p.2 - p.1, p.2 + p.1)
  invFun p := (p.1 - p.2, -(p.1 + p.2))
  left_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i
    · exact (by decide : ∀ a b : ZMod 3, b-a-(b+a)=a) (x i) (y i)
    · exact (by decide : ∀ a b : ZMod 3, -(b-a+(b+a))=b) (x i) (y i)
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i
    · exact (by decide : ∀ a b : ZMod 3, -(a+b)-(a-b)=a) (x i) (y i)
    · exact (by decide : ∀ a b : ZMod 3, -(a+b)+(a-b)=b) (x i) (y i)

def hits : List (G k) → G k → ℕ
  | [], x => if x = 0 then 1 else 0
  | v :: l, x => hits l (x-v) + hits l (x+v)

def pot (l : List (G k)) := ∑ x : G k, (2:ℝ) ^ hits l x

theorem total (l : List (G k)) : ∑ v : G k, pot (v::l) = pot l ^ 2 := by
  have h := (cross k).sum_comp (fun p => (2:ℝ)^hits l p.1 * 2^hits l p.2)
  simp only [Fintype.sum_prod_type, cross, Equiv.coe_fn_mk] at h
  rw [sq, pot, sum_mul]
  simpa only [pot, hits, pow_add, mul_sum] using h

lemma size (k : ℕ) : (Fintype.card (G k) : ℝ) = 3^k := by
  simp [G,ZMod.card]

theorem choose (k n : ℕ) : ∃ l : List (G k), l.length = n ∧
    pot l ≤ 3^k * (1 + 1/(3:ℝ)^k)^(2^n : ℕ) := by
  induction n with
  | zero =>
    refine ⟨[],rfl,?_⟩
    have he (x : G k) : (2:ℝ)^hits [] x = 1 + if x=0 then 1 else 0 := by
      by_cases h : x=0 <;> norm_num [hits,h]
    simp only [pot,he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,size,
      mul_one,sum_ite_eq',mem_univ,ite_true,pow_zero,pow_one]
    exact le_of_eq (by field_simp)
  | succ n ih =>
    obtain ⟨l,hl,h⟩ := ih
    have aux : (∑ v : G k, pot (v::l)) ≤
        ∑ _v : G k, (3:ℝ)^k * (1 + 1/(3:ℝ)^k)^(2^(n+1) : ℕ) := by
      rw [total,sum_const,card_univ,nsmul_eq_mul,size,pow_succ (2:ℕ),pow_mul]
      have hp : 0 ≤ pot l := by unfold pot; positivity
      exact (pow_le_pow_left₀ hp h 2).trans_eq (by ring)
    obtain ⟨v,_,hv⟩ := Finset.exists_le_of_sum_le univ_nonempty aux
    exact ⟨v::l,by simp [hl],hv⟩

theorem balanced (k n : ℕ) : ∃ l : List (G k), l.length=n ∧ ∀ x,
    (hits l x : ℝ)*log 2 ≤ k*log 3 + (2:ℝ)^n/3^k := by
  obtain ⟨l,hl,h⟩ := choose k n
  refine ⟨l,hl,fun x => ?_⟩
  have single : (2:ℝ)^hits l x ≤ pot l :=
    single_le_sum (f := fun z => (2:ℝ)^hits l z) (fun z _ => by positivity) (mem_univ x)
  have hh := Real.log_le_log (by positivity) (single.trans h)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at hh
  push_cast at hh
  have hb := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<1+1/(3:ℝ)^k)
  linear_combination hh + (2:ℝ)^n * hb

theorem fixed35 : ∃ l : List (G 35), l.length=81 ∧ ∀ x, hits l x ≤ 2^27 := by
  obtain ⟨l,hl,h⟩ := balanced 35 81
  refine ⟨l,hl,fun x => ?_⟩
  have lo : (0.69:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hi := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  have z := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) (hits l x))
  have bound : (hits l x : ℝ) ≤ 2^27 := by linarith [h x]
  exact_mod_cast bound

theorem active61 : ∃ l : List (G 35), l.length=61 ∧ ∀ x, hits l x ≤ 121 := by
  obtain ⟨l,hl,h⟩ := balanced 35 61
  refine ⟨l,hl,fun x => ?_⟩
  have lo := Real.log_two_gt_d9
  have hi := Real.log_three_lt_d9
  have z := mul_le_mul_of_nonneg_left lo.le (Nat.cast_nonneg (α:=ℝ) (hits l x))
  have bound : (hits l x : ℝ) < 122 := by linarith [h x]
  have nat : hits l x < 122 := by exact_mod_cast bound
  omega

#print axioms balanced
#print axioms fixed35
#print axioms active61
end
end OrbBalance
namespace OrbBalance
noncomputable section
variable {k : ℕ}

def scan : (l : List (G k)) → (Fin l.length → Bool) → G k
  | [], _ => 0
  | v :: l, w => scan l (fun i => w i.succ) + (if w 0 then v else -v)

theorem count (l : List (G k)) (x : G k) :
    (∑ w : Fin l.length → Bool, if scan l w = x then 1 else 0) = hits l x := by
  induction l generalizing x with
  | nil => simp [scan,hits,eq_comm]
  | cons v l ih =>
    refine Eq.trans ((Fin.consEquiv (n:=l.length) (fun _ => Bool)).sum_comp
      (fun w => if scan (v::l) w = x then (1:ℕ) else 0)).symm ?_
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,scan,Fin.cons_succ,Fin.cons_zero,
      ite_true,Bool.false_eq_true,ite_false,← eq_sub_iff_add_eq,sub_neg_eq_add,hits,ih]

theorem fiber (l : List (G k)) (x : G k) :
    Nat.card {w : Fin l.length → Bool // scan l w = x} = hits l x := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
  exact count l x

#print axioms fiber
end
end OrbBalance
namespace FieldTarget.WordTrial.Sketch
open Filter NumberField Real OrbBalance
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open OAI.NumberTheory.Transcendence.Tensor (Plane)
noncomputable section
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
  {sa : ScaleParams} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {m n : ℕ}

structure Reader where
  cols : List (G 35)
  len : cols.length = 61
  bound : ∀ x, hits cols x ≤ 121

theorem existsReader : Nonempty Reader := by
  obtain ⟨l,hl,h⟩ := active61
  exact ⟨l,hl,h⟩

variable (A : Reader)

def splitWord (m : ℕ) : Word m ≃
    (Fin (extra m / 61) → Fin A.cols.length → Bool) × Fin (2^(extra m % 61)) := by
  apply Fintype.equivOfCardEq
  simp only [Word,ZMod.card,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,A.len,← pow_mul,← pow_add]
  congr 1
  omega

def sketch (z : Fin n → Word m) (i : Fin n) (j : Fin (extra m / 61)) :=
  scan A.cols ((splitWord A m (z i)).1 j)

theorem ambiguity (x : Fin n → Fin (extra m / 61) → G 35) :
    Nat.card {z : Fin n → Word m // sketch A z = x} ≤
      2^((7 * (extra m / 61) + extra m % 61)*n) := by
  classical
  have embed (t : G 35) : Nonempty ({w // scan A.cols w = t} ↪ Fin (2^7)) := by
    apply Function.Embedding.nonempty_of_card_le
    have h := (fiber A.cols t).le.trans ((A.bound t).trans (by decide : 121 ≤ 2^7))
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using h
  let b (t : G 35) := Classical.choice (embed t)
  let f : {z : Fin n → Word m // sketch A z = x} →
      (Fin n → (Fin (extra m / 61) → Fin (2^7)) × Fin (2^(extra m % 61))) :=
    fun z i => (fun j => b (x i j) ⟨(splitWord A m (z.val i)).1 j,
      congrFun (congrFun z.property i) j⟩, (splitWord A m (z.val i)).2)
  have inj : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    funext i
    apply (splitWord A m).injective
    have tailBit := congrArg Prod.snd (congrFun h i)
    refine Prod.ext ?_ tailBit
    funext j
    have e := congrFun (congrArg Prod.fst (congrFun h i)) j
    exact congrArg Subtype.val ((b (x i j)).injective e)
  have h := Nat.card_le_card_of_injective f inj
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,← pow_mul,← pow_add] using h

def Cap (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∀ C : ℕ, ∃ B : ℝ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V a y → allWords Q s.m y →
      ∃ A : Reader, observedGain H J V a y (sketch (m := s.m) A) ≤ B

theorem partialBound (h : Cap Q sa H J) : PartialCap Q sa H J := by
  intro C
  obtain ⟨B,hu⟩ := h C
  have ev : ∀ᶠ m : ℕ in atTop, (610 : ℝ) + 0 * slack m ≤ 1 * extra m :=
    OrbitSurplus.reserve _ _ one_pos
  refine ⟨B,4/5,by norm_num,?_⟩
  filter_upwards [hu,Scale.tendsto_m.eventually ev] with s hs hm
  intro g he E _ _ ι _ n _ V a y adm all
  obtain ⟨A,cost⟩ := hs g he adm all
  refine ⟨_,sketch A,_,ambiguity A,?_,cost⟩
  simp only [zero_mul,add_zero,one_mul] at hm
  have large : 610 ≤ extra s.m := by exact_mod_cast hm
  have hnat : 5 * (7 * (extra s.m / 61) + extra s.m % 61) ≤ extra s.m := by omega
  have hreal : (5 : ℝ) * ↑(7 * (extra s.m / 61) + extra s.m % 61) ≤ extra s.m := by
    exact_mod_cast hnat
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul]
  have l2 : 0 < log 2 := log_pos (by norm_num)
  linear_combination (n : ℝ) * log 2 / 5 * hreal

theorem no_excess_of_sketch (h : HasDigitCircuits Q sa H J) (cap : Cap Q sa H J) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g :=
  no_excess_of_partial h (partialBound cap)

#print axioms existsReader
#print axioms ambiguity
#print axioms no_excess_of_sketch
end
end FieldTarget.WordTrial.Sketch
