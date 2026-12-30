import OrbPlan
/-!
## A source with a variable-length binary suffix

Based on OrbPrior, the local AxisRadix and OpenAI math DigitSum,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The plan is fixed before the base step. The digit pass keeps the
sharper widths of both the label and the accumulator.
-/
noncomputable section
namespace OrbArithmetic.Thin
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open FieldTarget.WordTrial (rate rate_lower)
open private low_sum charge_sum read_step due from OrbPrior
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable (p : Plan)
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
abbrev Word := ZMod (2 ^ p.bits)

def word (Q : DigitPrime K) (m : ℕ) (x : 𝓞 K) : Word p :=
  ((Q.red (m + p.bits) x).val / Q.q ^ m : ℕ)

def visible (Q : DigitPrime K) (m : ℕ) {n : ℕ} {E : Type}
    (y : Fin n → E → 𝓞 K) (i : Fin n) (e : E) : 𝓞 K :=
  ((word p Q m (y i e)).val : 𝓞 K)

def allWords (Q : DigitPrime K) (m : ℕ) {n : ℕ} {E : Type}
    (y : Fin n → E → 𝓞 K) : Prop :=
  ∀ v : Fin n → Word p, ∃ e, ∀ i, word p Q m (y i e) = v i

def wordQuota (r : ReadFrame) (Q : DigitPrime K) (s : Scale Q.q sa) (D j : ℕ) : ℝ :=
  (j : ℝ) * log Q.q * apertureMass + rate r * p.bits * log 2 -
    credit s.N j * penalty Q D

section
variable {Q : DigitPrime K}
structure WordProgress (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (j : ℕ)
    {E : Type} [Finite E] (V : View Plane E) {ι : Type} [Fintype ι] (lows : ι → Low Q E)
    {n : ℕ} (y w : Fin n → E → 𝓞 K) : Prop where
  rich : allWords p Q s.m y
  low : LowOK V n lows
    ((j : ℝ) * ((s.m : ℝ) * (s.b : ℝ) ^ 10))
    ((j : ℝ) * (s.m : ℝ) ^ D)
  has (i) (u) (hu : u ∈ r.anchors) : V.Has u (y i)
  output (i e) : WidthLE (y i e) (outWidth p Q s.m)
  width (i e) : WidthLE (w i e) (widthAt p Q s j)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hP : P ∈ aperturePlus) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (w i - y i)) (Momentum.of P)
  price :
    n * wordQuota p r Q s D j ≤
      J.center (V.withFinal lows (visible p Q s.m y)) - H.center V - charge lows +
      J.readCost (V.withFinal lows (visible p Q s.m y)) (residue Q j w) r.F

variable (Q)

/-- WordProgress to depth `j`, at fixed lane count. -/
def WordReach (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (n j : ℕ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E)
    (y w : Fin n → E → 𝓞 K), WordProgress p s H J D r j V lows y w
end

section
variable (Q : DigitPrime K)
section label
variable (m n : ℕ)
private abbrev Label : Type := (Fin n → ZMod (Q.q ^ m)) × (Fin n → Word p)
variable {n}

private def embedWord (v : Word p) : ZMod (Q.q ^ p.bits) := (v.val : ℕ)

private lemma embed_val (v : Word p) : (embedWord p Q v).val = v.val := by
  have h : v.val < Q.q ^ p.bits :=
    v.val_lt.trans_le (Nat.pow_le_pow_left Q.prime_q.two_le _)
  rw [embedWord, ZMod.val_natCast, Nat.mod_eq_of_lt h]

private def output (i : Fin n) (t : Label p Q m n) : 𝓞 K :=
  AxisRadix.join Q (t.1 i) (embedWord p Q (t.2 i))

private lemma red_output (t : Label p Q m n) (i : Fin n) :
    Q.red m (output p Q m i t) = t.1 i := AxisRadix.prefix_read Q _ _

private lemma decode_output (t : Label p Q m n) (i : Fin n) :
    word p Q m (output p Q m i t) = t.2 i := by
  unfold output word
  rw [AxisRadix.packed_read, embed_val, Nat.add_mul_div_left _ _ (pow_pos Q.q_pos _),
      Nat.div_eq_of_lt (t.1 i).val_lt, zero_add, ZMod.natCast_zmod_val]


private lemma output_width (i : Fin n) (t : Label p Q m n) :
    WidthLE (output p Q m i t) (outWidth p Q m) :=
  AxisRadix.width Q (t.1 i) (embedWord p Q (t.2 i))

variable (n)
private def diag (a b : Finset Plane) : View Plane (Label p Q m n) :=
  (View.copies a id).prod (View.copies b id)
private def emptyLows : Empty → Low Q (Label p Q m n) := Empty.elim
variable (a b : Finset Plane)
private lemma rel_diag (u : Plane) (x y : Label p Q m n) :
    (diag p Q m n a b).rel u x y ↔ (u ∈ a → x.1 = y.1) ∧ (u ∈ b → x.2 = y.2) := by
  simp only [diag, View.rel_prod, View.rel_copies, id_eq]

private lemma final_diag :
    (diag p Q m n a a).withFinal (emptyLows p Q m n) (visible p Q m (output p Q m)) =
      diag p Q m n a (insert finalSite a) := by
  ext u x y
  have iff2 : (fun i => visible p Q m (output p Q m) i x) =
      (fun i => visible p Q m (output p Q m) i y) ↔ x.2 = y.2 := by
    simp only [visible, decode_output, funext_iff, Nat.cast_inj, (ZMod.val_injective _).eq_iff]
  simp only [View.withFinal, View.rel_sup, View.rel_withLows, rel_diag,
    IsEmpty.forall_iff, and_true, View.rel_copy, iff2, Finset.mem_insert, or_imp]
  tauto

private lemma price_diag {k : Type} [Field k] (G : ColdPrice k) :
    G.center (diag p Q m n a b) =
      (Cell.hull a).width * (n * (m * log Q.q)) +
        (Cell.hull b).width * (n * (p.bits * log 2)) := by
  rw [diag, G.center_prod, G.center_copies, G.center_copies, Cell.width_hull,
    Cell.width_hull, log_card_vec, log_card_vec]
  norm_num

private lemma price_read {k : Type} [Field k] (G : ColdPrice k) [FiniteRead] (f : Profile) :
    G.readCost (diag p Q m n a b) (residue Q m (output p Q m)) f =
      n * (m * log Q.q) * ((f ⊔ Profile.span a).mass - (Profile.span a).mass) := by
  have e : residue (n := n) Q m (output p Q m) = id ∘ Prod.fst :=
    funext fun _ => funext fun _ => red_output ..
  rw [e, diag, G.readCost_prod_fst, G.readCost_diag, log_card_vec]
end label
variable {Q} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {D n : ℕ} {r : ReadFrame}

theorem start [FiniteRead] (fit : Ready p Q D s) (hr : r.Good) :
    WordReach p Q s H J D r n s.m := by
  refine ⟨Label p Q s.m n, inferInstance, inferInstance, Empty, inferInstance,
    diag p Q s.m n r.anchors r.anchors, emptyLows p Q s.m n, output p Q s.m, output p Q s.m, {
      rich := fun v => ⟨(0,v), fun i => decode_output ..⟩
      low := ?_
      has i u hu := fun x y h => congrArg _ (Prod.ext (((rel_diag ..).mp h).1 hu)
                                                   (((rel_diag ..).mp h).2 hu))
      output := output_width p Q s.m
      width i e := (output_width p Q s.m i e).mono fit.initial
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
/-- We're on schedule if we receive the due amount and pay the birth loss. -/
private lemma on_schedule (r : ReadFrame) (Q : DigitPrime K) (D : ℕ) {s : Scale Q.q sa} (d : Digit s) :
    wordQuota p r Q s D (d.j + 1) + D / d.R ≤ wordQuota p r Q s D d.j + due Q D d := by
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

lemma WordReach.step [ReadKnowledge]
    [Finite F] [Nonempty F] {W : View Plane F}
    {κ : Type} [Fintype κ] {b : κ → Low Q F} {o z : Fin n → F → 𝓞 K}
    (reach : WordReach p Q s H J D r n d.j)
    (fit : Ready p Q D s) (hr : r.Good)
    (digit : FullDigit Q H J D d r.F W b o z) :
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
    have hrw := read_step hr digit.standalone digit.peel (V.withFinal a (visible p Q s.m y)) w
    linear_combination prog.price + digit.birth + hrw + (n : ℝ) * on_schedule p r Q D d

end

#print axioms start
#print axioms WordReach.step
end OrbArithmetic.Thin
