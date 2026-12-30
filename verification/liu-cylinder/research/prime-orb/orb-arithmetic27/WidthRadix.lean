import OrbFixedSource

/-! ## Separate the number of digits from the number of binary positions

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Radix
open OrbArithmetic.Thin
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

variable (p : Plan) (slots : ℕ)
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

def limit (slots : ℕ) (Q : DigitPrime K) (m : ℕ) :=
  ((m:ℝ) + slots) * Q.c + Q.C

lemma limit_eq (Q : DigitPrime K) (m : ℕ) :
    limit slots Q m = m * Q.c + overhead Q slots := by
  simp only [limit, overhead, add_mul, add_assoc]

def decode (Q : DigitPrime K) (m : ℕ) (x : 𝓞 K) : Word p :=
  ((Q.red (m + slots) x).val / Q.q ^ m : ℕ)

def codes (Q : DigitPrime K) (m : ℕ) {n : ℕ} {E : Type}
    (y : Fin n → E → 𝓞 K) (i : Fin n) (e : E) : 𝓞 K :=
  ((decode p slots Q m (y i e)).val : 𝓞 K)

def complete (Q : DigitPrime K) (m : ℕ) {n : ℕ} {E : Type}
    (y : Fin n → E → 𝓞 K) : Prop :=
  ∀ v : Fin n → Word p, ∃ e, ∀ i, decode p slots Q m (y i e) = v i

lemma agrees (Q : DigitPrime K) (m : ℕ) :
    decode p p.bits Q m = word p Q m := rfl

section
variable {Q : DigitPrime K}
structure Progress (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (j : ℕ)
    {E : Type} [Finite E] (V : View Plane E) {ι : Type} [Fintype ι] (lows : ι → Low Q E)
    {n : ℕ} (y w : Fin n → E → 𝓞 K) : Prop where
  rich : complete p slots Q s.m y
  low : LowOK V n lows
    ((j : ℝ) * ((s.m : ℝ) * (s.b : ℝ) ^ 10))
    ((j : ℝ) * (s.m : ℝ) ^ D)
  has (i) (u) (hu : u ∈ r.anchors) : V.Has u (y i)
  output (i e) : WidthLE (y i e) (limit slots Q s.m)
  width (i e) : WidthLE (w i e) (widthAt p Q s j)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hP : P ∈ aperturePlus) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (w i - y i)) (Momentum.of P)
  price :
    n * wordQuota p r Q s D j ≤
      J.center (V.withFinal lows (codes p slots Q s.m y)) - H.center V - charge lows +
      J.readCost (V.withFinal lows (codes p slots Q s.m y)) (residue Q j w) r.F

variable (Q)

/-- Progress to depth `j`, at fixed lane count. -/
def Reach (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (n j : ℕ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E)
    (y w : Fin n → E → 𝓞 K), Progress p slots s H J D r j V lows y w
end

open private Label diag emptyLows rel_diag price_diag from OrbThinWord

section
variable (Q : DigitPrime K) (m : ℕ) {n : ℕ}

private def embedWord (v : Word p) : ZMod (Q.q ^ slots) := (v.val : ℕ)

private lemma embed_val (cap : 2^p.bits ≤ Q.q^slots) (v : Word p) : (embedWord p slots Q v).val = v.val := by
  have h : v.val < Q.q ^ slots :=
    v.val_lt.trans_le cap
  rw [embedWord, ZMod.val_natCast, Nat.mod_eq_of_lt h]

private def output (i : Fin n) (t : Label p Q m n) : 𝓞 K :=
  AxisRadix.join Q (t.1 i) (embedWord p slots Q (t.2 i))

private lemma red_output (t : Label p Q m n) (i : Fin n) :
    Q.red m (output p slots Q m i t) = t.1 i := AxisRadix.prefix_read Q _ _

private lemma decode_output (cap : 2^p.bits ≤ Q.q^slots) (t : Label p Q m n) (i : Fin n) :
    decode p slots Q m (output p slots Q m i t) = t.2 i := by
  unfold output decode
  rw [AxisRadix.packed_read, embed_val _ _ _ cap, Nat.add_mul_div_left _ _ (pow_pos Q.q_pos _),
      Nat.div_eq_of_lt (t.1 i).val_lt, zero_add, ZMod.natCast_zmod_val]


private lemma output_width (i : Fin n) (t : Label p Q m n) :
    WidthLE (output p slots Q m i t) (limit slots Q m) :=
  AxisRadix.width Q (t.1 i) (embedWord p slots Q (t.2 i))

variable (n) (a b : Finset Plane)

private lemma final_diag (cap : 2^p.bits ≤ Q.q^slots) :
    (diag p Q m n a a).withFinal (emptyLows p Q m n) (codes p slots Q m (output p slots Q m)) =
      diag p Q m n a (insert finalSite a) := by
  ext u x y
  have iff2 : (fun i => codes p slots Q m (output p slots Q m) i x) =
      (fun i => codes p slots Q m (output p slots Q m) i y) ↔ x.2 = y.2 := by
    simp only [codes, decode_output _ _ _ _ cap, funext_iff, Nat.cast_inj, (ZMod.val_injective _).eq_iff]
  simp only [View.withFinal, View.rel_sup, View.rel_withLows, rel_diag,
    IsEmpty.forall_iff, and_true, View.rel_copy, iff2, Finset.mem_insert, or_imp]
  tauto

private lemma price_read {k : Type} [Field k] (G : ColdPrice k) [FiniteRead] (f : Profile) :
    G.readCost (diag p Q m n a b) (residue Q m (output p slots Q m)) f =
      n * (m * log Q.q) * ((f ⊔ Profile.span a).mass - (Profile.span a).mass) := by
  have e : residue (n := n) Q m (output p slots Q m) = id ∘ Prod.fst :=
    funext fun _ => funext fun _ => red_output ..
  rw [e, diag, G.readCost_prod_fst, G.readCost_diag, log_card_vec]

end

variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {D : ℕ} {r : ReadFrame}

theorem start {n : ℕ} [FiniteRead] (cap : 2^p.bits ≤ Q.q^slots)
    (fit : limit slots Q s.m ≤ widthAt p Q s s.m) (hr : r.Good) :
    Reach p slots Q s H J D r n s.m := by
  refine ⟨Label p Q s.m n, inferInstance, inferInstance, Empty, inferInstance,
    diag p Q s.m n r.anchors r.anchors, emptyLows p Q s.m n, output p slots Q s.m, output p slots Q s.m, {
      rich := fun v => ⟨(0,v), fun i => decode_output p slots Q _ cap _ _⟩
      low := ?_
      has i u hu := fun x y h => congrArg _ (Prod.ext (((rel_diag ..).mp h).1 hu)
                                                   (((rel_diag ..).mp h).2 hu))
      output := output_width p slots Q s.m
      width i e := (output_width p slots Q s.m i e).mono fit
      tag _ _ _ _ _ _ := by simp
      price := ?_
    }⟩
  · constructor
    · exact fun i => i.elim
    · rw [Fintype.sum_empty]; positivity
    · rw [Fintype.card_empty, Nat.cast_zero]; positivity
    all_goals exact fun i => i.elim
  rw [final_diag _ _ _ _ _ _ cap, price_diag, price_diag, price_read, charge, Fintype.sum_empty, sub_zero]
  have block := hr.integral
  have hull : Cell.hull (insert finalSite r.anchors) =
      Cell.hull r.anchors ⊔ Cell.seg finalSite := by
    exact eq_of_forall_ge_iff fun _ => by simp only [Cell.hull_le, sup_le_iff,
      Cell.seg_le, Finset.forall_mem_insert, and_comm]
  rw [hull]
  unfold wordQuota rate ReadFrame.cell
  have := log_q_pos Q
  have lt : 0 < log 2 := log_pos (by norm_num)
  have loss := mul_nonneg (credit_nonneg s.m_le_N) (penalty_nonneg Q D)
  linear_combination (n : ℝ) * s.m * log Q.q * block +
    (n : ℝ) * loss

#print axioms agrees
#print axioms start
end OrbArithmetic.Radix
