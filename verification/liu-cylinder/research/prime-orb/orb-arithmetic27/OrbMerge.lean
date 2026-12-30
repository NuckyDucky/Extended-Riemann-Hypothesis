import OrbPrecision

/-!
## The corrected observation fits its own width

Adapted from Clock/Upgrade/Merge and Finish, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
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

open Clock Clock.Upgrade OAI.NumberTheory.Transcendence.Tensor
open private pass_scramble knows_scramble from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Merge
open private Batch.can Batch.reads from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish
variable {C n : ℕ} {F : Profile} {E : Type} {V : View Plane E}

def corrected (Q : DigitPrime K) (j : ℕ) (w : ℝ) : ℝ :=
  (j:ℝ)*Q.c + Q.C + w + log 2

theorem combine [Finite E] {ι : Type} [Fintype ι] {lows : ι → Low Q E}
    {o : Sig n E (𝓞 K)}
    (sz : Size Q s C)
    (d : Digit s) (pr : Prec d) {w : ℝ} (hw : 0 ≤ w)
    (hF : ApertureProfile F)
    (height : ∀ i e, WidthLE (o i e) w)
    (bank : SeedBank K n E)
    (valid : bank.Valid Q.q s.m C V o)
    (corr : bank.W → Sig n E (𝓞 K))
    (hc : ∀ a j, Correct Q d sz.B V lows (bank.w a j) (corr a j))
    (low : LowOK V n lows ((s.m : ℝ) * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ (D C)))
    (birth : H.center V + charge lows ≤
      J.center (V.withLows lows) + n * ((D C : ℝ) * pr.τ^2))
    (sat : Sat Q J (D C) pr.τ F (V.withLows lows) o) :
    ∃ z, Flex Q H J (D C) d pr (corrected Q d.j w) F V lows o z := by
  let total (i : Fin n) := ∑ a, scramble (bank.perm a) (corr a) i
  let z (i : Fin n) := Q.β d.j • o i - total i
  refine ⟨z, low, ?_, ?_, birth, ?_, sat⟩
  · intro i e
    have wt : WidthLE (total i e) (d.j * Q.c) := by
      rw [← sub_add_cancel (d.j * Q.c) (sz.B : ℝ)]
      simp only [total, Finset.sum_apply]
      refine WidthLE.sum_of_card (fun a _ => (hc a _).width _) ?_
      rw [Finset.card_univ]
      refine le_trans ?_ sz.poly_le
      exact_mod_cast valid.card_W
    refine (((Q.width_β d.j).mul (height i e)).sub wt).mono ?_
    rw [max_eq_left (by linarith only [hw,Q.C_pos])]
    unfold corrected
    linarith
  · intro k _ A t ht i P _ hs
    have hz : z i = ∑ a, scramble (bank.perm a) (Q.β d.j • bank.w a - corr a) i := by
      dsimp only [z, total]
      rw [valid.eq, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
      rfl
    rw [hz, map_sum]
    exact A.pass_sum fun a _ =>
      pass_scramble ht.available (valid.perm_pos a) (valid.perm_neg a) _
        (fun j => (hc a j).tag t ht) i (by rw [Momentum.of_s, hs, EReal.coe_one])
  · intro i
    have perm (a : bank.W) :
        (V.withLows lows).Knows Q.q (Q.red s.N ∘ scramble (bank.perm a) (corr a) i)
          (fun P => max (P 0) 0) :=
      knows_scramble
        ((valid.perm_pos a).mono (View.center_mono (V.le_withLows lows)))
        (fun j => (hc a j).peel) i
    have known := View.Knows.sum (s := Finset.univ) (fun a _ => perm a)
    refine (known.neg.weaken hF.le).congr fun e => ?_
    simp only [z, total, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel_left,
      Pi.neg_apply, Finset.sum_apply, Function.comp_apply, map_neg, map_sum]

def Obtainable (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (pr : Prec d) (w : ℝ) (F : Profile) (n : ℕ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
    (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
    Flex Q H J C d pr w F V lows o z

lemma clock_budget (C : ℕ) (d : Digit s) (pr : Prec d) (n : ℕ) :
    n * (1 / d.R) + n * (C * pr.τ^2) ≤ n * (D C * pr.τ^2) := by
  rw [← mul_add,one_div]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  apply (add_le_add pr.fine le_rfl).trans
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast show 1+C ≤ D C by unfold D; omega)
    (sq_nonneg _)

variable (b : Batch Q s C n)
lemma clock_birth
    (d : Digit s) (pr : Prec d)
    (birth₀ : H.center b.base.view ≤ J.center b.base.view + n * (C * pr.τ^2))
    {T : State} {f : Hom b.start T} (hf : Born f (n * (1 / d.R))) :
    H.center T.view + charge (b.lows f) ≤
      J.center (T.view.withLows (b.lows f)) + n * (D C * pr.τ^2) := by
  have start : H.center b.start.view + charge (b.lows f) ≤
      J.center (b.start.view.withLows b.bits.low) + n * (C * pr.τ^2) := by
    change H.center (b.base.view.prod b.bits.fresh) + charge b.bits.low ≤ _
    rw [b.bits.withLows_eq, H.center_prod, J.center_prod, b.bits.price H J]
    linarith only [birth₀]
  obtain ⟨c, hc⟩ := hf.nominal
  have more :
      c ≤ J.center (T.view.withLows (b.lows f)) -
        J.center (b.start.view.withLows b.bits.low) :=
    (hc.interval_more (Batch.reads b) J).1
  linarith only [start, more, (hc.interval H).2, clock_budget C d pr n]
lemma upgrade [FiniteRead] (jobs : JobConclusion K b.p)
    (d : Digit s) (hd : ¬ d.low) (pr : Prec d) {w : ℝ} (hw : 0 ≤ w) (hF : ApertureProfile F)
    (height : ∀ i e, WidthLE (b.o i e) w)
    (birth₀ : H.center b.base.view ≤ J.center b.base.view + n * (C * pr.τ^2))
    (sat₀ : Sat Q J C pr.τ F b.base.view b.o) :
    Obtainable Q H J (D C) d pr (corrected Q d.j w) F n := by
  obtain ⟨T, f, hf, x, hx⟩ := Batch.can b jobs d hd
  refine ⟨T.E, inferInstance, inferInstance, _, inferInstance, T.view, b.lows f,
    fun i => b.o i ∘ b.back f, ?_⟩
  have base_le : b.base.center.comap (b.back f) ≤ T.center :=
    fun _ _ _ h => ⟨b.base_le f h, fun hs => congrArg (b.back f) (h.2 hs)⟩
  refine combine b.sz d pr hw hF (fun i e => height i _) _
    (b.valid.pull base_le)
    (fun a j e => x e a j)
    (hx T (.id T))
    (b.bits.lowOK.pull (f := f) (fun _ _ _ h => (f.map h).1))
    (clock_birth b d pr birth₀ hf) ?_
  -- Standalone saturation: pass to product and then pull across the job constructions.
  -- The estimate via birth error still works in presence of the low residue copies.
  have sat : Sat Q J C pr.τ F (b.start.view.withLows b.bits.low)
      (fun i => b.o i ∘ Prod.fst) := by
    rw [b.bits.withLows_eq]
    exact le_trans sat₀ (J.readCost_prod_fst b.base.view b.bits.freshPlus _ _).ge
  have := Sat.pull (f := f.more (Batch.reads b)) (hf.more (Batch.reads b)) sat (clock_budget C d pr n)
  exact this

#print axioms combine
#print axioms clock_birth
#print axioms upgrade
end OrbArithmetic.Thin
