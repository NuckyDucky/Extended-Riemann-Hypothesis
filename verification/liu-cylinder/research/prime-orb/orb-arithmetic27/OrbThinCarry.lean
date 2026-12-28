import OrbThinWord
/-!
## Carry and price with separate width and low allowances

Adapted from the local AxisLedger and OrbPrior, with the original
DigitSum credit and tag induction of OpenAI math,
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Thin
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)
open OrbArithmetic.Windows (tail tail_large)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
attribute [local instance] readKnowledge
variable (U : Plan)

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

section
variable {Q : DigitPrime K} {s : Scale Q.q sa} {E : Type} {n : ℕ}
abbrev Box (Q : DigitPrime K) := WidthBox K (U.slack + carryOverhead Q)
variable {w : Fin n → E → 𝓞 K}
def Decomposition (c : Extended Q s w → Fin n → Box U Q) : Prop :=
  ∀ i, w i ∘ Shares.base =
    (∑ j : Fin 3, liftPart i j) + fun z => Q.β s.N * (c z i).val

/-- A carry fits in the box and completes the residue read
into an integer decomposition. -/
theorem exists_carry (hw : ∀ i t, WidthLE (w i t) (widthAt U Q s s.N)) :
    ∃ c : Extended Q s w → Fin n → Box U Q, Decomposition U c := by
  suffices hc : ∀ (z : Extended Q s w) (i), ∃ b : Box U Q,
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
  have ht : WidthLE (Q.div s.N x) (U.slack + carryOverhead Q) := by
    refine AxisRadix.close_bound Q s.N U.nonneg ?_ hu
    have bound := hw i z.base
    rw [widthAt, credit_end] at bound
    simpa using bound
  refine ⟨⟨Q.div s.N x, ht⟩, ?_⟩
  change _ = _ + Q.β s.N * Q.div s.N x
  rw [Q.mul_div hd]
  exact (add_sub_cancel ..).symm
end


/-- Cost per lane of sending the carry alphabet on the unit axis. -/
def fee (Q : DigitPrime K) : ℝ :=
  log (Nat.card (WidthBox K (U.slack + carryOverhead Q)))

/-- A terminal block has only the final low and output budgets, and
a single joint price comparison on the same residue read. -/
structure Block (Q : DigitPrime K) (s : Scale Q.q sa)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (C : ℕ) (R : ℝ)
    (f : Fin 3 → Finset Plane) {E : Type} [Finite E] (V : View Plane E)
    {ι : Type} [Fintype ι] (a : ι → Low Q E) {n : ℕ} (y w : Fin n → E → 𝓞 K) : Prop where
  rich : allWords U Q s.m y
  low : LowOK V n a ((s.m : ℝ)^2 * (s.b : ℝ)^50) ((s.m : ℝ)^C)
  output (i e) : WidthLE (y i e) (s.m * Q.c + C * √(log s.m))
  narrow (i e) : WidthLE (y i e) (outWidth U Q s.m)
  width (i e) : WidthLE (w i e) (widthAt U Q s s.N)
  route {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V a) (i : Fin n) (P : Momentum) (hs : P.s = 1) :
    (∃ u, V.Has u (y i) ∧ ((3 / 4 : ℝ) : EReal) < P.coord u) ∨
    (A.Pass s.m (t.eval (w i - y i)) P ∧
      ∀ j, ∃ u ∈ f j, ((3 / 4 : ℝ) : EReal) < P.coord u)
  price :
    n * (R + fee U Q) ≤ J.center ((V.withFinal a (visible U Q s.m y)).read (residue Q s.N w) f) -
      H.center (V.read (residue Q s.N w) f) - charge a

def err (Q : DigitPrime K) (D : ℕ) : ℝ :=
  2 * penalty Q D + log Q.q +
    Module.finrank ℚ K * (U.slack + carryOverhead Q + log 3)

def floorPrice (Q : DigitPrime K) (D : ℕ) (r : ReadFrame) : ℝ :=
  rate r * U.bits * log 2 - err U Q D

variable {Q : DigitPrime K} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {C n : ℕ} {R : ℝ} {f : Fin 3 → Finset Plane}

section
variable {E ι : Type} {y w : Fin n → E → 𝓞 K}
variable [Finite E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}

private def carryView (V : View Plane E) (f : Fin 3 → Finset Plane)
    (c : Extended Q s w → Fin n → Box U Q) : View Plane (Extended Q s w) :=
  V.read (residue Q s.N w) f ⊔ View.copy axis c

private theorem admissible (b : Block U Q s H J C R f V a y w)
    {c : Extended Q s w → Fin n → Box U Q} (hc : Decomposition U c) :
    Admissible Q s C (carryView U V f c) (fun i => (a i).comap Shares.base)
      (fun i => y i ∘ Shares.base) := by
  have hclose : V.comap Shares.base ≤ (carryView U V f c).center :=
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
theorem Block.realize [Nonempty E] [NeZero n] (b : Block U Q s H J C R f V a y w)
    {r : ReadFrame} (hx : ∀ i u, u ∈ r.anchors → V.Has u (y i)) :
    ∃ W : View Plane (Shares (Fin 3) (residue Q s.N w)),
      Admissible Q s C W (fun i => (a i).comap Shares.base)
        (fun i => y i ∘ Shares.base) ∧
      (∀ i (z : Extended Q s w), WidthLE (y i z.base) (outWidth U Q s.m)) ∧
      allWords U Q s.m (E := Shares (Fin 3) (residue Q s.N w)) (fun i => y i ∘ Shares.base) ∧
      (∀ i u, u ∈ r.anchors → W.center.Has u (y i ∘ Shares.base)) ∧
      R ≤ gain H J W (fun i => (a i).comap Shares.base)
        (visible U Q s.m (fun i => y i ∘ Shares.base)) := by
  obtain ⟨c,hc⟩ := exists_carry U b.width
  refine ⟨carryView U V f c, admissible U b hc, fun i z => b.narrow i z.base, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨e,he⟩ := b.rich v
    obtain ⟨z,hz⟩ := Shares.base_surjective (ι := Fin 3) (x := residue Q s.N w) e
    exact ⟨z, fun i => by simpa [Function.comp_apply, hz] using he i⟩
  · intro i u hu
    have hclose : V.comap Shares.base ≤ (carryView U V f c).center :=
      (V.comap_le_read _ _).trans (le_sup_left.trans le_sup_left)
    exact fun _ _ h => hx i u hu (hclose h)
  have hH := (H.center_sup_le (V.read (residue Q s.N w) f) _).trans
    (add_le_add le_rfl (H.center_copy_le axis c))
  rw [OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.width_pair, dist_zero_left, norm_axis, one_mul,
    log_card_fin_fun] at hH
  have hJ :
      J.center ((V.withFinal a (visible U Q s.m y)).read (residue Q s.N w) f) ≤
        J.center ((carryView U V f c).withFinal (fun i => (a i).comap Shares.base)
          (visible U Q s.m (fun i => y i ∘ Shares.base))) := by
    apply J.center_mono
    rintro _ _ _ ⟨⟨⟨⟨hV, hshare⟩, _⟩, hl⟩, hy⟩
    exact ⟨⟨⟨hV, hl⟩, hy⟩, hshare⟩
  have hp := b.price
  change n * (R + log (Nat.card (Box U Q))) ≤ _ at hp
  rw [gain, le_div_iff₀ (by exact_mod_cast NeZero.pos n), charge_comap]
  unfold carryView at hJ ⊢
  linear_combination hH + hJ + hp

end


/-- One way to verify the contextual comparison is to overestimate H's
read using the entire profile. The shared baseline then cancels. -/
theorem of_progress {D : ℕ} {r : ReadFrame} {E ι : Type}
    [Finite E] [Nonempty E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}
    {y w : Fin n → E → 𝓞 K}
    (p : WordProgress U s H J D r s.N V a y w) (hr : r.Good) (hC : D + 3 ≤ C)
    (hy : outWidth U Q s.m ≤ s.m * Q.c + C * √(log s.m))
    (hm : R + fee U Q + s.N * log Q.q * r.F.mass ≤ wordQuota U r Q s D s.N) :
    Block U Q s H J C R r.shares V a y w := by
  refine ⟨p.rich,p.low.mono ?_ ?_, fun i e => (p.output i e).mono hy, p.output, p.width, ?_, ?_⟩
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

#print axioms exists_carry
#print axioms Block.realize
#print axioms of_progress
end OrbArithmetic.Thin
