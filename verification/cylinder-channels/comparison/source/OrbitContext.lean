/-
OpenAI math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. The carry, projected tag calculation and center comparisons
adapt DigitSum/Carry.lean. The optional circuit supplier uses the induction
of DigitSum/UnboundedGain.lean and the finite estimates of CylinderFloor.
-/
import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Diagonal
import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Successor
import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Carry
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FreeCost
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess
import OrbitOptimal
import OrbitFits
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Pulse
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Theorem

/-!
# One contextual block suffices

Only a single comparison of two actual read views is required at each
selected scale. The share sites can be arbitrary. The choice between
anchors and the accumulator can depend on the test and the lane.
The two prices are fixed before choosing the size bound.
-/
namespace FieldTarget.OrbitContext
open Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open private carryOverhead carryWidth_nonneg Box Extended exists_carry Decomposition liftPart from
  OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Carry

noncomputable section
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/-- Cost per lane of sending the carry alphabet on the unit axis. -/
def fee (Q : DigitPrime K) (s : Scale Q.q sa) : ℝ :=
  log (Nat.card (WidthBox K (slack s.m + (2 + 2 * Q.C + log 3 + log 2))))

/-- A terminal block has only the final low and output budgets, and
a single joint price comparison on the same residue read. -/
structure Block (Q : DigitPrime K) (s : Scale Q.q sa)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (C : ℕ) (R : ℝ)
    (f : Fin 3 → Finset Plane) {E : Type} [Finite E] (V : View Plane E)
    {ι : Type} [Fintype ι] (a : ι → Low Q E) {n : ℕ} (y w : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n a ((s.m : ℝ)^2 * (s.b : ℝ)^50) ((s.m : ℝ)^C)
  output (i e) : WidthLE (y i e) (s.m * Q.c + C * √(log s.m))
  width (i e) : WidthLE (w i e) (accWidth Q s s.N)
  route {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V a) (i : Fin n) (P : Momentum) (hs : P.s = 1) :
    (∃ u, V.Has u (y i) ∧ ((3 / 4 : ℝ) : EReal) < P.coord u) ∨
    (A.Pass s.m (t.eval (w i - y i)) P ∧
      ∀ j, ∃ u ∈ f j, ((3 / 4 : ℝ) : EReal) < P.coord u)
  price :
    n * (R + fee Q s) ≤ J.center ((V.withFinal a y).read (residue Q s.N w) f) -
      H.center (V.read (residue Q s.N w) f) - charge a

/-- One positive lane count and one placement suffice. No common rate
of divergence or intermediate precision estimates are imposed. -/
def Supply (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ R : ℝ, ∀ᶠ s in Scale.large Q.q sa,
    ∃ (f : Fin 3 → Finset Plane) (E : Type) (_ : Finite E) (_ : Nonempty E)
      (ι : Type) (_ : Fintype ι) (n : ℕ) (_ : NeZero n)
      (V : View Plane E) (a : ι → Low Q E) (y w : Fin n → E → 𝓞 K),
      Block Q s H J C R f V a y w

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
theorem Block.realize [Nonempty E] [NeZero n] (b : Block Q s H J C R f V a y w) :
    ∃ W : View Plane (Shares (Fin 3) (residue Q s.N w)),
      Admissible Q s C W (fun i => (a i).comap Shares.base)
        (fun i => y i ∘ Shares.base) ∧
      R ≤ gain H J W (fun i => (a i).comap Shares.base) (fun i => y i ∘ Shares.base) := by
  obtain ⟨c,hc⟩ := exists_carry b.width
  refine ⟨carryView V f c, admissible b hc, ?_⟩
  have hH := (H.center_sup_le (V.read (residue Q s.N w) f) _).trans
    (add_le_add le_rfl (H.center_copy_le axis c))
  rw [OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.width_pair, dist_zero_left, norm_axis, one_mul,
    log_card_fin_fun] at hH
  have hJ :
      J.center ((V.withFinal a y).read (residue Q s.N w) f) ≤
        J.center ((carryView V f c).withFinal (fun i => (a i).comap Shares.base)
          (fun i => y i ∘ Shares.base)) := by
    apply J.center_mono
    rintro _ _ _ ⟨⟨⟨⟨hV, hshare⟩, _⟩, hl⟩, hy⟩
    exact ⟨⟨⟨hV, hl⟩, hy⟩, hshare⟩
  have hp := b.price
  change n * (R + log (Nat.card (Box Q s))) ≤ _ at hp
  rw [gain, le_div_iff₀ (by exact_mod_cast NeZero.pos n), charge_comap]
  unfold carryView at hJ ⊢
  linear_combination hH + hJ + hp

end

theorem sufficient (h : Supply Q sa H J) : UnboundedGain Q sa H J := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun R => ?_⟩
  filter_upwards [h R] with s hs
  obtain ⟨f,E,_,_,ι,_,n,_,V,a,y,w,b⟩ := hs
  obtain ⟨W,hadm,hgain⟩ := b.realize
  exact ⟨_, inferInstance, inferInstance, ι, inferInstance, n, inferInstance, W, _, _, hadm, hgain⟩

theorem «exclude» (h : Supply Q sa H J) (cap : Bounded Q sa H J) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨C,lower⟩ := sufficient h
  obtain ⟨R,upper⟩ := cap C
  filter_upwards [lower (R+1), upper] with s hs hu
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ha,hg⟩ := hs
  intro g he
  exact (lt_add_one R).not_ge (hg.trans (hu g he ha))

/-! ## Supplying the block from individual digit circuits -/

attribute [local instance] readKnowledge

private theorem finite_width (Q : DigitPrime K) {c : ℝ} (h : Q.c < c) :
    ∀ᶠ m : ℕ in atTop, outputWidth Q m ≤ m * Q.c + c * √(log m) := by
  filter_upwards [OrbitSurplus.width Q.c_pos.le h (2 * Q.C + log 2)] with m hm
  simp only [outputWidth, extra, add_mul, add_assoc]
  exact add_le_add_right hm _

private theorem margin (Q : DigitPrime K) (D : ℕ) (R : ℝ) :
    ∀ᶠ s in Scale.large Q.q sa, ∃ r : ReadFrame, r.Good ∧
      R + fee Q s + s.N * log Q.q * r.F.mass ≤ quota Q s D s.N := by
  have hq := log_q_pos Q
  have hv : 0 < apertureMass * log Q.q / 100 := by
    have := apertureMass_pos
    positivity
  have hres : ∀ᶠ m : ℕ in atTop,
      R + 2 * penalty Q D + log Q.q + Module.finrank ℚ K * (carryOverhead Q + log 3) +
        Module.finrank ℚ K * slack m ≤ apertureMass * log Q.q / 100 * extra m :=
    OrbitSurplus.reserve _ _ hv
  filter_upwards [Scale.tendsto_m.eventually hres] with s hs
  have hN : (0 : ℝ) < s.N := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  obtain ⟨r,hr,h⟩ := ReadFrame.exists_good (one_div_pos.mpr hN)
  refine ⟨r,hr,?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ hN] at h
  have hc : fee Q s ≤ Module.finrank ℚ K * (slack s.m + carryOverhead Q + log 3) :=
    log_card_widthBox_le K (carryWidth_nonneg _ _)
  rw [quota, credit_end]
  linear_combination hs + log Q.q * h + hc

/-- One way to verify the contextual comparison is to overestimate H's
read using the entire profile. The shared baseline then cancels. -/
theorem of_progress {D : ℕ} {r : ReadFrame} {E ι : Type}
    [Finite E] [Nonempty E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}
    {y w : Fin n → E → 𝓞 K}
    (p : Progress s H J D r s.N V a y w) (hr : r.Good) (hC : D + 3 ≤ C)
    (hy : outputWidth Q s.m ≤ s.m * Q.c + C * √(log s.m))
    (hm : R + fee Q s + s.N * log Q.q * r.F.mass ≤ quota Q s D s.N) :
    Block Q s H J C R r.shares V a y w := by
  refine ⟨p.low.mono ?_ ?_, fun i e => (p.output i e).mono hy, p.width, ?_, ?_⟩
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
  refine ⟨C, fun R => ?_⟩
  filter_upwards [hd, OrbitFits.eventually_fits Q D, margin Q D R,
    Scale.tendsto_m.eventually (finite_width Q hC.1)] with s hs fit hw hy
  obtain ⟨r,hr,hm⟩ := hw
  obtain ⟨n,hn,hdigits⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.mpr fun d => hs d _ hr.aperture_profile)).exists
  let : NeZero n := ⟨hn.ne'⟩
  have full : ∀ j, s.m ≤ j → j ≤ s.N → Attainable Q s H J D r n j := by
    intro j hlo
    induction j, hlo using Nat.le_induction with
    | base => exact fun _ => attainable_initial fit hr
    | succ j hlo ih =>
      intro hj
      obtain ⟨_,_,_,_,_,_,_,_,_,digit⟩ := hdigits ⟨j,hlo,hj⟩
      exact (ih (Nat.le_of_lt hj)).step fit hr digit
  obtain ⟨E,_,_,ι,_,V,a,y,w,p⟩ := full _ s.m_le_N le_rfl
  exact ⟨r.shares,E,inferInstance,inferInstance,ι,inferInstance,n,inferInstance,V,a,y,w,
    of_progress p hr (by exact_mod_cast hC.2.le) hy hm⟩

theorem supply (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Supply Q sa H J :=
  from_circuits (OrbitOptimal.digit Fan.splitting Resonance.pulse Q hq sa H J)

end
end FieldTarget.OrbitContext

#print axioms FieldTarget.OrbitContext.fee
#print axioms FieldTarget.OrbitContext.Block
#print axioms FieldTarget.OrbitContext.Supply
#print axioms FieldTarget.OrbitContext.Bounded
#print axioms FieldTarget.OrbitContext.Block.realize
#print axioms FieldTarget.OrbitContext.sufficient
#print axioms FieldTarget.OrbitContext.exclude
#print axioms FieldTarget.OrbitContext.of_progress
#print axioms FieldTarget.OrbitContext.from_circuits
#print axioms FieldTarget.OrbitContext.supply
