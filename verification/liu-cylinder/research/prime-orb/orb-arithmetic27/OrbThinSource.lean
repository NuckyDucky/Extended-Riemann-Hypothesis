import OrbThinObservation

/-! ## How many short signs pay for the last carry?

The low allowance I+3 is fixed. The extra width is proportional to
the chosen tail, and one signed cylinder retains enough of its gain.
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
variable (U : Plan)

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

attribute [local instance] readKnowledge
variable {Q : DigitPrime K} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {D I : ℕ}

/-- D controls the carry. I is the constant for low bookkeeping and price. -/
def Achieves (Q : DigitPrime K) (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D I : ℕ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ᶠ s in Scale.large Q.q sa,
    ∀ r : ReadFrame, r.Good → ∃ (n : ℕ) (_ : NeZero n),
      WordReach (design D R s.m) Q s H J I r n s.N

theorem via_circuits (h : HasDigitCircuits Q sa H J) : ∃ D, Achieves Q sa H J D D := by
  obtain ⟨D,hd⟩ := h
  refine ⟨D,fun R hR => ?_⟩
  filter_upwards [hd,eventually_ready Q D hR] with s hs fit r hr
  obtain ⟨n,hn,hdigits⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.mpr fun d => hs d _ hr.aperture_profile)).exists
  let : NeZero n := ⟨hn.ne'⟩
  let p := design D R s.m
  have full : ∀ j, s.m ≤ j → j ≤ s.N → WordReach p Q s H J D r n j := by
    intro j hlo
    induction j, hlo using Nat.le_induction with
    | base => exact fun _ => start p fit hr
    | succ j hlo ih =>
      intro hj
      obtain ⟨_,_,_,_,_,_,_,_,_,digit⟩ := hdigits ⟨j,hlo,hj⟩
      exact WordReach.step p (ih (Nat.le_of_lt hj)) fit hr digit
  exact ⟨n,inferInstance,full _ s.m_le_N le_rfl⟩

lemma placement (Q : DigitPrime K) (I : ℕ) (s : Scale Q.q sa) :
    ∃ r : ReadFrame, r.Good ∧
    floorPrice U Q I r + fee U Q + s.N * log Q.q * r.F.mass ≤ wordQuota U r Q s I s.N := by
  have hq := log_q_pos Q
  have hN : (0:ℝ) < s.N := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  obtain ⟨r,hr,h⟩ := ReadFrame.exists_good (one_div_pos.mpr hN)
  refine ⟨r,hr,?_⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ hN] at h
  have hc : fee U Q ≤ Module.finrank ℚ K * (U.slack + carryOverhead Q + log 3) :=
    log_card_widthBox_le K (add_nonneg U.nonneg (AxisRadix.allowance_nonneg Q _))
  rw [wordQuota,credit_end]
  unfold floorPrice err
  linear_combination log Q.q * h + hc

/-- The joint observation can have any chosen block coding of the stated size. -/
theorem reserve_signed (Q : DigitPrime K) (D I : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ B : ℝ, ∀ᶠ m : ℕ in atTop,
      ∀ r : ReadFrame, r.Good →
      B ≤ rate r * (54 * ↑((design D R m).bits / 81 : ℕ)) * log 2 - err (design D R m) Q I := by
  let v := apertureMass * log 2 / 200
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have hv : 0 < v := by unfold v; have := apertureMass_pos; positivity
  let d : ℝ := Module.finrank ℚ K
  let R := (d+1)/v
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hR : 0 < R := by unfold R; positivity
  have eq : v*R = d+1 := mul_div_cancel₀ _ hv.ne'
  refine ⟨R,hR,fun B => ?_⟩
  let c := B + 2*penalty Q I + log Q.q + d*(carryOverhead Q + log 3)
  filter_upwards [(tail_large D).eventually (eventually_ge_atTop c),
    ((tail_large D).const_mul_atTop hR).eventually (eventually_ge_atTop 324)] with m ht hbits r hr
  let b := (design D R m).bits
  have hb : R*tail D m ≤ (b:ℝ) := Nat.le_ceil _
  have hbig : 324 ≤ b := by exact_mod_cast (show (324:ℝ) ≤ b from hbits.trans hb)
  have hs : (b:ℝ) ≤ 108 * ↑(b / 81 : ℕ) := by
    exact_mod_cast (by omega : b ≤ 108*(b/81))
  have hp : B + err (design D R m) Q I ≤ v * b := by
    have main := mul_le_mul_of_nonneg_left hb hv.le
    rw [← mul_assoc,eq] at main
    change B + (2 * penalty Q I + log Q.q + d*(tail D m + carryOverhead Q + log 3)) ≤ _
    unfold c at ht
    linarith only [ht,main]
  rw [le_sub_iff_add_le]
  refine hp.trans ((mul_le_mul_of_nonneg_left hs hv.le).trans ?_)
  unfold v
  linear_combination 54 * (↑(b / 81 : ℕ):ℝ) * log 2 * rate_lower hr

theorem expensive (h : Achieves Q sa H J D I) :
    ∃ R : ℝ, 0 < R ∧ ∀ B : ℝ, ∀ᶠ s in Scale.large Q.q sa,
      let p := design D R s.m
      ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
        (n : ℕ) (_ : NeZero n) (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
        Admissible Q s (I+3) V a y ∧
        (∀ j l, WidthLE (y j l) (s.m * Q.c + extraHeight Q R * tail D s.m)) ∧
        allWords p Q s.m y ∧
        ∀ e : Signed.Packing 3 p.bits,
          B ≤ jointGain H J V a n (Signed.report e ∘ words p Q s.m y) := by
  obtain ⟨R,hR,hb⟩ := reserve_signed Q D I
  refine ⟨R,hR,fun B => ?_⟩
  filter_upwards [h R hR, Scale.tendsto_m.eventually (hb B),
    Scale.tendsto_m.eventually (fits_old Q D hR (by positivity : 0 < (↑(I+3:ℕ):ℝ))),
    Scale.tendsto_m.eventually ((tail_large D).eventually (eventually_ge_atTop 1))]
    with s hs big hy ht
  let p := design D R s.m
  obtain ⟨r,hr,hm⟩ := placement p Q I s
  obtain ⟨n,_,E,_,_,ι,_,V,a,y,w,prog⟩ := hs r hr
  have block := of_progress p prog hr (C := I+3) le_rfl hy hm
  obtain ⟨W,adm,narrow,rich,hx,hg⟩ := Block.realize p block (r := r) prog.has
  refine ⟨_,inferInstance,inferInstance,ι,inferInstance,n,inferInstance,W,_,_,adm,?_,rich,?_⟩
  · exact fun j l => (narrow j l).mono (designed_width Q D hR ht)
  · exact fun e => (big r hr).trans (signed p hx hg e)

#print axioms via_circuits
#print axioms reserve_signed
#print axioms expensive
end OrbArithmetic.Thin
