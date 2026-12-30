import WidthBack

/-! ## Extend from an arbitrary initial slope -/
noncomputable section
namespace OrbArithmetic.Width
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical
open private cutoff_small from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Propagate
open AxisGrowth (Base)
variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}

/-- Tiny scales can be chosen separately at each finite step. -/
lemma choose_ramp {g : Gal(K/ℚ)} (j : ℕ) {U N C : ℝ} (hn : 0 < N)
    (ha : Base s d (primeWeight g)) (hd : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hlen : C * √(log s.m) + ask d j τ + 2 ≤ B.logLength / d) :
    ∃ b : ℝ, 0 < b ∧ b < 1 / s.b ∧ (∀ x ∈ B.carrier, b < x) ∧
      b*U ≤ exp (-τ)*decay j*N/8 ∧
      ∀ x ∈ Set.Icc (cut d j b) (200*b),
        height s d C + ask d j τ ≤ s.m*s.core.weight x (primeWeight g) +
          B.weight x (primeWeight (1 : Gal(K/ℚ))) ∧
        ∀ p ∈ s.core.primes x, s.m < p.val := by
  have good := ha.and ((hd B (B.logLength/d-1) (by linarith)).and (cutoff_small s.core s.m))
  obtain ⟨v,hv,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp good
  have cheap : ∀ᶠ b : ℝ in 𝓝 0, b*U ≤ exp (-τ)*decay j*N/8 := by
    have h : 0*U < exp (-τ)*decay j*N/8 := by rw [zero_mul]; have := decay_pos j; positivity
    exact (continuous_id'.mul continuous_const).continuousAt.eventually (ge_mem_nhds h)
  have hs' : 0 < 1 / (s.b:ℝ) := one_div_pos.mpr (by exact_mod_cast s.b_pos)
  have hsmall : ∀ᶠ b in 𝓝 (0:ℝ), b < 1 / (s.b:ℝ) ∧ b < v/200 :=
    (eventually_lt_nhds hs').and (eventually_lt_nhds (div_pos hv (by norm_num : (0:ℝ)<200)))
  obtain ⟨b,hb,hbB,hold,hle,hv'⟩ := ((show ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b from self_mem_nhdsWithin).and ((tiny_below B).and
    ((cheap.and hsmall).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨b,hb,hle,hbB,hold,?_⟩
  intro x hx
  obtain ⟨hxa,hxb,hc⟩ := hs (show x ∈ Set.Ioo 0 v from
    ⟨(cut_pos d j hb).trans_le hx.1,hx.2.trans_lt (by linarith only [hv'])⟩)
  refine ⟨?_,hc⟩
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hxa' := mul_le_mul_of_nonneg_left hxa hm.le
  rw [mul_sub,mul_one_div_cancel hm.ne'] at hxa'
  unfold height
  linarith only [hxa',hxb,hlen]

variable [Finite L] [Nonempty L] [NeZero n] [Sensors.Law]
  {g : Gal(K/ℚ)} {C : ℝ}

theorem increase (heat : Gain.Thermal) {j : ℕ} (hPF : H.ProductFormulaAt i) (hd : 0 < d) (hτ : 0 ≤ τ)
    (ha : Base s d (primeWeight g)) (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (eligible : ∀ l, Eligible s g V S (z l)) (keep : Preserves S T)
    (back : Stored T z B j) (below : ∀ x ∈ B.carrier, x < 1 / s.b)
    (len : C * √(log s.m) + (ask d j τ/2+1) + 2 ≤ B.logLength / d) :
    ∃ (W : Sensors (𝓞 K) L) (D : Band), Preserves S W ∧ Stored W z D (j+1) ∧
      (∀ x ∈ D.carrier, x < 1 / s.b) ∧
      C * √(log s.m) + (ask d (j+1) τ/2+1) + 2 ≤ D.logLength / d ∧
      W.bar V (H.global i) ≤ T.bar V (H.global i) + exp (-τ)*decay j*n/4 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨U,hU,charged⟩ := Sensors.Law.exists_charged T V (H.global i)
  let w := (τ-(4*(d:ℝ)+9+2*(j:ℝ)))/2
  have eqw : ask d j w = ask d j τ/2+1 := by unfold ask w; ring
  have avail := len
  rw [← eqw] at avail
  obtain ⟨b,hb,hb1,hbB,pay,enough⟩ := choose_ramp (U := U*exp (τ-w)) j hn ha den avail
  rw [eqw] at enough
  have old : b*U ≤ exp (-τ)*decay j*n/8 := by
    apply (mul_le_mul_iff_left₀ (exp_pos (τ-w))).mp
    rw [mul_assoc b U]
    apply pay.trans_eq
    have e : exp (-w) = exp (-τ)*exp (τ-w) := by
      rw [← exp_add];congr 1;ring
    rw [e];ring
  obtain ⟨D,eq,hlen⟩ := append_below B (mul_pos (ratio_pos d) hb)
    (mul_lt_of_lt_one_left hb (ratio_lt hd)) hbB
  let W := panel z j (cut_pos d j hb) hb
  refine ⟨T ++ W,D,fun _ _ h => (keep h).inl W,back.extend d hb eq,?_,?_,?_⟩
  · intro x hx
    rw [eq] at hx
    exact hx.elim (fun hx => hx.2.trans_lt hb1) (below x)
  · have dp : 0 < (d:ℝ) := by exact_mod_cast hd
    rw [hlen,log_mul (ratio_pos d).ne' hb.ne',ratio,log_exp,
      add_div,show log b - (-(4 * (d:ℝ)) + log b) = 4 * d by ring,
      mul_div_cancel_right₀ _ dp.ne']
    unfold ask at len ⊢
    push_cast
    linarith only [len]
  · have dis : Disjoint s.core.carrier B.carrier :=
      Set.disjoint_left.mpr fun x hx hx' =>
        (below x hx').not_ge (s.regL.subset (s.regL.core_subset hx)).1
    have big := ask_min d j hτ
    have cost := Level.variable_peak (T := W)
      (d := fun _ => cut d j b) (u := fun _ => 200*b) (r := (ask d j τ/2+1))
      (p := fun _ => b) (peak := b)
      heat hPF charged hU hh (by linarith only [big]) hb width
      (fun _ => ramp_window j (cut_pos d j hb) hb (cut_le hd j hb))
      (fun l => store_gain (cut_pos d j hb) hb back keep dis enough (eligible l))
      (fun _ => le_rfl) (fun _ => hb.le)
    have sum : ∑ _ : W.I, b / cut d j b = (n:ℝ) * (b / cut d j b) := by
      change ∑ _ : Fin n, b / cut d j b = _
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [sum] at cost
    rw [add_sub_cancel_right (ask d j τ/2) 1] at cost
    have fine := strip_cost d j hb hn old
    simp only [div_eq_mul_inv] at cost fine ⊢
    linarith only [cost,fine]

theorem extend {k : ℕ} (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i) (hd : 0 < d) (hτ : 0 ≤ τ)
    (ha : Base s d (primeWeight g)) (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (eligible : ∀ l, Eligible s g V S (z l)) (keep : Preserves S T)
    (back : Stored T z B k) (below : ∀ x ∈ B.carrier, x < 1 / s.b)
    (len : C * √(log s.m) + (ask d k τ/2+1) + 2 ≤ B.logLength / d) (target : ℝ) :
    ∃ (W : Sensors (𝓞 K) L) (D : Band) (j : ℕ), Preserves S W ∧ Stored W z D j ∧
      target < D.logLength / d ∧
      W.bar V (H.global i) ≤ T.bar V (H.global i) + exp (-τ)*n/2 := by
  have pos : 0 ≤ exp (-τ)*(n:ℝ) := by positivity
  have iterate (j : ℕ) :
      ∃ (W : Sensors (𝓞 K) L) (D : Band), Preserves S W ∧ Stored W z D (k+j) ∧
        (∀ x ∈ D.carrier, x < 1 / s.b) ∧
        C * √(log s.m) + (ask d (k+j) τ/2+1) + 2 ≤ D.logLength / d ∧
        W.bar V (H.global i) ≤ T.bar V (H.global i) + exp (-τ)*n*(decay k-decay (k+j))/2 := by
    induction j with
    | zero => exact ⟨T,B,keep,back,below,len,by simp [decay]⟩
    | succ j ih =>
      obtain ⟨W,D,hkeep,hback,hbelow,hlen,fee⟩ := ih
      obtain ⟨W',D',hk,hb,hd',hl,hc⟩ := increase heat hPF hd hτ ha den hh width eligible
        hkeep hback hbelow hlen
      refine ⟨W',D',hk,hb,hd',hl,?_⟩
      rw [← Nat.add_assoc]
      linarith only [fee,hc,mul_le_mul_of_nonneg_left (decay_next (k+j)) pos]
  obtain ⟨j,hj⟩ := exists_nat_gt (target - (C * √(log s.m) + (ask d k τ/2+1) + 2))
  obtain ⟨W,D,hk,hb,_,hl,price⟩ := iterate j
  refine ⟨W,D,k+j,hk,hb,?_,?_⟩
  · unfold ask at hj hl
    push_cast at hj hl
    linarith only [hj,hl,Nat.cast_nonneg (α := ℝ) j]
  · linarith only [price,mul_nonneg pos (decay_pos (k+j)).le,
      mul_le_mul_of_nonneg_left (decay_one k) pos]

#print axioms choose_ramp
#print axioms increase
#print axioms extend
end OrbArithmetic.Width
