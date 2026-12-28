import ConjGain
import ConjSelect

/-! ## Use all available directions at every extension step -/
noncomputable section
namespace OrbArithmetic.Directions
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points OrbArithmetic.Layers
open OAI.NumberTheory.Transcendence.Arith

variable {K L A : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}
open AxisGrowth (Base)
variable [Finite L] [Nonempty L] [NeZero n] [Sensors.Law] {C : ℝ}
theorem add_strip (heat : Gain.Thermal) {k : ℕ} (hk : 0 < k) {j : ℕ} (hPF : H.ProductFormulaAt i) (hd : 0 < d) (hτ : 0 ≤ τ)
    (ha : ∀ g : Gal(K/ℚ), Base s d (primeWeight g))
    (den : ∀ g : Gal(K/ℚ), Density d (primeWeight g))
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (eligible : ∀ l, ∃ g : Gal(K/ℚ), Eligible s g V S (z l))
    (available : ∀ l, ∃ Ω : Finset (Gal(K/ℚ)), Ω.card = k ∧ ∀ u ∈ Ω, ∃ l', u • z l = z l')
    (keep : Preserves S T)
    (back : Backs T z B j) (below : ∀ x ∈ B.carrier, x < 1 / s.b)
    (len : C * √(log s.m) + (ask d j τ/2+1) + 2 ≤ k * (B.logLength / d)) :
    ∃ (W : Sensors (𝓞 K) L) (D : Band), Preserves S W ∧ Backs W z D (j+1) ∧
      (∀ x ∈ D.carrier, x < 1 / s.b) ∧
      C * √(log s.m) + (ask d (j+1) τ/2+1) + 2 ≤ k * (D.logLength / d) ∧
      W.bar V (H.global i) ≤ T.bar V (H.global i) + exp (-τ)*decay j*n/4 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨U,hU,charged⟩ := Sensors.Law.exists_charged T V (H.global i)
  let w := (τ-(4*(d:ℝ)+9+2*(j:ℝ)))/2
  have eqw : ask d j w = ask d j τ/2+1 := by unfold ask w; ring
  have avail := len
  rw [← eqw] at avail
  obtain ⟨b,hb,hb1,hbB,pay,enough⟩ := choose_strip (U := U*exp (τ-w)) j hn hk ha den avail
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
  let W := batch z j (cut_pos d j hb) hb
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
    linarith only [len,show (1:ℝ) ≤ k by exact_mod_cast hk]
  · have dis : Disjoint s.core.carrier B.carrier :=
      Set.disjoint_left.mpr fun x hx hx' =>
        (below x hx').not_ge (s.regL.subset (s.regL.core_subset hx)).1
    have big := ask_min d j hτ
    have cost := Level.variable_peak (T := W)
      (d := fun _ => cut d j b) (u := fun _ => 9*b) (r := (ask d j τ/2+1))
      (p := fun _ => b) (peak := b)
      heat hPF charged hU hh (by linarith only [big]) hb width
      (fun _ => strip_window j (cut_pos d j hb) hb (cut_le hd j hb))
      (fun l => by
        obtain ⟨g,he⟩ := eligible l
        obtain ⟨Ω,hΩ,hz⟩ := available l
        exact gain (cut_pos d j hb) hb back keep hz dis
          (fun x hx => ⟨(enough x hx).1 g Ω hΩ,(enough x hx).2⟩) he)
      (fun _ => le_rfl) (fun _ => hb.le)
    have sum : ∑ _ : W.I, b / cut d j b = (n:ℝ) * (b / cut d j b) := by
      change ∑ _ : Fin n, b / cut d j b = _
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [sum] at cost
    rw [add_sub_cancel_right (ask d j τ/2) 1] at cost
    have fine := strip_cost d j hb hn old
    simp only [div_eq_mul_inv] at cost fine ⊢
    linarith only [cost,fine]

theorem extend (heat : Gain.Thermal) {k : ℕ} (hk : 0 < k) (hPF : H.ProductFormulaAt i) (hd : 0 < d) (hτ : 0 ≤ τ)
    (ha : ∀ g : Gal(K/ℚ), Base s d (primeWeight g))
    (den : ∀ g : Gal(K/ℚ), Density d (primeWeight g))
    (hh : 0 ≤ height s d C) (width : ∀ j l, WidthLE (z j l) (height s d C))
    (eligible : ∀ l, ∃ g : Gal(K/ℚ), Eligible s g V S (z l))
    (available : ∀ l, ∃ Ω : Finset (Gal(K/ℚ)), Ω.card = k ∧ ∀ u ∈ Ω, ∃ l', u • z l = z l')
    (keep : Preserves S T)
    (back : Backs T z B 0) (below : ∀ x ∈ B.carrier, x < 1 / s.b)
    (len : C * √(log s.m) + (ask d 0 τ/2+1) + 2 ≤ k * (B.logLength / d)) (target : ℝ) :
    ∃ (W : Sensors (𝓞 K) L) (D : Band) (j : ℕ), Preserves S W ∧ Backs W z D j ∧
      target < D.logLength / d ∧
      W.bar V (H.global i) ≤ T.bar V (H.global i) + exp (-τ)*n/2 := by
  have pos : 0 ≤ exp (-τ)*(n:ℝ) := by positivity
  have iterate (j : ℕ) :
      ∃ (W : Sensors (𝓞 K) L) (D : Band), Preserves S W ∧ Backs W z D j ∧
        (∀ x ∈ D.carrier, x < 1 / s.b) ∧
        C * √(log s.m) + (ask d j τ/2+1) + 2 ≤ k * (D.logLength / d) ∧
        W.bar V (H.global i) ≤ T.bar V (H.global i) + exp (-τ)*n*(1-decay j)/2 := by
    induction j with
    | zero => exact ⟨T,B,keep,back,below,len,by simp [decay]⟩
    | succ j ih =>
      obtain ⟨W,D,hkeep,hback,hbelow,hlen,fee⟩ := ih
      obtain ⟨W',D',hk,hb,hd',hl,hc⟩ := add_strip heat hk hPF hd hτ ha den hh width eligible available
        hkeep hback hbelow hlen
      refine ⟨W',D',hk,hb,hd',hl,?_⟩
      linarith only [fee,hc,mul_le_mul_of_nonneg_left (decay_next j) pos]
  obtain ⟨j,hj⟩ := exists_nat_gt (k * target - (C * √(log s.m) + (ask d 0 τ/2+1) + 2))
  obtain ⟨W,D,k',hb,_,hl,price⟩ := iterate j
  refine ⟨W,D,j,k',hb,?_,?_⟩
  · unfold ask at hj hl
    push_cast at hj
    apply (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < k)).mp
    linarith only [hj,hl,Nat.cast_nonneg (α := ℝ) j]
  · linarith only [price,mul_nonneg pos (decay_pos j).le]

#print axioms add_strip
#print axioms extend
end OrbArithmetic.Directions
