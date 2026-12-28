import StripDensity

/-! ## Iterating at full available length

Each interval adds 2dx of length and 2x of available margin. The
previous family's bill is paid from arbitrarily small positive slack
above the calculated coefficient. These are finite sensor families.
-/
noncomputable section
namespace OrbArithmetic.Rungs
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
open OrbArithmetic.Windows
open PrimeOrb.Strips
open scoped Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h x R U : ℝ} {j : ℕ}

variable [Finite L] [Nonempty L] [NeZero n] [Sensors.Law]
  {g : Gal(K/ℚ)} {C : ℝ}


theorem step (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i) (hd : 0 < d)
    (hx : 0 < x) (hR : 1 ≤ R) (pay : fee d x R < U)
    (ha : Density d (primeWeight g)) (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ h) (width : ∀ j l, WidthLE (z j l) h)
    (eligible : ∀ l, Eligible s g V S (z l)) (keep : Preserves S T)
    (back : Held T z B x j) (below : ∀ u ∈ B.carrier, u < 1 / s.b)
    (len : h + margin R x j < s.m*(s.core.logLength/d) + B.logLength/d) :
    ∃ (W : Sensors (𝓞 K) L) (D : Band), Preserves S W ∧ Held W z D x (j+1) ∧
      (∀ u ∈ D.carrier, u < 1 / s.b) ∧
      D.logLength / d = B.logLength / d + 2*x ∧
      W.bar V (H.global i) ≤ T.bar V (H.global i) + U*drop x j*n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨u,hu,charged⟩ := Sensors.Law.exists_charged T V (H.global i)
  have space := mul_pos (mul_pos (sub_pos.mpr pay) (pos_drop j hx)) hn
  obtain ⟨b,hb,hb1,hbB,old,enough⟩ := choose ha den len u space hx j
  obtain ⟨D,eq,hlen⟩ := append_below B (mul_pos (pos_ratio d x) hb)
    (mul_lt_of_lt_one_left hb (lt_ratio dp hx)) hbB
  let W := pack z x j (left_pos d j hx hb) hb
  refine ⟨T ++ W,D,fun _ _ a => (keep a).inl W,back.extend hx d hb eq,?_,?_,?_⟩
  · intro y hy
    rw [eq] at hy
    exact hy.elim (fun hy => hy.2.trans_lt hb1) (below y)
  · rw [hlen,log_mul (pos_ratio d x).ne' hb.ne',PrimeOrb.Strips.ratio,log_exp,
        PrimeOrb.Strips.length]
    field_simp
    ring
  · have dis : Disjoint s.core.carrier B.carrier :=
      Set.disjoint_left.mpr fun y h1 h2 =>
        (below y h2).not_ge (s.regL.subset (s.regL.core_subset h1)).1
    have big : 1 ≤ margin R x j := hR.trans (le_add_of_nonneg_right (by positivity))
    have cost := Level.variable_peak (T := W)
      (d := fun _ => left d x j b) (u := fun _ => 9*b) (r := margin R x j)
      (p := fun _ => b) (peak := b)
      heat hPF charged hu hh big hb width
      (fun _ => window j hx (left_pos d j hx hb) hb (left_le j dp hx hb))
      (fun l => earn hx (left_pos d j hx hb) hb back keep dis enough (eligible l))
      (fun _ => le_rfl) (fun _ => hb.le)
    have sum : ∑ _ : W.I, b / left d x j b = (n:ℝ) * (b / left d x j b) := by
      change ∑ _ : Fin n, b / left d x j b = _
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [sum,strip_exact j hx hb] at cost
    linarith only [old,cost]

theorem extend (heat : Gain.Thermal) (hPF : H.ProductFormulaAt i) (hd : 0 < d)
    (hx : 0 < x) (hR : 1 ≤ R) (pay : fee d x R < U)
    (ha : Density d (primeWeight g)) (den : Density d (primeWeight (1 : Gal(K/ℚ))))
    (hh : 0 ≤ h) (width : ∀ j l, WidthLE (z j l) h)
    (eligible : ∀ l, Eligible s g V S (z l)) (keep : Preserves S T)
    (back : Backs T z B 0) (below : ∀ v ∈ B.carrier, v < 1 / s.b)
    (len : h + R < s.m*(s.core.logLength/d) + B.logLength/d) (target : ℝ) :
    ∃ (W : Sensors (𝓞 K) L) (D : Band) (k : ℕ), Preserves S W ∧ Backs W z D k ∧
      target < D.logLength/d ∧ W.bar V (H.global i) ≤ T.bar V (H.global i) + U*n := by
  have iterate (j : ℕ) :
      ∃ (W : Sensors (𝓞 K) L) (D : Band), Preserves S W ∧ Held W z D x j ∧
        (∀ v ∈ D.carrier, v < 1 / s.b) ∧
        D.logLength/d = B.logLength/d+2*(j:ℝ)*x ∧
        W.bar V (H.global i) ≤ T.bar V (H.global i) + U*(1-PrimeOrb.Strips.tail x j)*n := by
    induction j with
    | zero => exact ⟨T,B,keep,lift x back,below,by simp,by simp [start]⟩
    | succ j ih =>
      obtain ⟨W,D,hkeep,hback,hbelow,hlen,cost⟩ := ih
      have more : h + margin R x j < s.m*(s.core.logLength/d) + D.logLength/d := by
        rw [margin,hlen]
        linarith only [len]
      obtain ⟨W',D',hk,hb,hd',hl,hc⟩ := step heat hPF hd hx hR pay ha den hh width eligible
        hkeep hback hbelow more
      refine ⟨W',D',hk,hb,hd',?_,?_⟩
      · rw [hl,hlen]
        push_cast
        ring
      · rw [← PrimeOrb.Strips.release] at hc
        linarith only [cost,hc]
  obtain ⟨j,hj⟩ := exists_nat_gt ((target-B.logLength/d)/(2*x))
  rw [div_lt_iff₀ (by positivity : 0 < 2*x)] at hj
  obtain ⟨W,D,hk,hb,_,hl,hc⟩ := iterate j
  obtain ⟨k,hk'⟩ := lower_to_backs hb
  refine ⟨W,D,k,hk,hk',?_,?_⟩
  · linarith only [hj,hl]
  · have pos := (pos_fee d R hx).trans pay
    linarith only [hc,mul_nonneg (mul_pos pos (pos_tail x j)).le (Nat.cast_nonneg (α:=ℝ) n)]

#print axioms step
#print axioms extend
end OrbArithmetic.Rungs
