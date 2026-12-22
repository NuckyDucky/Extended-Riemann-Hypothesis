import GreenInsideTransfer
import AxisMean

/-! Conditional extraction from the historical FieldTarget.AxisMean.select
argument. Either reading may win at each shift. Uses AxisGaussian.pass,
AxisColor.pack and the OpenAI Gaussian and Scale interfaces. -/
namespace GreenInsideEither
open FieldTarget NumberField Filter Real Set
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

theorem receive {K : Type} [Field K] [NumberField K]
    {G : Type} [Fintype G] [Nonempty G] (j : G → Gal(K/ℚ)) (h : Gal(K/ℚ))
    {c lo hi L ℓ : ℝ} (hc : 0 < c) (hlo : 0 < lo) (hwidth : lo < hi)
    (hL : 0 < L) (hℓ : 0 < ℓ) {q : ℕ} (hq : 1 < q) (d : ℕ) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ T : ℝ in atTop, ∀ (b m : ℕ) (R : ℝ),
      log m ≤ T → 1/k ≤ log m → hi*T ≤ R → 0 < R → 2*R ≤ T →
      3*R ≤ log b/2 → exp (-T) ≤ (b:ℝ)/m → T = log (Xval b m) → 1 ≤ b →
      (∀ t : ℝ, lo*T ≤ t → t+L ≤ hi*T →
        ∃ x, t ≤ x ∧ x+ℓ ≤ t+L ∧ ∀ u ∈ Icc x (x+ℓ),
          log q/d + 6*((b:ℝ)/m) ≤ max (AxisGaussian.read (primeWeight h) (log q) (c*T) T (R/2) u) (AxisGaussian.read
            (fun p => (∑ g, primeWeight (j g) p) / Fintype.card G)
            (log q) (c*T) T (R/2) u)) →
      ∃ g : Gal(K/ℚ), ∃ H, RegularH b m k H ∧ Smoothed b m q H d (primeWeight g) := by
  classical
  obtain ⟨C,hC,hpass⟩ := AxisGaussian.pass (fun g => primeWeight (j g))
    (fun g => primeWeight_nonneg _) (fun g => primeWeight_le _) hc
  obtain ⟨D,hD,hone⟩ := AxisGaussian.pass (fun _ : Unit => primeWeight h)
    (fun _ => primeWeight_nonneg _) (fun _ => primeWeight_le _) hc
  obtain ⟨k,hk,hpack⟩ := AxisColor.pack (Option G) hlo hwidth hL hℓ
    (show 0 < max C D from hC.trans_le (le_max_left ..))
  refine ⟨k,hk,?_⟩
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  filter_upwards [hpass,hone,eventually_ge_atTop (log q),
    (tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop 1)] with T proj single hqT hv
  change 1 ≤ c*T at hv
  intro b m R hmT hm hhi hR hr hthin hsmall heq hb hwin
  have hT := hq'.trans_le hqT
  obtain ⟨Q,hdeg,hQ⟩ := proj (log q) R (log b/2) (log q/d) ((b:ℝ)/m)
    hq'.le hqT hR hr hthin hsmall
  obtain ⟨P,hpdeg,hP⟩ := single (log q) R (log b/2) (log q/d) ((b:ℝ)/m)
    hq'.le hqT hR hr hthin hsmall
  let F : Option G → Polynomial ℝ := fun i => i.elim (P ()) Q
  have deg : ∀ i, ((F i).natDegree : ℝ) ≤ max C D * T := by
    rintro (_ | g)
    · exact (hpdeg ()).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hT.le)
    · exact (hdeg g).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hT.le)
  have windows (t : ℝ) (ht : lo*T ≤ t) (ht' : t+L ≤ hi*T) :
      ∃ x, t ≤ x ∧ x+ℓ ≤ t+L ∧ ∀ u ∈ Icc x (x+ℓ), ∃ g, 0 < (F g).eval u := by
    obtain ⟨x,hx,hx',hw⟩ := hwin t ht ht'
    refine ⟨x,hx,hx',fun u hu => ?_⟩
    have h0 := (mul_pos hlo hT).le.trans ((ht.trans hx).trans hu.1)
    have h1 := ((hu.2.trans hx').trans ht').trans hhi
    rcases le_max_iff.mp (hw u hu) with left | right
    · obtain ⟨⟨⟩,hpos⟩ := (hP u h0 h1).1 (by simpa using left)
      exact ⟨none,hpos⟩
    · obtain ⟨g,hpos⟩ := (hQ u h0 h1).1 right
      exact ⟨some g,hpos⟩
  obtain ⟨g,H,hH,hgood⟩ := hpack b m T F hb hm hmT (by linarith) deg windows
  refine ⟨g.elim h j,H,hH,weight (log q) (c*T),weight_nonneg hq'.le _,
    fun x y => sub_le_iff_le_add'.mp (abs_le.mp (weight_lipschitz hv (log q) x y)).2,
    weight_periodic_sum hq'.le (lt_of_lt_of_le zero_lt_one hv),?_⟩
  intro t ht
  obtain ⟨⟨hl,hu⟩,hpos⟩ := hgood t ht
  rw [← heq]
  cases g with
  | none => exact (hP _ ((mul_pos hlo hT).le.trans hl) (hu.trans hhi)).2 () hpos
  | some i => exact (hQ _ ((mul_pos hlo hT).le.trans hl) (hu.trans hhi)).2 i hpos

#print axioms receive
end GreenInsideEither

