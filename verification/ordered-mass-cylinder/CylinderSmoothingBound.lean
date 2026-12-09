import Mathlib

/-! Square-root transition error for the original logarithmic prime
cylinder. The finite coefficient function is arbitrary, so the result
applies at every relative field degree. -/
namespace CylinderSmoothing
open Finset
open scoped Classical
noncomputable section

def sharpWeight (x : ℝ) (p : ℕ) : ℝ :=
  if x/2 ≤ (p:ℝ) ∧ (p:ℝ) < x then 1 else 0

def smoothStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else
    Real.exp (-1/t) / (Real.exp (-1/t) + Real.exp (-1/(1-t)))

def smoothWeight (x h : ℝ) (p : ℕ) : ℝ :=
  smoothStep (((p:ℝ)-x/2+h)/(2*h)) * smoothStep ((x-(p:ℝ)+h)/(2*h))

theorem smooth_step_bounds (t : ℝ) : 0 ≤ smoothStep t ∧ smoothStep t ≤ 1 := by
  unfold smoothStep
  split_ifs
  · norm_num
  · norm_num
  · exact ⟨by positivity, (div_le_one₀ (by positivity)).2
      (le_add_of_nonneg_right (Real.exp_pos _).le)⟩

private theorem step_zero {t : ℝ} (h : t ≤ 0) : smoothStep t = 0 := by
  rw [smoothStep, ite_eq_left h]

private theorem step_one {t : ℝ} (h : 1 ≤ t) : smoothStep t = 1 := by
  rw [smoothStep, ite_eq_right (by linarith : ¬ t ≤ 0), ite_eq_left h]

theorem smooth_weight_bounds (x h : ℝ) (p : ℕ) :
    0 ≤ smoothWeight x h p ∧ smoothWeight x h p ≤ 1 := by
  unfold smoothWeight
  have ha := smooth_step_bounds (((p:ℝ)-x/2+h)/(2*h))
  have hb := smooth_step_bounds ((x-(p:ℝ)+h)/(2*h))
  exact ⟨mul_nonneg ha.1 hb.1, by
    simpa only [one_mul] using mul_le_mul ha.2 hb.2 hb.1 (by norm_num : (0:ℝ) ≤ 1)⟩

private theorem outside_band {p c h : ℝ} (hn : ¬ |p-c| ≤ h) :
    p < c-h ∨ c+h < p := by
  by_contra! H
  exact hn (abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩)

theorem smooth_weight_agrees {x h : ℝ} (hh : 0 < h) (p : ℕ)
    (hl : ¬ |(p:ℝ)-x/2| ≤ h) (hu : ¬ |(p:ℝ)-x| ≤ h) :
    smoothWeight x h p = sharpWeight x p := by
  have hd : 0 < 2*h := by positivity
  rcases outside_band hl with hlo|hlo
  · have h0 : ((p:ℝ)-x/2+h)/(2*h) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    have hs : ¬ (x/2 ≤ (p:ℝ) ∧ (p:ℝ) < x) := by
      intro H
      linarith [H.1]
    rw [smoothWeight,step_zero h0,zero_mul,sharpWeight,ite_eq_right hs]
  · rcases outside_band hu with hup|hup
    · have h1 : 1 ≤ ((p:ℝ)-x/2+h)/(2*h) :=
        (le_div_iff₀ hd).2 (by linarith)
      have h2 : 1 ≤ (x-(p:ℝ)+h)/(2*h) :=
        (le_div_iff₀ hd).2 (by linarith)
      have hs : x/2 ≤ (p:ℝ) ∧ (p:ℝ) < x := ⟨by linarith,by linarith⟩
      rw [smoothWeight,step_one h1,step_one h2,mul_one,sharpWeight,ite_eq_left hs]
    · have h0 : (x-(p:ℝ)+h)/(2*h) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
      have hs : ¬ (x/2 ≤ (p:ℝ) ∧ (p:ℝ) < x) := by
        intro H
        linarith [H.2]
      rw [smoothWeight,step_zero h0,mul_zero,sharpWeight,ite_eq_right hs]

/-- A closed real interval of length 2h contains at most 2h+1
distinct integer indices. This proof also covers empty intervals. -/
theorem band_card_bound (S : Finset ℕ) (c h : ℝ) (hh : 0 ≤ h) :
    ((S.filter (fun (p : ℕ) => |(p:ℝ)-c| ≤ h)).card:ℝ) ≤ 2*h+1 := by
  classical
  let T : Finset ℕ := S.filter (fun (p : ℕ) => |(p:ℝ)-c| ≤ h)
  change (T.card:ℝ) ≤ 2*h+1
  by_cases he : T.Nonempty
  · let a : ℕ := T.min' he
    let b : ℕ := T.max' he
    have ha : a ∈ T := T.min'_mem he
    have hb : b ∈ T := T.max'_mem he
    have hab : a ≤ b := T.min'_le b hb
    have hs : T ⊆ Finset.Icc a b := fun p hp =>
      Finset.mem_Icc.mpr ⟨T.min'_le p hp,T.le_max' p hp⟩
    have hc := Finset.card_le_card hs
    rw [Nat.card_Icc] at hc
    have hR : (T.card:ℝ) ≤ ((b+1-a:ℕ):ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega : a ≤ b+1),Nat.cast_add,Nat.cast_one] at hR
    have hal := (abs_le.mp (Finset.mem_filter.mp
      (show a ∈ S.filter (fun (p : ℕ) => |(p:ℝ)-c| ≤ h) from ha)).2).1
    have hbu := (abs_le.mp (Finset.mem_filter.mp
      (show b ∈ S.filter (fun (p : ℕ) => |(p:ℝ)-c| ≤ h) from hb)).2).2
    linarith only [hR,hal,hbu]
  · have hz : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    rw [hz,Finset.card_empty,Nat.cast_zero]
    linarith

def sharpScore (S : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ S, a p * sharpWeight x p

def smoothScore (S : Finset ℕ) (a : ℕ → ℝ) (x h : ℝ) : ℝ :=
  ∑ p ∈ S, a p * smoothWeight x h p

/-- The full error is supported on the two boundary bands. The
coefficient bound uses actual logarithmic prime weights. -/
theorem sharp_smooth_error (S : Finset ℕ) (a : ℕ → ℝ) {x h r : ℝ}
    (hx : 1 ≤ x) (hh : 0 < h) (hhx : h ≤ x) (hr : 0 ≤ r)
    (ha : ∀ p ∈ S, |a p| ≤ r*Real.log (p:ℝ)) :
    |sharpScore S a x - smoothScore S a x h| ≤
      4*r*(h+1)*Real.log (2*x) := by
  classical
  let L : Finset ℕ := S.filter (fun (p : ℕ) => |(p:ℝ)-x/2| ≤ h)
  let H : Finset ℕ := S.filter (fun (p : ℕ) => |(p:ℝ)-x| ≤ h)
  let T : Finset ℕ := L ∪ H
  have hsub : T ⊆ S := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact (Finset.mem_filter.mp hp).1
    · exact (Finset.mem_filter.mp hp).1
  have hc : (T.card:ℝ) ≤ 4*h+2 := by
    have hn := Finset.card_union_le L H
    have hR : (T.card:ℝ) ≤ (L.card:ℝ)+(H.card:ℝ) := by exact_mod_cast hn
    have hl : (L.card:ℝ) ≤ 2*h+1 := band_card_bound S (x/2) h hh.le
    have hu : (H.card:ℝ) ≤ 2*h+1 := band_card_bound S x h hh.le
    linarith only [hR,hl,hu]
  have hz : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
  unfold sharpScore smoothScore
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ S, |a p * sharpWeight x p - a p * smoothWeight x h p| :=
      abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ T, |a p * sharpWeight x p - a p * smoothWeight x h p| := by
      symm
      apply Finset.sum_subset hsub
      intro p hp hn
      have hl : ¬ |(p:ℝ)-x/2| ≤ h := fun hp' =>
        hn (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp,hp'⟩)))
      have hu : ¬ |(p:ℝ)-x| ≤ h := fun hp' =>
        hn (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp,hp'⟩)))
      rw [smooth_weight_agrees hh p hl hu,sub_self,abs_zero]
    _ ≤ ∑ _p ∈ T, r*Real.log (2*x) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp2 : (p:ℝ) ≤ 2*x := by
        rcases Finset.mem_union.mp hp with hp'|hp'
        · have hb := (abs_le.mp (Finset.mem_filter.mp hp').2).2
          linarith
        · have hb := (abs_le.mp (Finset.mem_filter.mp hp').2).2
          linarith
      have hlog : Real.log (p:ℝ) ≤ Real.log (2*x) := by
        by_cases hp0 : p=0
        · simpa only [hp0,Nat.cast_zero,Real.log_zero] using hz
        · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)) hp2
      have hs : 0 ≤ sharpWeight x p ∧ sharpWeight x p ≤ 1 := by
        unfold sharpWeight
        split_ifs <;> norm_num
      have hw := smooth_weight_bounds x h p
      have hd : |sharpWeight x p - smoothWeight x h p| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hs.1,hw.2],by linarith [hs.2,hw.1]⟩
      rw [← mul_sub,abs_mul]
      calc
        _ ≤ |a p| * 1 := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
        _ = |a p| := mul_one _
        _ ≤ r*Real.log (p:ℝ) := ha p (hsub hp)
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog hr
    _ = (T.card:ℝ)*(r*Real.log (2*x)) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (4*h+2)*(r*Real.log (2*x)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hr hz)
    _ ≤ (4*h+4)*(r*Real.log (2*x)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hr hz)
    _ = _ := by ring

theorem square_root_smoothing_error (S : Finset ℕ) (a : ℕ → ℝ) {x r : ℝ}
    (hx : 1 ≤ x) (hr : 0 ≤ r)
    (ha : ∀ p ∈ S, |a p| ≤ r*Real.log (p:ℝ)) :
    |sharpScore S a x - smoothScore S a x (Real.sqrt x)| ≤
      4*r*(Real.sqrt x+1)*Real.log (2*x) :=
  sharp_smooth_error S a hx (Real.sqrt_pos.2 (by linarith))
    (Real.sqrt_le_self_iff.2 (Or.inr hx)) hr ha

/-- The positive part cannot amplify the smoothing error. -/
theorem square_root_positive_transfer (S : Finset ℕ) (a : ℕ → ℝ) {x r : ℝ}
    (hx : 1 ≤ x) (hr : 0 ≤ r)
    (ha : ∀ p ∈ S, |a p| ≤ r*Real.log (p:ℝ)) :
    max (sharpScore S a x) 0 ≤ max (smoothScore S a x (Real.sqrt x)) 0 +
      4*r*(Real.sqrt x+1)*Real.log (2*x) := by
  have he := square_root_smoothing_error S a hx hr ha
  have hp := (abs_le.mp he).2
  have hn : 0 ≤ 4*r*(Real.sqrt x+1)*Real.log (2*x) :=
    (abs_nonneg _).trans he
  exact max_le (by linarith [le_max_left (smoothScore S a x (Real.sqrt x)) (0:ℝ)])
    (add_nonneg (le_max_right _ _) hn)


/-- The sharp shell can use the prime-only coefficients while the
smooth shell keeps the full relative logarithmic derivative.
The error allowance is the existing absolute prime-power prefix sum. -/
theorem sharp_prime_to_smoothed_full (S : Finset ℕ) (prime full : ℕ → ℝ)
    {x r E : ℝ} (hx : 1 ≤ x) (hr : 0 ≤ r)
    (ha : ∀ n ∈ S, |full n| ≤ r * Real.log (n:ℝ))
    (hE : ∑ n ∈ S, |prime n - full n| ≤ E) :
    sharpScore S prime x ≤ smoothScore S full x (Real.sqrt x) +
      (4*r*(Real.sqrt x+1)*Real.log (2*x)+E) := by
  have hdiff : |sharpScore S prime x - sharpScore S full x| ≤ E := by
    apply le_trans _ hE
    unfold sharpScore
    rw [← Finset.sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro n _
    have hw : 0 ≤ sharpWeight x n ∧ sharpWeight x n ≤ 1 := by
      unfold sharpWeight
      split_ifs <;> norm_num
    rw [← sub_mul, abs_mul, abs_of_nonneg hw.1]
    calc
      _ ≤ |prime n - full n| * 1 :=
        mul_le_mul_of_nonneg_left hw.2 (abs_nonneg _)
      _ = _ := mul_one _
  have hs := square_root_smoothing_error S full hx hr ha
  linarith only [(abs_le.mp hdiff).2, (abs_le.mp hs).2]

/-- Under the existing prefix error estimate, the normalized error is
logarithmic plus a freely chosen positive exponential rate. -/
theorem normalized_full_transfer (S : Finset ℕ) (prime full : ℕ → ℝ)
    {u r D ε : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) (hD : 0 ≤ D)
    (ha : ∀ n ∈ S, |full n| ≤ r * Real.log (n:ℝ))
    (hE : ∑ n ∈ S, |prime n-full n| ≤ D * Real.exp ((1/2+ε)*u)) :
    max (sharpScore S prime (Real.exp u) * Real.exp (-u/2)) 0 ≤
      max (smoothScore S full (Real.exp u) (Real.sqrt (Real.exp u)) *
        Real.exp (-u/2)) 0 +
        (8*r*(u+Real.log 2)+D*Real.exp (ε*u)) := by
  have hp := sharp_prime_to_smoothed_full S prime full
    (Real.one_le_exp hu) hr ha hE
  have hm := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-u/2)).le
  rw [add_mul, add_mul] at hm
  have hsqrt := (Real.exp_half u).symm
  have hlog : Real.log (2 * Real.exp u) = u + Real.log 2 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos u).ne', Real.log_exp, add_comm]
  have hinv : Real.exp (u/2) * Real.exp (-u/2) = 1 := by
    rw [← Real.exp_add, show u/2 + -u/2 = 0 by ring, Real.exp_zero]
  have he : Real.exp (-u/2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hnonneg : 0 ≤ u+Real.log 2 :=
    add_nonneg hu (Real.log_nonneg (by norm_num))
  have hb : 4*r*(Real.sqrt (Real.exp u)+1)*Real.log (2*Real.exp u) *
      Real.exp (-u/2) ≤ 8*r*(u+Real.log 2) := by
    rw [hsqrt,hlog]
    calc
      _ = 4*r*(u+Real.log 2) *
          (Real.exp (u/2)*Real.exp (-u/2)+Real.exp (-u/2)) := by ring
      _ = 4*r*(u+Real.log 2)*(1+Real.exp (-u/2)) := by rw [hinv]
      _ ≤ 4*r*(u+Real.log 2)*2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hpower : D * Real.exp ((1/2+ε)*u) * Real.exp (-u/2) =
      D * Real.exp (ε*u) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    ring
  rw [hpower] at hm
  refine max_le ?_ ?_
  · have hmax := le_max_left
        (smoothScore S full (Real.exp u) (Real.sqrt (Real.exp u)) *
          Real.exp (-u/2)) (0:ℝ)
    linarith only [hm,hb,hmax]
  · exact add_nonneg (le_max_right _ _)
      (add_nonneg (by positivity) (mul_nonneg hD (Real.exp_pos _).le))

open MeasureTheory Set Filter

/-- Transfer the exact cofinal area quantifiers from a full smoothed
reading to the original cylinder. The width is chosen before the
start and before the error exponent. -/
theorem cofinal_area_transfer (f g : ℝ → ℝ)
    (hf : ∀ a b, IntegrableOn (fun u => max (f u) 0) (Icc a b))
    (hg : ∀ a b, IntegrableOn (fun u => max (g u) 0) (Icc a b))
    (herror : ∀ ε : ℝ, 0 < ε → ∃ C ≥ (0:ℝ), ∀ u ≥ (0:ℝ),
      max (f u) 0 ≤ max (g u) 0 + C * Real.exp (ε*u))
    (hG : ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ,
      ∃ U ≥ t, 0 ≤ U ∧
        (∫ u in Icc U ((1+δ)*U), max (g u) 0) ≤ Real.exp (κ*U)) :
    ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ,
      ∃ U ≥ t, 0 ≤ U ∧
        (∫ u in Icc U ((1+δ)*U), max (f u) 0) ≤ Real.exp (κ*U) := by
  intro κ hk hk'
  obtain ⟨δ,hδ,good⟩ := hG (κ/2) (by linarith) (by linarith)
  let ε := κ/(4*(1+δ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C,hC,herr⟩ := herror ε hε
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (((isLittleO_pow_exp_pos_mul_atTop 1 (show 0 < κ/4 by linarith)).const_mul_left
      (C*δ)).bound (by norm_num : (0:ℝ) < 1))
  refine ⟨δ,hδ,fun t => ?_⟩
  obtain ⟨U,hU,h0,hgU⟩ := good (max t (max T (2/κ)))
  refine ⟨U,(le_max_left _ _).trans hU,h0,?_⟩
  have ht : T ≤ U := (le_max_left T (2/κ)).trans ((le_max_right t _).trans hU)
  have hlarge : 2/κ ≤ U :=
    (le_max_right T (2/κ)).trans ((le_max_right t _).trans hU)
  have hpoly : C*δ*U ≤ Real.exp (κ/4*U) := by
    refine (le_abs_self _).trans ?_
    simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hT U ht
  let V := (1+δ)*U
  have hUV : U ≤ V := by dsimp [V]; nlinarith only [mul_nonneg hδ.le h0]
  let E := C * Real.exp (κ/4*U)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hpoint : ∀ u ∈ Icc U V, max (f u) 0 ≤ max (g u) 0 + E := by
    intro u hu
    have h0u : 0 ≤ u := h0.trans hu.1
    have hrate : ε*u ≤ κ/4*U := by
      calc
        _ ≤ ε*V := mul_le_mul_of_nonneg_left hu.2 hε.le
        _ = _ := by
          dsimp [ε,V]
          field_simp [show 1+δ ≠ 0 by linarith]
    have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) hC
    dsimp only [E]
    linarith only [herr u h0u, hh]
  have hconst : IntegrableOn (fun _ : ℝ => E) (Icc U V) :=
    continuous_const.integrableOn_Icc
  have hi := setIntegral_mono_on (hf U V) ((hg U V).add hconst)
    measurableSet_Icc hpoint
  change (∫ u in Icc U V, max (f u) 0) ≤
    (∫ u in Icc U V, max (g u) 0 + E) at hi
  rw [integral_add (hg U V) hconst, setIntegral_const,
    Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hUV), smul_eq_mul] at hi
  have hlen : V-U = δ*U := by dsimp [V]; ring
  have hbudget : (V-U)*E ≤ Real.exp (κ/2*U) := by
    rw [hlen]
    calc
      _ = C*δ*U * Real.exp (κ/4*U) := by dsimp [E]; ring
      _ ≤ Real.exp (κ/4*U)*Real.exp (κ/4*U) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have ht2 : 2 ≤ Real.exp (κ/2*U) := by
    have hm := (div_le_iff₀ hk).mp hlarge
    linarith [Real.add_one_le_exp (κ/2*U)]
  change (∫ u in Icc U V, max (f u) 0) ≤ _
  change (∫ u in Icc U V, max (g u) 0) ≤ _ at hgU
  calc
    _ ≤ Real.exp (κ/2*U) + Real.exp (κ/2*U) := by
      linarith only [hi,hgU,hbudget]
    _ = 2 * Real.exp (κ/2*U) := by ring
    _ ≤ Real.exp (κ/2*U)*Real.exp (κ/2*U) :=
      mul_le_mul_of_nonneg_right ht2 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring


/-- The same heat factor used in the numerical cylinder is a scaled
Gamma integral, with its convergence included. -/
theorem heat_mellin_scaled {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t : ℝ => (Real.exp (-(a*t)) : ℂ)) s
      ((a:ℂ)^(-s) * Complex.Gamma s) := by
  let f : ℝ → ℂ := fun t => (Real.exp (-t) : ℂ)
  have h0 : MellinConvergent f s := by
    simpa only [MellinConvergent,f,smul_eq_mul,Complex.ofReal_exp,
      Complex.ofReal_neg,mul_comm] using Complex.GammaIntegral_convergent hs
  have hG : mellin f s = Complex.Gamma s := by
    rw [Complex.Gamma_eq_integral hs,Complex.GammaIntegral_eq_mellin]
  refine ⟨(MellinConvergent.comp_mul_left ha).mpr h0,?_⟩
  change mellin (fun t => f (a*t)) s = _
  rw [mellin_comp_mul_left f s ha,hG,smul_eq_mul]

/-- The heat-averaged dyadic shell has exactly the same Dirichlet atom,
times Gamma(s) and the usual dyadic multiplier numerator. -/
theorem heat_shell_mellin {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    HasMellin
      (fun t : ℝ => (Real.exp (-(a*t)) : ℂ) - (Real.exp (-(2*a*t)) : ℂ))
      s (Complex.Gamma s * (1-(2:ℂ)^(-s)) * (a:ℂ)^(-s)) := by
  have h1 := heat_mellin_scaled ha hs
  have h2 := heat_mellin_scaled (show 0 < 2*a by positivity) hs
  have h := hasMellin_sub h1.1 h2.1
  refine ⟨h.1,?_⟩
  rw [h.2,h1.2,h2.2]
  have hp : ((2*a:ℝ):ℂ)^(-s) = (2:ℂ)^(-s)*(a:ℂ)^(-s) := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using
      Complex.mul_cpow_ofReal_nonneg (show (0:ℝ) ≤ 2 by norm_num) ha.le (-s)
  rw [hp]
  ring

/-- Broad heat smoothing cannot kill any pole in the open right
half-plane merely by its Mellin multiplier. -/
theorem heat_multiplier_ne_zero {s : ℂ} (hs : 0 < s.re) :
    Complex.Gamma s * (1-(2:ℂ)^(-s)) ≠ 0 := by
  refine mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hs) ?_
  have hnorm : ‖(2:ℂ)^(-s)‖ < 1 := by
    change ‖((2:ℝ):ℂ)^(-s)‖ < 1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2),Complex.neg_re]
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (neg_lt_zero.mpr hs)
  intro h
  rw [← sub_eq_zero.mp h,norm_one] at hnorm
  exact (lt_irrefl _) hnorm

end
end CylinderSmoothing

#print axioms CylinderSmoothing.smooth_step_bounds
#print axioms CylinderSmoothing.smooth_weight_bounds
#print axioms CylinderSmoothing.smooth_weight_agrees
#print axioms CylinderSmoothing.band_card_bound
#print axioms CylinderSmoothing.sharp_smooth_error
#print axioms CylinderSmoothing.square_root_smoothing_error
#print axioms CylinderSmoothing.square_root_positive_transfer

#print axioms CylinderSmoothing.sharp_prime_to_smoothed_full
#print axioms CylinderSmoothing.normalized_full_transfer
#print axioms CylinderSmoothing.cofinal_area_transfer

#print axioms CylinderSmoothing.heat_mellin_scaled
#print axioms CylinderSmoothing.heat_shell_mellin
#print axioms CylinderSmoothing.heat_multiplier_ne_zero
