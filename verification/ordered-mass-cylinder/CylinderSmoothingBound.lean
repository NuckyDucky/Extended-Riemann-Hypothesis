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


/-- The real heat shell used in the numerical reports, at inverse cutoff t. -/
def heatShell (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-((n:ℝ)*t)) - Real.exp (-(2*(n:ℝ)*t))

def heatSeries (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑' n, b n * (heatShell n t : ℂ)

def heatAtom (b : ℕ → ℂ) (s : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (t:ℂ)^(s-1) * (b n * (heatShell n t : ℂ))

theorem heat_shell_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ heatShell n t := by
  unfold heatShell
  apply sub_nonneg.mpr
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg (Nat.cast_nonneg n) ht]

/-- Absolute convergence at each positive heat scale, for the
linear coefficient majorant already sufficient for von Mangoldt weights. -/
theorem heat_series_summable {b : ℕ → ℂ} {B t : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, ‖b n‖ ≤ B*(n:ℝ)) (ht : 0 < t) :
    Summable (fun n => b n * (heatShell n t : ℂ)) := by
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul 1 ht).mul_left B
  apply Summable.of_norm_bounded (g := fun (n : ℕ) => B*((n:ℝ)^1*Real.exp (-t*n))) hs
  intro n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heat_shell_nonneg n ht.le)]
  have hle : heatShell n t ≤ Real.exp (-t*n) := by
    unfold heatShell
    rw [show -t*(n:ℝ) = -((n:ℝ)*t) by ring]
    exact sub_le_self _ (Real.exp_pos _).le
  simpa only [pow_one, mul_assoc] using
    mul_le_mul (hb n) hle (heat_shell_nonneg n ht.le) (mul_nonneg hB (Nat.cast_nonneg n))

private theorem heat_atom_hasMellin (b : ℕ → ℂ) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    HasMellin (fun t => b n * (heatShell n t : ℂ)) s
      ((Complex.Gamma s * (1-(2:ℂ)^(-s))) * LSeries.term b s n) := by
  by_cases hn : n = 0
  · subst n
    simp [heatShell,HasMellin,MellinConvergent,mellin,LSeries.term_zero]
  have h := heat_shell_mellin (a := (n:ℝ)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hs
  have h' : HasMellin (fun t => (heatShell n t : ℂ)) s
      (Complex.Gamma s * (1-(2:ℂ)^(-s)) * (n:ℂ)^(-s)) := by
    simpa only [heatShell,Complex.ofReal_sub,Complex.ofReal_natCast] using h
  have hh := hasMellin_const_smul h'.1 (b n)
  refine ⟨?_,?_⟩
  · simpa only [smul_eq_mul] using hh.1
  · rw [LSeries.term_of_ne_zero hn,Complex.cpow_neg,div_eq_mul_inv]
    have he := hh.2
    simp only [smul_eq_mul,h'.2] at he
    rw [he]
    simp only [Complex.cpow_neg]
    ring

theorem heat_atom_integrable (b : ℕ → ℂ) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn (heatAtom b s n) (Ioi 0) := by
  change IntegrableOn (fun t : ℝ => (t:ℂ)^(s-1) * (b n * (heatShell n t : ℂ))) (Ioi 0)
  simpa only [MellinConvergent,smul_eq_mul] using
    (heat_atom_hasMellin b hs n).1

theorem heat_atom_integral (b : ℕ → ℂ) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), heatAtom b s n t) =
      (Complex.Gamma s * (1-(2:ℂ)^(-s))) * LSeries.term b s n := by
  simpa only [heatAtom,mellin,smul_eq_mul] using
    (heat_atom_hasMellin b hs n).2

/-- A summable majorant for the integrals of the absolute heat atoms,
at exactly the same real part as the input Dirichlet series. -/
theorem heat_atom_norm_integral (b : ℕ → ℂ) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), ‖heatAtom b s n t‖) =
      ‖Complex.Gamma (s.re:ℂ) * (1-(2:ℂ)^(-(s.re:ℂ)))‖ *
        ‖LSeries.term b s n‖ := by
  let c : ℕ → ℂ := fun i => (‖b i‖:ℂ)
  have hsr : 0 < (s.re:ℂ).re := by simpa only [Complex.ofReal_re] using hs
  have hEq : ∀ t ∈ Ioi (0:ℝ), ((‖heatAtom b s n t‖:ℝ):ℂ) =
      heatAtom c (s.re:ℂ) n t := by
    intro t ht
    have ht' : 0 < t := ht
    rw [heatAtom,heatAtom,norm_mul,norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht',Complex.sub_re,Complex.one_re,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (heat_shell_nonneg n ht'.le)]
    simp only [c,Complex.ofReal_mul,Complex.ofReal_cpow ht'.le,
      Complex.ofReal_sub,Complex.ofReal_one]
  have hInt : Complex.ofReal (∫ t in Ioi (0:ℝ), ‖heatAtom b s n t‖) =
      (∫ t in Ioi (0:ℝ), heatAtom c (s.re:ℂ) n t) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi hEq
  rw [heat_atom_integral c hsr] at hInt
  have hNorm := congrArg norm hInt
  rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun t => norm_nonneg (heatAtom b s n t))),
    norm_mul] at hNorm
  have hTerm : ‖LSeries.term c (s.re:ℂ) n‖ = ‖LSeries.term b s n‖ := by
    simp only [LSeries.norm_term_eq,c,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),Complex.ofReal_re]
  rw [hTerm] at hNorm
  exact hNorm

/-- Exchange the complete infinite heat series with the Mellin integral.
No finite truncation or unverified numerical tail is assumed. -/
theorem heat_series_mellin_of_hasSum {b : ℕ → ℂ} {s F : ℂ} (hs : 0 < s.re)
    (hF : LSeriesHasSum b s F) :
    mellin (heatSeries b) s = (Complex.Gamma s * (1-(2:ℂ)^(-s))) * F := by
  have hnorm : Summable (fun n : ℕ => ∫ t in Ioi (0:ℝ), ‖heatAtom b s n t‖) := by
    simp_rw [heat_atom_norm_integral b hs]
    exact hF.LSeriesSummable.norm.mul_left _
  have hpoint : ∀ t : ℝ, (t:ℂ)^(s-1) • heatSeries b t = ∑' n, heatAtom b s n t := by
    intro t
    simp only [heatSeries,heatAtom,smul_eq_mul,tsum_mul_left]
  unfold mellin
  simp_rw [hpoint]
  rw [← integral_tsum_of_summable_integral_norm (heat_atom_integrable b hs) hnorm]
  simp_rw [heat_atom_integral b hs,tsum_mul_left,hF.tsum_eq]

theorem heat_multiplier_analyticAt {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (fun z => Complex.Gamma z * (1-(2:ℂ)^(-z))) s := by
  have hG : AnalyticAt ℂ Complex.Gamma s := by
    apply DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re})
    · intro z hz
      exact (Complex.differentiableAt_Gamma z (fun n h => by
        change 0 < z.re at hz
        rw [h,Complex.neg_re,Complex.natCast_re] at hz
        exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hz)).differentiableWithinAt
    · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show s ∈ {z : ℂ | 0 < z.re} from hs)
  have hp : Differentiable ℂ (fun z : ℂ => (2:ℂ)^(-z)) :=
    differentiable_neg.const_cpow (Or.inl (by norm_num))
  exact hG.mul (analyticAt_const.sub (hp.analyticAt s))

/-- At a real spectral input the heat multiplier is real and positive,
as required by the historical one-sided Landau receiver. -/
theorem heat_multiplier_positive_real {s : ℂ} (hs : 0 < s.re) (hi : s.im = 0) :
    0 < (Complex.Gamma s * (1-(2:ℂ)^(-s))).re ∧
      (Complex.Gamma s * (1-(2:ℂ)^(-s))).im = 0 := by
  have he : (s.re:ℂ) = s := Complex.ext (by simp) (by simpa using hi.symm)
  have hp : (2:ℝ)^(-s.re) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (neg_lt_zero.mpr hs)
  have hcoe : ((Real.Gamma s.re * (1-(2:ℝ)^(-s.re)):ℝ):ℂ) =
      Complex.Gamma s * (1-(2:ℂ)^(-s)) := by
    simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_cpow (by norm_num : (0:ℝ) ≤ 2),Complex.ofReal_ofNat,
      Complex.ofReal_neg,← Complex.Gamma_ofReal,he]
  rw [← hcoe,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨mul_pos (Real.Gamma_pos_of_pos hs) (sub_pos.mpr hp),rfl⟩

open scoped Topology

/-- The actual historical simple-pole form is preserved after multiplying
by the heat factor and subtracting a holomorphic cutoff correction.
The principal part of the relative logarithmic derivative is an explicit
input supplied by DyadicPrimeWindow.logDeriv_principal_part. -/
theorem heat_preserves_principal_part {F R Q : ℂ → ℂ} {ρ : ℂ} {m : ℕ}
    (hρ : 0 < ρ.re) (hm : 0 < m) (hR : AnalyticAt ℂ R ρ)
    (hQ : AnalyticAt ℂ Q ρ)
    (hLoc : ∀ᶠ s in 𝓝[≠] ρ, F s = (m:ℂ)/(s-ρ)+R s) :
    let M := fun s : ℂ => Complex.Gamma s * (1-(2:ℂ)^(-s))
    let c := (m:ℂ)*M ρ
    c ≠ 0 ∧ (ρ.im = 0 → 0 < c.re ∧ c.im = 0) ∧
      ∃ W : ℂ → ℂ, AnalyticAt ℂ W ρ ∧
        ∀ᶠ s in 𝓝[≠] ρ, M s * F s - Q s = c/(s-ρ)+W s := by
  dsimp only
  let M := fun s : ℂ => Complex.Gamma s * (1-(2:ℂ)^(-s))
  have hM : AnalyticAt ℂ M ρ := heat_multiplier_analyticAt hρ
  have hD : AnalyticAt ℂ (dslope M ρ) ρ := by
    obtain ⟨_,hp⟩ := hM
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  change (m:ℂ)*M ρ ≠ 0 ∧
    (ρ.im = 0 → 0 < ((m:ℂ)*M ρ).re ∧ ((m:ℂ)*M ρ).im = 0) ∧
    ∃ W : ℂ → ℂ, AnalyticAt ℂ W ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ, M s*F s-Q s = ((m:ℂ)*M ρ)/(s-ρ)+W s
  refine ⟨mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (heat_multiplier_ne_zero hρ), ?_,
    fun s => dslope M ρ s * (m:ℂ) + M s * R s - Q s,
    ((hD.mul analyticAt_const).add (hM.mul hR)).sub hQ,?_⟩
  · intro hi
    obtain ⟨hr,hIm⟩ := heat_multiplier_positive_real hρ hi
    change 0 < (M ρ).re at hr
    change (M ρ).im = 0 at hIm
    simp only [Complex.mul_re,Complex.mul_im,Complex.natCast_re,
      Complex.natCast_im,hIm,mul_zero,zero_mul,sub_zero,add_zero]
    exact ⟨mul_pos (Nat.cast_pos.mpr hm) hr,True.intro⟩
  · filter_upwards [hLoc,self_mem_nhdsWithin] with s hs hne
    change s ≠ ρ at hne
    rw [hs,dslope_of_ne _ hne,slope_def_field]
    ring


/-- The actual infinite heat reading is measurable. -/
theorem heat_series_measurable (b : ℕ → ℂ) : Measurable (heatSeries b) := by
  unfold heatSeries
  apply Measurable.tsum
  intro n
  unfold heatShell
  fun_prop

/-- At inverse cutoff t >= 1 the heat reading decays exponentially.
The bound uses all coefficients, and is uniform in the heat scale. -/
theorem heat_series_large_bound {b : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, ‖b n‖ ≤ B*(n:ℝ)) :
    ∃ C ≥ (0:ℝ), ∀ t ≥ (1:ℝ), ‖heatSeries b t‖ ≤ C*Real.exp (-(1/2:ℝ)*t) := by
  let v : ℕ → ℝ := fun n => B*(n:ℝ)*Real.exp (-(1/2:ℝ)*n)
  have hv : Summable v := by
    simpa only [v,pow_one,mul_assoc] using
      (Real.summable_pow_mul_exp_neg_nat_mul 1 (by norm_num : (0:ℝ)<1/2)).mul_left B
  have hv0 : ∀ n, 0 ≤ v n := by
    intro n
    dsimp [v]
    positivity
  refine ⟨∑' n, v n, tsum_nonneg hv0,?_⟩
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hS := heat_series_summable hB hb ht0
  unfold heatSeries
  calc
    _ ≤ ∑' n, ‖b n * (heatShell n t : ℂ)‖ := norm_tsum_le_tsum_norm hS.norm
    _ ≤ ∑' n, v n * Real.exp (-(1/2:ℝ)*t) := by
      apply hS.norm.tsum_le_tsum _ (hv.mul_right _)
      intro n
      by_cases hn : n=0
      · subst n
        simp [v,heatShell]
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hprod := mul_nonneg (sub_nonneg.mpr hn1) (sub_nonneg.mpr ht)
      have hle : -((n:ℝ)*t) ≤ -(1/2:ℝ)*(n:ℝ) + -(1/2:ℝ)*t := by
        nlinarith
      have hh : heatShell n t ≤ Real.exp (-((n:ℝ)*t)) := by
        unfold heatShell
        exact sub_le_self _ (Real.exp_pos _).le
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (heat_shell_nonneg n ht0.le)]
      calc
        _ ≤ (B*(n:ℝ))*Real.exp (-((n:ℝ)*t)) :=
          mul_le_mul (hb n) hh (heat_shell_nonneg n ht0.le) (by positivity)
        _ ≤ (B*(n:ℝ))*Real.exp (-(1/2:ℝ)*(n:ℝ)+ -(1/2:ℝ)*t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
        _ = _ := by rw [Real.exp_add]; simp only [v,mul_assoc]
    _ = _ := by rw [tsum_mul_right]

/-- The omitted inverse-cutoff range for the one-sided log-Laplace reading. -/
def heatCutoff (b : ℕ → ℂ) : ℝ → ℂ := (Ici (1:ℝ)).indicator (heatSeries b)

def heatCutoffCorrection (b : ℕ → ℂ) : ℂ → ℂ := mellin (heatCutoff b)

/-- The t >= 1 part is entire. In particular it cannot cancel a pole
of the logarithmic derivative in the right half-plane. -/
theorem heat_cutoff_entire {b : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, ‖b n‖ ≤ B*(n:ℝ)) : Differentiable ℂ (heatCutoffCorrection b) := by
  obtain ⟨C,hC,hdecay⟩ := heat_series_large_bound hB hb
  have hmeas : Measurable (heatCutoff b) :=
    (heat_series_measurable b).indicator measurableSet_Ici
  have hbound : ∀ t : ℝ, ‖heatCutoff b t‖ ≤ C*Real.exp (-(1/2:ℝ)*t) := by
    intro t
    by_cases ht : 1 ≤ t
    · simpa only [heatCutoff,indicator_of_mem (show t ∈ Ici (1:ℝ) from ht)] using hdecay t ht
    · rw [heatCutoff,indicator_of_notMem (show t ∉ Ici (1:ℝ) from ht),norm_zero]
      positivity
  have hlocal : LocallyIntegrableOn (heatCutoff b) (Ioi (0:ℝ)) := by
    have hI : IntegrableOn (fun t : ℝ => C*Real.exp (-(1/2:ℝ)*t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ)<0) 0).const_mul C
    have hJ : IntegrableOn (heatCutoff b) (Ioi (0:ℝ)) :=
      hI.mono' hmeas.aestronglyMeasurable (Eventually.of_forall hbound)
    exact IntegrableOn.locallyIntegrableOn hJ
  intro s
  have htop : Asymptotics.IsBigO atTop (heatCutoff b) (fun t : ℝ => Real.exp (-(1/2:ℝ)*t)) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact hbound t
  have hbot : Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (heatCutoff b)
      (fun t : ℝ => t ^ (-(s.re-1))) := by
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht
    have hlt : t < (1:ℝ) := ht
    have hn : t ∉ Ici (1:ℝ) := fun hm => (not_le_of_gt hlt) (mem_Ici.mp hm)
    rw [heatCutoff,indicator_of_notMem hn,norm_zero,zero_mul]
  exact mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0:ℝ)<1/2)
    hlocal htop hbot (by linarith : s.re-1 < s.re)

theorem heat_cutoff_analyticAt {b : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, ‖b n‖ ≤ B*(n:ℝ)) (s : ℂ) :
    AnalyticAt ℂ (heatCutoffCorrection b) s :=
  (heat_cutoff_entire hB hb).analyticAt s


/-- Absolute integrability of the full Mellin integrand, using the
already verified integrated norm of each heat atom. -/
theorem heat_series_mellin_convergent {b : ℕ → ℂ} {s : ℂ}
    (hs : 0 < s.re) (hF : LSeriesSummable b s) :
    MellinConvergent (heatSeries b) s := by
  have hnorm : Summable (fun n : ℕ => ∫ t in Ioi (0:ℝ), ‖heatAtom b s n t‖) := by
    simp_rw [heat_atom_norm_integral b hs]
    exact hF.norm.mul_left _
  have hInt (n : ℕ) := heat_atom_integrable b hs n
  have hpoint (t : ℝ) :
      (t:ℂ)^(s-1) • heatSeries b t = ∑' n, heatAtom b s n t := by
    simp only [heatSeries,heatAtom,smul_eq_mul,tsum_mul_left]
  have hMass (n : ℕ) : (∫⁻ t in Ioi (0:ℝ), ‖heatAtom b s n t‖ₑ) =
      ‖∫ t in Ioi (0:ℝ), ‖heatAtom b s n t‖‖ₑ := by
    simp only [enorm_eq_nnnorm]
    rw [lintegral_coe_eq_integral _ (hInt n).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg (fun t => norm_nonneg (heatAtom b s n t)))]
    simp only [coe_nnnorm]
  have hFinite : (∑' n : ℕ, ∫⁻ t in Ioi (0:ℝ), ‖heatAtom b s n t‖ₑ) ≠ ⊤ := by
    simp_rw [hMass]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hnorm.abs
  unfold MellinConvergent
  refine ⟨?_,?_⟩
  · have hpow : ContinuousOn (fun t : ℝ => (t:ℂ)^(s-1)) (Ioi 0) :=
      continuousOn_of_forall_continuousAt fun t ht =>
        Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
    exact (hpow.aestronglyMeasurable measurableSet_Ioi).smul
      (heat_series_measurable b).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_enorm]
    simp_rw [hpoint]
    calc
      _ ≤ ∫⁻ t in Ioi (0:ℝ), ∑' n, ‖heatAtom b s n t‖ₑ :=
        lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)
      _ = _ := lintegral_tsum fun n => (hInt n).1.enorm
      _ < ⊤ := lt_top_iff_ne_top.mpr hFinite

/-- Exact split of the whole Mellin integral at inverse cutoff one.
The correction is the already verified entire function. -/
theorem heat_mellin_below_one {b : ℕ → ℂ} {s F : ℂ} (hs : 0 < s.re)
    (hF : LSeriesHasSum b s F) :
    (∫ t in Ioo (0:ℝ) 1, (t:ℂ)^(s-1) • heatSeries b t) =
      Complex.Gamma s * (1-(2:ℂ)^(-s)) * F - heatCutoffCorrection b s := by
  let f : ℝ → ℂ := fun t => (t:ℂ)^(s-1) • heatSeries b t
  have hInt : IntegrableOn f (Ioi 0) :=
    heat_series_mellin_convergent hs hF.LSeriesSummable
  have hsub : Ici (1:ℝ) ⊆ Ioi 0 := fun _ ht =>
    Set.mem_Ioi.mpr (zero_lt_one.trans_le (Set.mem_Ici.mp ht))
  have hdisj : Disjoint (Ioo (0:ℝ) 1) (Ici 1) :=
    Set.disjoint_left.mpr fun _ ht hu => (not_le_of_gt ht.2) hu
  have hunion : Set.Ioo (0:ℝ) 1 ∪ Set.Ici 1 = Set.Ioi (0:ℝ) := by
    ext t
    change (0 < t ∧ t < 1) ∨ 1 ≤ t ↔ 0 < t
    constructor
    · rintro (h|h)
      · exact h.1
      · linarith
    · intro ht
      rcases lt_or_ge t 1 with h|h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr h
  have hsplit := setIntegral_union hdisj measurableSet_Ici
    (hInt.mono_set Ioo_subset_Ioi_self) (hInt.mono_set hsub)
  rw [hunion] at hsplit
  have hcut : heatCutoffCorrection b s = ∫ t in Ici (1:ℝ), f t := by
    unfold heatCutoffCorrection mellin
    have he : (fun t : ℝ => (t:ℂ)^(s-1) • heatCutoff b t) =
        (Ici (1:ℝ)).indicator f := by
      funext t
      by_cases ht : t ∈ Ici (1:ℝ) <;> simp [heatCutoff,ht,f]
    rw [he,setIntegral_indicator measurableSet_Ici,inter_eq_right.mpr hsub]
  have hM := heat_series_mellin_of_hasSum hs hF
  change (∫ t in Ioi (0:ℝ), f t) = _ at hM
  change (∫ t in Ioo (0:ℝ) 1, f t) = _
  rw [hcut,← hM,hsplit,add_sub_cancel_right]

/-- The inverse exponential sends positive log cutoffs onto (0,1). -/
theorem heat_inverse_log_image :
    (fun u : ℝ => Real.exp (-u)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
  · intro ht
    refine ⟨-Real.log t,?_,?_⟩
    · exact neg_pos.mpr (Real.log_neg ht.1 ht.2)
    · simp only [neg_neg,Real.exp_log ht.1]

/-- The one-sided log-Laplace transform of the complete heat cylinder.
At s = z + 1/2 the integrand is the normalized heat reading times
exp(-z*u), exactly the receiver's shifted spectral input. -/
theorem heat_log_laplace_of_hasSum {b : ℕ → ℂ} {s F : ℂ}
    (hs : 0 < s.re) (hF : LSeriesHasSum b s F) :
    (∫ u in Ioi (0:ℝ), heatSeries b (Real.exp (-u)) *
        Complex.exp (-s*(u:ℂ))) =
      Complex.Gamma s * (1-(2:ℂ)^(-s)) * F - heatCutoffCorrection b s := by
  let f : ℝ → ℂ := fun t => (t:ℂ)^(s-1) • heatSeries b t
  have hder (u : ℝ) : HasDerivAt (fun v : ℝ => Real.exp (-v))
      (-Real.exp (-u)) u := by
    simpa only [Pi.neg_apply,id_eq,mul_neg,mul_one] using ((hasDerivAt_id u).neg.exp)
  have hinj : Set.InjOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := by
    intro u _ v _ h
    exact neg_injective (Real.exp_injective h)
  have hchange := integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioi (a := (0:ℝ))) (fun u _ => (hder u).hasDerivWithinAt) hinj f
  rw [heat_inverse_log_image] at hchange
  rw [← heat_mellin_below_one hs hF]
  change _ = ∫ t in Ioo (0:ℝ) 1, f t
  rw [hchange]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only [f]
  rw [abs_neg,abs_of_pos (Real.exp_pos _),Complex.real_smul,smul_eq_mul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp,
    Complex.ofReal_exp,Complex.ofReal_neg]
  rw [← mul_assoc,← Complex.exp_add,mul_comm]
  congr 1
  ring


/-- A uniform quadratic majorant for exponential heat weights. -/
theorem heat_exp_quadratic {y : ℝ} (hy : 0 ≤ y) :
    y^2 * Real.exp (-y) ≤ 4 := by
  have h : y/2 ≤ Real.exp (y/2) := by
    linarith [Real.add_one_le_exp (y/2)]
  have hsq : (y/2)^2 ≤ Real.exp y := by
    calc
      _ ≤ Real.exp (y/2) * Real.exp (y/2) := by
        rw [pow_two]
        exact mul_le_mul h h (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hm := mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg (-y))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
  calc
    _ = 4*((y/2)^2 * Real.exp (-y)) := by ring
    _ ≤ _ := by linarith only [hm]

/-- The actual signed heat series has the growth required by the historical
Landau receiver, using absolute convergence of the Dirichlet series at two. -/
theorem heat_series_bound_at_two {b : ℕ → ℂ} {B t : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, ‖b n‖ ≤ B*(n:ℝ)) (ht : 0 < t)
    (hF : LSeriesSummable b 2) :
    ‖heatSeries b t‖ ≤ (4/t^2) * ∑' n, ‖LSeries.term b 2 n‖ := by
  let A : ℕ → ℝ := fun n => ‖LSeries.term b 2 n‖
  have hA : Summable A := hF.norm
  have hS := heat_series_summable hB hb ht
  unfold heatSeries
  calc
    _ ≤ ∑' n, ‖b n * (heatShell n t : ℂ)‖ := norm_tsum_le_tsum_norm hS.norm
    _ ≤ ∑' n, (4/t^2)*A n := by
      apply hS.norm.tsum_le_tsum _ (hA.mul_left _)
      intro n
      by_cases hn : n=0
      · subst n
        simp [A,heatShell]
      have hnpos : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hden : A n = ‖b n‖/(n:ℝ)^2 := by
        norm_num [A,LSeries.norm_term_eq,hn,Real.rpow_two]
      have hle : heatShell n t ≤ Real.exp (-((n:ℝ)*t)) := by
        unfold heatShell
        exact sub_le_self _ (Real.exp_pos _).le
      have hq : (n:ℝ)^2 * Real.exp (-((n:ℝ)*t)) ≤ 4/t^2 := by
        apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
        calc
          _ = ((n:ℝ)*t)^2 * Real.exp (-((n:ℝ)*t)) := by ring
          _ ≤ 4 := heat_exp_quadratic (mul_nonneg hnpos.le ht.le)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (heat_shell_nonneg n ht.le)]
      calc
        _ ≤ ‖b n‖*Real.exp (-((n:ℝ)*t)) :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        _ = A n * ((n:ℝ)^2 * Real.exp (-((n:ℝ)*t))) := by
          rw [hden,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 hnpos.ne')]
        _ ≤ A n * (4/t^2) :=
          mul_le_mul_of_nonneg_left hq (norm_nonneg _)
        _ = _ := mul_comm _ _
    _ = _ := by rw [tsum_mul_left]

/-- Real coefficients give a real-valued infinite reading at every scale. -/
theorem heat_series_real (b : ℕ → ℝ) (t : ℝ) :
    ((heatSeries (fun n => (b n:ℂ)) t).re:ℂ) =
      heatSeries (fun n => (b n:ℂ)) t := by
  have h : heatSeries (fun n => (b n:ℂ)) t =
      ((∑' n, b n * heatShell n t : ℝ):ℂ) := by
    simp only [heatSeries,Complex.ofReal_tsum,Complex.ofReal_mul]
  rw [h,Complex.ofReal_re]

/-- The normalized heat cylinder in exactly the receiver's real log coordinate. -/
def logHeat (b : ℕ → ℝ) (u : ℝ) : ℝ :=
  (heatSeries (fun n => (b n:ℂ)) (Real.exp (-u))).re * Real.exp (-u/2)

theorem log_heat_measurable (b : ℕ → ℝ) : Measurable (logHeat b) := by
  unfold logHeat
  exact (Complex.continuous_re.measurable.comp
    ((heat_series_measurable _).comp (by fun_prop))).mul (by fun_prop)

theorem log_heat_growth {b : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, ‖(b n:ℂ)‖ ≤ B*(n:ℝ))
    (hF : LSeriesSummable (fun n => (b n:ℂ)) 2) :
    ∃ C : ℝ, ∀ u ≥ (0:ℝ), |logHeat b u| ≤ C * Real.exp (2*u) := by
  let C : ℝ := ∑' n, ‖LSeries.term (fun n => (b n:ℂ)) 2 n‖
  refine ⟨4*C,?_⟩
  intro u hu
  have he : 4/(Real.exp (-u))^2 = 4*Real.exp (2*u) := by
    rw [Real.exp_neg,inv_pow,div_inv_eq_mul,pow_two,← Real.exp_add,two_mul]
  have hnorm := heat_series_bound_at_two hB hb (Real.exp_pos (-u)) hF
  have hsmall : Real.exp (-u/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc
    _ ≤ ‖heatSeries (fun n => (b n:ℂ)) (Real.exp (-u))‖ := by
      unfold logHeat
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) hsmall).trans
        (Complex.abs_re_le_norm _)
    _ ≤ (4/(Real.exp (-u))^2) * C := hnorm
    _ = _ := by rw [he]; ring

/-- Shift by one half and retain the entire correction. -/
theorem log_heat_laplace_of_hasSum {b : ℕ → ℝ} {z F : ℂ}
    (hs : 0 < (z+(1/2:ℂ)).re)
    (hF : LSeriesHasSum (fun n => (b n:ℂ)) (z+(1/2:ℂ)) F) :
    (∫ u in Set.Ioi (0:ℝ), (logHeat b u:ℂ) * Complex.exp (-z*(u:ℂ))) =
      Complex.Gamma (z+(1/2:ℂ)) * (1-(2:ℂ)^(-(z+(1/2:ℂ)))) * F -
        heatCutoffCorrection (fun n => (b n:ℂ)) (z+(1/2:ℂ)) := by
  rw [← heat_log_laplace_of_hasSum hs hF]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  change ((((heatSeries (fun n => (b n:ℂ)) (Real.exp (-u))).re *
      Real.exp (-u/2) : ℝ):ℂ) * Complex.exp (-z*(u:ℂ))) =
      heatSeries (fun n => (b n:ℂ)) (Real.exp (-u)) *
        Complex.exp (-(z+(1/2:ℂ))*(u:ℂ))
  rw [Complex.ofReal_mul,heat_series_real,Complex.ofReal_exp,mul_assoc,← Complex.exp_add]
  have he : ((-u/2:ℝ):ℂ) + -z*(u:ℂ) = -(z+(1/2:ℂ))*(u:ℂ) := by
    push_cast
    ring
  rw [he]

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

#print axioms CylinderSmoothing.heat_shell_nonneg
#print axioms CylinderSmoothing.heat_series_summable
#print axioms CylinderSmoothing.heat_atom_integrable
#print axioms CylinderSmoothing.heat_atom_integral
#print axioms CylinderSmoothing.heat_atom_norm_integral
#print axioms CylinderSmoothing.heat_series_mellin_of_hasSum
#print axioms CylinderSmoothing.heat_multiplier_analyticAt
#print axioms CylinderSmoothing.heat_multiplier_positive_real
#print axioms CylinderSmoothing.heat_preserves_principal_part

#print axioms CylinderSmoothing.heat_series_measurable
#print axioms CylinderSmoothing.heat_series_large_bound
#print axioms CylinderSmoothing.heat_cutoff_entire
#print axioms CylinderSmoothing.heat_cutoff_analyticAt

#print axioms CylinderSmoothing.heat_series_mellin_convergent
#print axioms CylinderSmoothing.heat_mellin_below_one
#print axioms CylinderSmoothing.heat_inverse_log_image
#print axioms CylinderSmoothing.heat_log_laplace_of_hasSum

#print axioms CylinderSmoothing.heat_exp_quadratic
#print axioms CylinderSmoothing.heat_series_bound_at_two
#print axioms CylinderSmoothing.heat_series_real
#print axioms CylinderSmoothing.log_heat_measurable
#print axioms CylinderSmoothing.log_heat_growth
#print axioms CylinderSmoothing.log_heat_laplace_of_hasSum
