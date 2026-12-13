import OrbitPhysical
import OrbitIntegerMesh
import OrbitThirdRates

/-!
# Simultaneous regularity down to the third physical power

The proof adapts OrbitDenseRound.capture and OrbitPhysical.rounded.
Ordinary integer nodes below the prime window let the core trim shrink
only as the inverse fifth power of the sampling mass, times a fixed
factor in the narrow base. This makes the stronger physical buffer
available at J = 3 as well.
-/

namespace FieldTarget.OrbitThird

open Real Finset Filter OrbitRescale
open scoped ComplexConjugate
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

theorem room {A J t : ℕ} (ha : 12 ≤ A) (hJ : 3 ≤ J) (ht : 2 ≤ t) :
    let M := t ^ exponent A J
    OrbitPhysical.Room t ((t ^ A) ^ J) M (M ^ 2 * t ^ 60) (1 / ((M : ℝ) ^ 5 * t ^ 120)) := by
  have hx := OrbitRescale.split (show 2 ≤ A by omega) J
  have hj := Nat.mul_le_mul_left A hJ
  have hc : exponent A J * 2 + 60 ≤ A * J * 100 := by omega
  have hb : exponent A J * 5 + 121 < A * J * 100 := by omega
  have ht0 : 0 < t := by omega
  have ht1 : 1 < (t : ℝ) := by exact_mod_cast (show 1 < t from ht)
  intro M
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right ht0 (by omega : A * J ≤ exponent A J)
  · unfold M
    rw [← pow_mul t (exponent A J) 2, ← pow_add, ← pow_mul t A J, ← pow_mul]
    exact Nat.pow_le_pow_right ht0 hc
  · unfold M
    rw [one_div_mul_one_div, ← pow_mul t A J, Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_succ]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ ht1 hb)

theorem capture {q b m M₀ N : ℕ} {δ δ₀ θ ε : ℝ} (hq : 2 ≤ q)
    (h : OrbitDenseRates.Bounds q b m (Xval b m/(b:ℝ)^2) (Xval b m*(b:ℝ)^2) N δ₀ θ ε)
    (trim : OrbitThirdRates.Trim q b m (Xval b m/(b:ℝ)^2) (Xval b m*(b:ℝ)^2) N δ)
    (hr : OrbitPhysical.Room b M₀ m N δ)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z) (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z+k*log q) ≤ 1)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p, w p ≤ log p.val / p.val) :
    ∃ L core, RegularL b m q L core ∧ RegularL b M₀ q L core ∧ L.card = N ∧ core.card = N ∧
      core.logLength = log q - N*(2*δ) ∧
      ∀ s : ℝ, s ∈ Set.Icc (1/(b:ℝ)) b →
      (∑' p, w p * if |log p.val - log (Xval b m) + log s| ≤ log b / 2
        then W (log p.val - log (Xval b m) + log s) else 0) ≤
      core.weight (s / Xval b m) w + 2*ε := by
  let X := Xval b m
  let U := X*(b:ℝ)^2
  let A := X/(b:ℝ)^2
  let x (p : Nat.Primes) := log p.val - log X
  let M := log U / A
  have hb := zero_lt_one.trans h.b_gt
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hX : 0 < X := mul_pos (pow_pos h.m_pos _) (pow_pos hb _)
  have hu : 0 < U := mul_pos hX (by positivity)
  have ha : 0 < A := h.l_pos
  have hM : 0 ≤ M := (div_pos h.z_pos ha).le
  obtain ⟨P,pc,_,mem⟩ := OrbitWindow.interval ha hu
  have hp : ∀ p ∈ P, A ≤ (p.val:ℝ) ∧ (p.val:ℝ) ≤ U :=
    fun p h₀ => (mem p).mp h₀
  have hsep (p) (hp' : p ∈ P) (r) (hr : r ∈ P) (hne : p ≠ r) :
      1/U ≤ |x p - x r| := by
    unfold x
    rw [sub_sub_sub_cancel_right]
    exact SquareSeparation.integer_gap p.property.pos r.property.pos
      (hp p hp').2 (hp r hr).2 (fun e => hne (Nat.Primes.coe_nat_injective e))
  obtain ⟨g,free⟩ := OrbitIntegerMesh.make hq h.b_gt.le h.n_pos hu trim.gap
  have bulk := OrbitDenseExposure.single (free P X fun p hp' =>
    ⟨trim.nodes.trans_le (hp _ hp').1,(hp _ hp').2⟩)
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 0 < N by exact_mod_cast h.n_pos)
  have budget₀ := OrbitThirdRates.single h (by exact_mod_cast (show 1 < q from hq)) hn hu
  have hmax (p) (hp' : p ∈ P) : w p ∈ Set.Icc 0 M :=
    ⟨hw p,(hw' p).trans (OrbitWeights.point ha (le_refl (log U)) h.z_pos (hp p hp'))⟩
  have htail := OrbitWeights.tail ha (le_refl (log U)) h.z_pos hw hw' hp
  have hB := log_pos (by exact_mod_cast hq : 1 < (q:ℝ))
  have hv := mul_le_mul_of_nonneg_left htail
    (by positivity : 0 ≤ 2*(log q/N)*U + 1)
  obtain ⟨a,bounds,read⟩ := OrbitDenseSample.simultaneous g P x w W hW hlip hprob
    hM hmax h.window bulk trim.pos h.angle hu hsep hv pc h.events
  obtain ⟨L,core,hl,hphys,readCore,lc,cc,size⟩ :=
    OrbitPhysical.pair hb hq0 g bounds hr trim.pos trim.small trim.loss
  have mass : ∑ p ∈ P, w p ≤ U * M := by
    have hv := sum_le_card_nsmul P w M (fun p hp' => (hmax p hp').2)
    rw [nsmul_eq_mul] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right pc hM)
  have budget : 1*M + (∑ p ∈ P, w p)*(log q/N) ≤ ε := by
    rw [one_mul]
    refine le_trans ?_ budget₀
    rw [← mul_assoc U M]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right mass
      (div_nonneg g.period_pos.le (Nat.cast_nonneg _)))
  refine ⟨L,core,hl,hphys,lc,cc,size,fun s hs => ?_⟩
  have hs0 := lt_of_lt_of_le (by positivity) hs.1
  have ht : |log s| ≤ log b := by
    have h1 := log_le_log (by positivity) hs.1
    rw [one_div,log_inv] at h1
    exact abs_le.mpr ⟨h1,log_le_log hs0 hs.2⟩
  rw [tsum_eq_sum (s := P)]
  · have h' := (read (log s)).trans
      (add_le_add (add_le_add (OrbitTransfer.below trim.pos readCore P hw hs0 hX) le_rfl) budget)
    exact h'.trans_eq (by unfold X; ring)
  · intro p hp'
    rw [ite_eq_right, mul_zero]
    exact fun hh => hp' ((mem p).mpr
      (OrbitWindow.support (by exact_mod_cast p.property.pos) hX h.b_gt ht hh).2)

/-- One pair captures the smoothed excess at the narrow scale and
simultaneously satisfies all the physical fundamental-band conditions. -/
theorem uniform {q A J : ℕ} (hq : 2 ≤ q) (ha : 12 ≤ A) (hJ : 3 ≤ J) :
    ∀ᶠ t : ℕ in atTop,
      let M := t ^ exponent A J
      ∀ (H : Band) (d : ℕ) (w : Nat.Primes → ℝ),
        H.carrier ⊆ Set.Icc (1 / (t : ℝ)) t →
        (∀ p, 0 ≤ w p) → (∀ p, w p ≤ log p.val / p.val) →
        Smoothed t M q H d w →
        ∃ L core, RegularL t M q L core ∧ RegularL (t^A) ((t^A)^J) q L core ∧
          BandExcess t M q H core d w := by
  have ha' : 2 ≤ A := by omega
  have hbig : 320 ≤ exponent A J := by rw [OrbitRescale.split ha']; omega
  have hlog : Tendsto (fun t : ℕ => log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [OrbitDenseRates.eventual (by exact_mod_cast hq : 2 ≤ (q:ℝ)) (OrbitRescale.pos (J := J) ha'),
    eventually_ge_atTop 2, hlog.eventually (eventually_ge_atTop 10)] with t h ht hlarge
  intro M H d w hH hw hw' hsm
  obtain ⟨W,hW,hlip,hprob,hread⟩ := hsm
  have hmass : 320 * log t ≤ log (M : ℝ) := by
    unfold M
    rw [Nat.cast_pow, log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbig) (log_pos h.b_gt).le
  have htrim := OrbitThirdRates.trim (by exact_mod_cast hq : 2 ≤ (q : ℝ))
    h.b_gt h.m_pos h.window hlarge hmass
  have hN : (((M^2*t^60:ℕ)):ℝ) = (M:ℝ)^2 * (t:ℝ)^60 := by norm_cast
  rw [← hN] at htrim
  obtain ⟨L,core,hreg,hm,_,_,_,hcap⟩ :=
    capture hq h htrim (room ha hJ ht) W hW hlip hprob w hw hw'
  refine ⟨L,core,hreg,⟨hm.subset.trans (window ha' (by omega)),hm.card_le,
    hm.fundamental,hm.core_subset,hm.buffer,hm.core_length⟩,fun s hs => ?_⟩
  have hs' := (hread s hs).trans (hcap s (hH hs))
  have slack := h.slack
  linarith only [hs',slack]

variable {A : ℕ}
variable {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ}
  {d : ℕ} {ρ : ℂ}

theorem rounded
    (hexp : Gaussian.Explicit w r)
    (hmain : ∀ g, r g 1 = 1 / (d : ℂ))
    (hconj : ∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z))
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hρ₁ : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0)
    (ha : 12 ≤ A) (hcut : ∀ J : ℕ, 1/2 + 51/(2*(exponent A J : ℝ)+100) < ρ.re)
    (hw : ∀ g p, 0 ≤ w g p) (hw' : ∀ g p, w g p ≤ log p.val / p.val)
    (J q : ℕ) (hJ : 3 ≤ J) (hq : 1 < q) :
    ∃ g c, 0 < c ∧ ∀ᶠ t : ℕ in atTop,
      let m' := t ^ exponent A J
      ∃ H L core, RegularH t m' c H ∧ RegularL t m' q L core ∧
        BandExcess t m' q H core d (w g) ∧
        RegularH (t^A) ((t^A)^J) (c / exponent A J) H ∧
        RegularL (t^A) ((t^A)^J) q L core ∧
        ∀ s ∈ H.carrier,
          log q / d + (((t^A:ℕ):ℝ) / ((t^A)^J:ℕ)) / (t:ℝ)^(51*(A-1)) ≤
            core.weight (s / Xval (t^A) ((t^A)^J)) (w g) := by
  have ha' : 2 ≤ A := by omega
  obtain ⟨g,c,hc,h⟩ := spread hexp hmain hconj hreal hρ₁ hpole ha' hcut J q hq
  refine ⟨g,c,hc,?_⟩
  filter_upwards [h, uniform (q := q) hq ha hJ, eventually_ge_atTop 1] with t hs hr ht
  obtain ⟨H,hH,hread,_⟩ := hs
  obtain ⟨L,core,hL,hphys,he⟩ := hr H d (w g) hH.subset (hw g) (hw' g) hread
  exact ⟨H,L,core,hH,hL,he,physicalH ha' (by omega : 0 < J) ht hc hH,hphys,
    (excess ha' J ht q H core d (w g)).mp he⟩

end FieldTarget.OrbitThird

#print axioms FieldTarget.OrbitThird.room
#print axioms FieldTarget.OrbitThird.capture
#print axioms FieldTarget.OrbitThird.uniform
#print axioms FieldTarget.OrbitThird.rounded
