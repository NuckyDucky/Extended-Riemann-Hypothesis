import OrbitSample
import OrbitWindow
import OrbitWeights
import OrbitRates
import OrbitPair
import OrbitTransfer
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Statement

/-!
# A uniform prime reading on one square cylinder

The inequality is uniform in dilation before the band H or its target
excess is specified. It uses the regular scale and band interface of OpenAI math, Primes.Round. The arithmetic grid,
global strip charge, finite shift ordering and product estimate are
proved here and in the supporting Orbit modules.
-/
namespace FieldTarget.OrbitRound
open Real Finset Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

/-- Price for simultaneously capturing the whole dilation interval. -/
noncomputable def price (b m : ℕ) : ℝ :=
  6 * log m / ((m:ℝ) * b^49 / log (Xval b m * (b:ℝ)^2))

theorem capture {q b m N : ℕ} {δ θ ε : ℝ} (hq : 2 ≤ q)
    (h : OrbitRates.Bounds q b m (Xval b m/(b:ℝ)^2) (Xval b m*(b:ℝ)^2) N δ θ ε)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z) (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z+k*log q) ≤ 1)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p, w p ≤ log p.val / p.val) :
    ∃ L core, RegularL b m q L core ∧ L.card = N ∧ core.card = N ∧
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
  obtain ⟨g,free⟩ := GlobalSquareMesh.make hq h.b_gt.le h.n_pos hu h.gap
  obtain ⟨P,pc,_,mem⟩ := OrbitWindow.interval ha hu
  have hp : ∀ p ∈ P, A ≤ (p.val:ℝ) ∧ (p.val:ℝ) ≤ U :=
    fun p h₀ => (mem p).mp h₀
  have huniq := free P X fun p hp' => ⟨by exact_mod_cast h.primes.trans_le (hp _ hp').1,
    (hp _ hp').2⟩
  have hsep (p) (hp' : p ∈ P) (r) (hr : r ∈ P) (hne : p ≠ r) :
      2*(log q/N) < |x p - x r| := by
    unfold x
    rw [sub_sub_sub_cancel_right]
    exact h.width.trans_le (SquareSeparation.integer_gap p.property.pos r.property.pos
      (hp p hp').2 (hp r hr).2 (fun e => hne (Nat.Primes.coe_nat_injective e)))
  have hmax (p) (hp' : p ∈ P) : w p ∈ Set.Icc 0 M :=
    ⟨hw p,(hw' p).trans (OrbitWeights.point ha (le_refl (log U)) h.z_pos (hp p hp'))⟩
  have htail := OrbitWeights.tail ha (le_refl (log U)) h.z_pos hw hw' hp
  obtain ⟨a,bounds,read⟩ := OrbitSample.simultaneous g P x w W hW hlip hprob
    hM hmax h.window huniq h.d_pos h.angle hsep htail pc h.events
  have count : N ≤ m^100 := by exact_mod_cast h.count
  obtain ⟨L,core,hl,_,readCore,lc,cc,size⟩ :=
    OrbitBands.pair hb hq0 g bounds count h.d_pos h.small h.buffer h.loss
  have mass : ∑ p ∈ P, w p ≤ U * M := by
    have hv := sum_le_card_nsmul P w M (fun p hp' => (hmax p hp').2)
    rw [nsmul_eq_mul] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right pc hM)
  have budget : M + (∑ p ∈ P, w p)*(log q/N) ≤ ε := by
    refine le_trans ?_ h.errors
    rw [← mul_assoc U M]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right mass
      (div_nonneg g.period_pos.le (Nat.cast_nonneg _)))
  refine ⟨L,core,hl,lc,cc,size,fun s hs => ?_⟩
  have hs0 := lt_of_lt_of_le (by positivity) hs.1
  have ht : |log s| ≤ log b := by
    have h1 := log_le_log (by positivity) hs.1
    rw [one_div,log_inv] at h1
    exact abs_le.mpr ⟨h1,log_le_log hs0 hs.2⟩
  rw [tsum_eq_sum (s := P)]
  · have h' := (read (log s)).trans
      (add_le_add (add_le_add (OrbitTransfer.below h.d_pos readCore P hw hs0 hX) le_rfl) budget)
    exact h'.trans_eq (by unfold X; ring)
  · intro p hp'
    rw [ite_eq_right, mul_zero]
    exact fun hh => hp' ((mem p).mpr
      (OrbitWindow.support (by exact_mod_cast p.property.pos) hX h.b_gt ht hh).2)

/-- The estimate applies to any admissible smooth reading, simultaneously
for the whole dilation window. Its loss does not mention the field degree. -/
theorem uniform {q J : ℕ} (hq : 2 ≤ q) (hJ : 320 ≤ J) :
    ∀ᶠ b : ℕ in atTop,
      let m := b^J
      2*price b m ≤ 36/((m:ℝ)*b^47) ∧ 36/((m:ℝ)*b^47) ≤ (b:ℝ)/m ∧
      ∀ W : ℝ → ℝ, (∀ z, 0 ≤ W z) → (∀ a c, W a ≤ W c + |a-c|) →
        (∀ z (s : Finset ℤ), ∑ k ∈ s, W (z+k*log q) ≤ 1) →
      ∀ w : Nat.Primes → ℝ, (∀ p, 0 ≤ w p) → (∀ p, w p ≤ log p.val / p.val) →
        ∃ L core, RegularL b m q L core ∧
          L.card = m^2*b^103 ∧ core.card = m^2*b^103 ∧
          core.logLength = log q - ((m^2*b^103:ℕ):ℝ)*(2*(1/(m:ℝ)^7)) ∧
          ∀ s : ℝ, s ∈ Set.Icc (1/(b:ℝ)) b →
          (∑' p, w p * if |log p.val - log (Xval b m) + log s| ≤ log b / 2
            then W (log p.val - log (Xval b m) + log s) else 0) ≤
          core.weight (s / Xval b m) w + 2*price b m := by
  filter_upwards [OrbitRates.eventual (by exact_mod_cast hq : 2 ≤ (q:ℝ)) hJ] with b h
  exact ⟨h.saving, h.slack, fun W hW hlip hprob w hw hw' => capture hq h W hW hlip hprob w hw hw'⟩

/-- Specialization to the prime selection interface. -/
theorem rounded : RoundStatement := by
  intro q J hq hJ
  filter_upwards [uniform (q := q) (J := J) hq (by omega)] with b h
  intro m H d w hH hw hw' hsm
  obtain ⟨W,hW,hlip,hprob,hread⟩ := hsm
  obtain ⟨L,core,hreg,_,_,_,hcap⟩ := h.2.2 W hW hlip hprob w hw hw'
  refine ⟨L,core,hreg,fun s hs => ?_⟩
  have hs' := (hread s hs).trans (hcap s (hH hs))
  linarith only [hs',h.1,h.2.1]

end FieldTarget.OrbitRound

#print axioms FieldTarget.OrbitRound.capture
#print axioms FieldTarget.OrbitRound.uniform
#print axioms FieldTarget.OrbitRound.rounded
