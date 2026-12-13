import OrbitRound
import OrbitRescaleRound

/-!
# Simultaneous band regularity at a preserved prime center

The sampling assembly is adapted from OrbitRound.capture and the scaling
step from OrbitRescale.rounded. The regularity and excess definitions are
from OpenAI math, Primes/Scale, revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).

The smaller mass controls the count and the required buffer. The larger
mass controls the logarithmic loss. Constructing a single pair with these
three inequalities gives both regularities for the same two bands.
The transported excess has the scaled size given by OrbitRescale.ratio.
-/

namespace FieldTarget.OrbitPhysical

open Real Finset Filter OrbitRescale
open scoped ComplexConjugate
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

/-- Conditions that can be supplied independently of the sampling method.
Here t is the narrow base, m the physical mass and M the sampling mass. -/
structure Room (t m M N : ℕ) (δ : ℝ) : Prop where
  pos : 0 < m
  le : m ≤ M
  count : N ≤ m ^ 100
  buffer : 1 / (m : ℝ) ^ 100 < δ * (1 / (t : ℝ))

theorem sparse_room {A J t : ℕ} (ha : 8 ≤ A) (hJ : 4 ≤ J) (ht : 2 ≤ t) :
    let M := t ^ exponent A J
    Room t ((t ^ A) ^ J) M (M ^ 2 * t ^ 103) (1 / (M : ℝ) ^ 7) := by
  have hx := OrbitRescale.split (show 2 ≤ A by omega) J
  have hj := Nat.mul_le_mul_left A hJ
  have hc : exponent A J * 2 + 103 ≤ A * J * 100 := by omega
  have hb : exponent A J * 7 + 1 < A * J * 100 := by omega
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
    rw [one_div_mul_one_div, ← pow_mul t A J, Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_succ]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ ht1 hb)

/-- Both regularities follow from one invocation of the band constructor.
The mass bound controlling the core loss may be much stronger than needed. -/
theorem pair {t m M q N : ℕ} {δ : ℝ} (ht : 0 < (t : ℝ)) (hq : 0 < (q : ℝ))
    (g : Mesh (log q) N) {a : Fin N → ℤ}
    (ha : ∀ i, -log t ≤ g.left i (a i) ∧ g.right i (a i) ≤ log t)
    (room : Room t m M N δ) (hδ : 0 < δ) (hsmall : 2 * δ < log q / N / 2)
    (hloss : N * (2 * δ) ≤ 1 / (M : ℝ) ^ 3) :
    ∃ L core, RegularL t M q L core ∧ RegularL t m q L core ∧
      OrbitBands.Reads g a δ core ∧ L.card = N ∧ core.card = N ∧
      core.logLength = log q - N * (2 * δ) := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr room.pos
  have hle : (m : ℝ) ≤ M := Nat.cast_le.mpr room.le
  have hl := hloss.trans (one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_left₀ hp.le hle 3))
  obtain ⟨L,core,h,_,read,lc,cc,size⟩ :=
    OrbitBands.pair ht hq g ha room.count hδ hsmall room.buffer hl
  refine ⟨L,core,?_,h,read,lc,cc,size⟩
  refine ⟨h.subset,h.card_le.trans (Nat.pow_le_pow_left room.le _),
    h.fundamental,h.core_subset,?_,?_⟩
  · exact fun x hx y hy => h.buffer x hx y (hy.trans
      (one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_left₀ hp.le hle 100)))
  · rw [size]
    exact sub_le_sub_left hloss _

theorem capture {q b m M₀ N : ℕ} {δ θ ε : ℝ} (hq : 2 ≤ q)
    (h : OrbitRates.Bounds q b m (Xval b m/(b:ℝ)^2) (Xval b m*(b:ℝ)^2) N δ θ ε)
    (room : Room b M₀ m N δ)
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
  obtain ⟨L,core,hl,hphysical,readCore,lc,cc,size⟩ :=
    pair hb hq0 g bounds room h.d_pos h.small h.loss
  have mass : ∑ p ∈ P, w p ≤ U * M := by
    have hv := sum_le_card_nsmul P w M (fun p hp' => (hmax p hp').2)
    rw [nsmul_eq_mul] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right pc hM)
  have budget : M + (∑ p ∈ P, w p)*(log q/N) ≤ ε := by
    refine le_trans ?_ h.errors
    rw [← mul_assoc U M]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right mass
      (div_nonneg g.period_pos.le (Nat.cast_nonneg _)))
  refine ⟨L,core,hl,hphysical,lc,cc,size,fun s hs => ?_⟩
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

/-- One pair captures the smoothed excess at the narrow scale and
simultaneously satisfies all the physical fundamental-band conditions. -/
theorem uniform {q A J : ℕ} (hq : 2 ≤ q) (ha : 8 ≤ A) (hJ : 4 ≤ J) :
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
  filter_upwards [OrbitRates.eventual (by exact_mod_cast hq : 2 ≤ (q:ℝ)) hbig,
    eventually_ge_atTop 2] with t h ht
  intro M H d w hH hw hw' hsm
  obtain ⟨W,hW,hlip,hprob,hread⟩ := hsm
  obtain ⟨L,core,hreg,hm,_,_,_,hcap⟩ :=
    capture hq h (sparse_room ha hJ ht) W hW hlip hprob w hw hw'
  refine ⟨L,core,hreg,⟨hm.subset.trans (window ha' (by omega)),hm.card_le,
    hm.fundamental,hm.core_subset,hm.buffer,hm.core_length⟩,fun s hs => ?_⟩
  have hs' := (hread s hs).trans (hcap s (hH hs))
  have slack := h.saving.trans h.slack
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
    (ha : 8 ≤ A) (hcut : ∀ J : ℕ, 1/2 + 51/(2*(exponent A J : ℝ)+100) < ρ.re)
    (hw : ∀ g p, 0 ≤ w g p) (hw' : ∀ g p, w g p ≤ log p.val / p.val)
    (J q : ℕ) (hJ : 4 ≤ J) (hq : 1 < q) :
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

end FieldTarget.OrbitPhysical

#print axioms FieldTarget.OrbitPhysical.sparse_room
#print axioms FieldTarget.OrbitPhysical.pair
#print axioms FieldTarget.OrbitPhysical.capture
#print axioms FieldTarget.OrbitPhysical.uniform
#print axioms FieldTarget.OrbitPhysical.rounded
