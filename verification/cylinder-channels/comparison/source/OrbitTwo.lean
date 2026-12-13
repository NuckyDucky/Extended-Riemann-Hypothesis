import OrbitPhysical
import OrbitTwoContact
import OrbitTwoRates

/-!
# Two nested cores on a single physical band at J = 2

Adapt OrbitThird and OrbitDenseRound. The deeper trim is selected
first. Its contact bound controls the full loss, so passing to the
larger core preserves the very same lower bound by monotonicity.
-/
namespace FieldTarget.OrbitTwo

open private log_budget from OrbitRates

open Real Finset Filter OrbitRescale
open scoped ComplexConjugate
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

theorem room {A J t : ℕ} (ha : 12 ≤ A) (hJ : 2 ≤ J) (ht : 2 ≤ t) :
    let M := t ^ exponent A J
    OrbitPhysical.Room t ((t ^ A) ^ J) M (M ^ 2 * t ^ 60) (1 / ((M : ℝ) ^ 3 * t ^ 120)) := by
  have hx := OrbitRescale.split (show 2 ≤ A by omega) J
  have hj := Nat.mul_le_mul_left A hJ
  have hc : exponent A J * 2 + 60 ≤ A * J * 100 := by omega
  have hb : exponent A J * 3 + 121 < A * J * 100 := by omega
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
    (wide : OrbitTwoRates.Wide q b m M₀ (Xval b m/(b:ℝ)^2) (Xval b m*(b:ℝ)^2) N δ₀ δ ε)
    (hr : OrbitPhysical.Room b M₀ m N δ)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z) (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z+k*log q) ≤ 1)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p, w p ≤ log p.val / p.val) :
    ∃ L outer inner, RegularL b m q L outer ∧ RegularL b M₀ q L inner ∧
      inner.carrier ⊆ outer.carrier ∧ inner.logLength < outer.logLength ∧
      L.card = N ∧ outer.card = N ∧ inner.card = N ∧
      ∀ s : ℝ, s ∈ Set.Icc (1/(b:ℝ)) b →
      (∑' p, w p * if |log p.val - log (Xval b m) + log s| ≤ log b / 2
        then W (log p.val - log (Xval b m) + log s) else 0) ≤
      inner.weight (s / Xval b m) w + 2*ε := by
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
  let C := 2*δ*(U*(9*(N:ℝ)*q)*(b:ℝ)^2)+1
  obtain ⟨g,free⟩ := OrbitTwoContact.make hq h.b_gt.le h.n_pos hu wide.pos.le
  have bulk := free P X fun p hp' =>
    ⟨wide.nodes.trans_le (hp _ hp').1,(hp _ hp').2⟩
  have hmax (p) (hp' : p ∈ P) : w p ∈ Set.Icc 0 M :=
    ⟨hw p,(hw' p).trans (OrbitWeights.point ha (le_refl (log U)) h.z_pos (hp p hp'))⟩
  have htail := OrbitWeights.tail ha (le_refl (log U)) h.z_pos hw hw' hp
  have hB := log_pos (by exact_mod_cast hq : 1 < (q:ℝ))
  have hv := mul_le_mul_of_nonneg_left htail
    (by positivity : 0 ≤ 2*(log q/N)*U + 1)
  obtain ⟨a,bounds,read⟩ := OrbitDenseSample.simultaneous g P x w W hW hlip hprob
    hM hmax h.window bulk wide.pos h.angle hu hsep hv pc h.events
  have count : N ≤ m^100 := by exact_mod_cast h.count
  obtain ⟨L,outer,hl,readL,ro,lc,oc,lo⟩ :=
    OrbitBands.pair hb hq0 g bounds count h.d_pos h.small h.buffer h.loss
  obtain ⟨L',inner,hi,readL',ri,_,ic,li⟩ :=
    OrbitBands.pair hb hq0 g bounds hr.count wide.pos wide.small hr.buffer wide.loss
  have eq : L'.carrier = L.carrier :=
    Set.ext (fun z => (readL' z).trans (readL z).symm)
  have reg : RegularL b M₀ q L inner :=
    ⟨hl.subset,lc.le.trans hr.count,hl.fundamental,by rw [← eq]; exact hi.core_subset,
      by rw [← eq]; exact hi.buffer,hi.core_length⟩
  have sub : inner.carrier ⊆ outer.carrier := by
    intro z hz
    obtain ⟨hz0,i,h₁,h₂⟩ := (ri z).mp hz
    exact (ro z).mpr ⟨hz0,i,by linarith only [h₁, wide.order],by linarith only [h₂,wide.order]⟩
  have shorter : inner.logLength < outer.logLength := by
    rw [li,lo]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left wide.order (by norm_num)) h.n_pos) _
  have mass : ∑ p ∈ P, w p ≤ U * M := by
    have hv := sum_le_card_nsmul P w M (fun p hp' => (hmax p hp').2)
    rw [nsmul_eq_mul] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right pc hM)
  have budget : C*M + (∑ p ∈ P, w p)*(log q/N) ≤ ε := by
    refine le_trans ?_ wide.errors
    rw [← mul_assoc U M]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right mass
      (div_nonneg g.period_pos.le (Nat.cast_nonneg _)))
  refine ⟨L,outer,inner,hl,reg,sub,shorter,lc,oc,ic,fun s hs => ?_⟩
  have hs0 := lt_of_lt_of_le (by positivity) hs.1
  have ht : |log s| ≤ log b := by
    have h1 := log_le_log (by positivity) hs.1
    rw [one_div,log_inv] at h1
    exact abs_le.mpr ⟨h1,log_le_log hs0 hs.2⟩
  rw [tsum_eq_sum (s := P)]
  · have h' := (read (log s)).trans
      (add_le_add (add_le_add (OrbitTransfer.below wide.pos ri P hw hs0 hX) le_rfl) budget)
    exact h'.trans_eq (by unfold X; ring)
  · intro p hp'
    rw [ite_eq_right, mul_zero]
    exact fun hh => hp' ((mem p).mpr
      (OrbitWindow.support (by exact_mod_cast p.property.pos) hX h.b_gt ht hh).2)

theorem uniform {q A : ℕ} (hq : 2 ≤ q) (ha : 12 ≤ A) :
    ∀ᶠ t : ℕ in atTop,
      let M := t ^ exponent A 2
      ∀ (H : Band) (d : ℕ) (w : Nat.Primes → ℝ),
        H.carrier ⊆ Set.Icc (1 / (t : ℝ)) t →
        (∀ p, 0 ≤ w p) → (∀ p, w p ≤ log p.val / p.val) →
        Smoothed t M q H d w →
        ∃ L outer inner, RegularL t M q L outer ∧ RegularL (t^A) ((t^A)^2) q L inner ∧
          inner.carrier ⊆ outer.carrier ∧ inner.logLength < outer.logLength ∧
          BandExcess t M q H outer d w ∧ BandExcess t M q H inner d w := by
  have ha' : 2 ≤ A := by omega
  have hbig : 320 ≤ exponent A 2 := by rw [OrbitRescale.split ha']; omega
  have hcast : Tendsto (fun b : ℕ => (b:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  filter_upwards [OrbitDenseRates.eventual (by exact_mod_cast hq : 2 ≤ (q:ℝ)) (OrbitRescale.pos (J := 2) ha'),
    eventually_ge_atTop 2, hlog.eventually (eventually_ge_atTop 10),
    hcast.eventually (eventually_ge_atTop ((2*(1000*(exponent A 2:ℝ)))^2))] with t h ht hlarge hj
  intro M H d w hH hw hw' hsm
  obtain ⟨W,hW,hlip,hprob,hread⟩ := hsm
  have hmass : 320 * log t ≤ log (M : ℝ) := by
    unfold M
    rw [Nat.cast_pow, log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbig) (log_pos h.b_gt).le
  have hhi : 1000 * log (M : ℝ) ≤ t := by
    unfold M
    rw [Nat.cast_pow, log_pow, ← mul_assoc]
    exact log_budget (by exact_mod_cast (show 0 < 1000 * exponent A 2 by omega)) hj
  have hp : 0 < t := by omega
  have hP : 3 * log (((t^A)^2:ℕ):ℝ) ≤ log (M:ℝ) := by
    unfold M
    rw [← pow_mul, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 3*(A*2) ≤ exponent A 2 by rw [OrbitRescale.split ha']; omega))
      (log_pos h.b_gt).le
  have hN : (((M^2*t^60:ℕ)):ℝ) = (M:ℝ)^2 * (t:ℝ)^60 := by norm_cast
  have hwide := OrbitTwoRates.wide (by exact_mod_cast hq : 2 ≤ (q:ℝ))
    h.b_gt h.m_pos h.window hlarge hmass hhi (by positivity) hP rfl rfl hN rfl rfl
  obtain ⟨L,outer,inner,hreg,hm,sub,shorter,_,_,_,hcap⟩ :=
    capture hq h hwide (room ha (le_refl 2) ht) W hW hlip hprob w hw hw'
  have he : BandExcess t M q H inner d w := by
    intro s hs
    have hs' := (hread s hs).trans (hcap s (hH hs))
    have slack := h.slack
    linarith only [hs',slack]
  refine ⟨L,outer,inner,hreg,⟨hm.subset.trans (window ha' (by omega)),hm.card_le,
    hm.fundamental,hm.core_subset,hm.buffer,hm.core_length⟩,sub,shorter,?_,he⟩
  intro s hs
  refine (he s hs).trans ?_
  unfold Band.weight
  exact sum_le_sum_of_subset_of_nonneg
    (fun p h₀ => by rw [Band.mem_primes] at h₀ ⊢; exact sub h₀) (fun p _ _ => hw p)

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
    (q : ℕ) (hq : 1 < q) :
    ∃ g c, 0 < c ∧ ∀ᶠ t : ℕ in atTop,
      let m' := t ^ exponent A 2
      ∃ H L outer inner, RegularH t m' c H ∧ RegularL t m' q L outer ∧
        BandExcess t m' q H outer d (w g) ∧ BandExcess t m' q H inner d (w g) ∧
        RegularH (t^A) ((t^A)^2) (c / exponent A 2) H ∧
        RegularL (t^A) ((t^A)^2) q L inner ∧
        inner.carrier ⊆ outer.carrier ∧ inner.logLength < outer.logLength ∧
        ∀ s ∈ H.carrier,
          let X := Xval (t^A) ((t^A)^2)
          let T := log q / d + (((t^A:ℕ):ℝ) / ((t^A)^2:ℕ)) / (t:ℝ)^(51*(A-1))
          T ≤ outer.weight (s / X) (w g) ∧ T ≤ inner.weight (s / X) (w g) := by
  have ha' : 2 ≤ A := by omega
  obtain ⟨g,c,hc,h⟩ := spread hexp hmain hconj hreal hρ₁ hpole ha' hcut 2 q hq
  refine ⟨g,c,hc,?_⟩
  filter_upwards [h, uniform (q := q) hq ha, eventually_ge_atTop 1] with t hs hr ht
  obtain ⟨H,hH,hread,_⟩ := hs
  obtain ⟨L,outer,inner,hL,hphys,sub,shorter,ho,hi⟩ := hr H d (w g) hH.subset (hw g) (hw' g) hread
  exact ⟨H,L,outer,inner,hH,hL,ho,hi,physicalH ha' (by omega : 0 < 2) ht hc hH,hphys,
    sub,shorter,fun s hs => ⟨(excess ha' 2 ht q H outer d (w g)).mp ho s hs,
      (excess ha' 2 ht q H inner d (w g)).mp hi s hs⟩⟩

end FieldTarget.OrbitTwo

#print axioms FieldTarget.OrbitTwo.room
#print axioms FieldTarget.OrbitTwo.capture
#print axioms FieldTarget.OrbitTwo.uniform
#print axioms FieldTarget.OrbitTwo.rounded


