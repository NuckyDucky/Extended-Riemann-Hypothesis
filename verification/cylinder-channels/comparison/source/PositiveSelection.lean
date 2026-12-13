/-
Adapted from OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Select/
Dominance.lean, Proof.lean and Statement.lean, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
License in ../../external-comparison/original/lean/LICENSE.
The real-axis residue sum may have nonnegative real part. Gaussian
conjugation and positivity preserve this sign on the real axis.
-/
module
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Statement
import all OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Dominance

namespace FieldTarget.PrimePairs.PositiveSelection
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection
open scoped ComplexConjugate
open Filter Real Set Topology

section
variable {c : ℝ} {S : Finset ℂ}
variable {G : Type*} [Fintype G]

lemma choose_positive_coefficient {z : ℂ} (C : G → ℂ → ℂ) (hnz : ∃ g, C g z ≠ 0)
    (hconj : ∀ g, C g (conj z) = conj (C g z)) (hsum : z.im = 0 → 0 ≤ (∑ g, C g z).re) :
    ∃ g, C g z ≠ 0 ∧ (z.im = 0 → (C g z).arg = 0) := by
  obtain ⟨g, hg⟩ := hnz
  by_cases h : z.im = 0
  swap
  · exact ⟨g, hg, fun H => (h H).elim⟩
  have him (k) : (C k z).im = 0 := Complex.conj_eq_iff_im.mp (by
    rw [← hconj, Complex.conj_eq_iff_im.mpr h])
  have hpos : ∃ k, 0 < (C k z).re := by
    by_contra! hnonpos
    have : ∑ k, (C k z).re < 0 :=
      Finset.sum_neg' (fun _ _ => hnonpos _) ⟨g, Finset.mem_univ _, (hnonpos g).lt_of_ne
        (fun e => hg (Complex.ext e (him _)))⟩
    rw [← Complex.re_sum] at this
    exact (not_lt_of_ge (hsum h)) this
  obtain ⟨k, hk⟩ := hpos
  exact ⟨k, fun e => by simp [e] at hk, fun _ => Complex.arg_eq_zero_iff.mpr ⟨hk.le, him _⟩⟩

/-- A regularly spaced family of windows with large real part of the exponential sum.
For all large `T`, in every block of some fixed length `L` contained in `[a*T,b*T]`
there is a good window of fixed positive length `ℓ`. -/
private theorem positive_windows (hc : 0 < c) {B radius : ℝ} (hr : 0 < radius)
    {ρ : ℂ} (hρ : ρ ∈ S) (hB : B < score c ρ 0)
    (C : G → ℂ → ℂ) (hnz : ∀ z ∈ S, ∃ g, C g z ≠ 0)
    (hconj : ∀ z ∈ S, ∀ g, C g (conj z) = conj (C g z))
    (hsum : ∀ z ∈ S, z.im = 0 → 0 ≤ (∑ g, C g z).re) :
    ∃ g : G, ∃ a b L ℓ : ℝ, 0 < a ∧ a < b ∧ b < radius ∧ 0 < L ∧ 0 < ℓ ∧
      ∀ᶠ T in atTop, ∀ t, a * T ≤ t → t + L ≤ b * T →
        ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ),
          exp (B * T) ≤ ∑ z ∈ S, (C g z * Complex.exp (phase c T u z)).re := by
  obtain ⟨z, hz, a, b, gap, ha, hab, hb, hgap, hs⟩ := leading_score hc hr hρ hB
  obtain ⟨g, hnz', harg⟩ := choose_positive_coefficient C (hnz z hz) (hconj z hz) (hsum z hz)
  obtain ⟨L, ℓ, hL, hℓ, hwin⟩ := phase_windows c z (C g z) harg
  refine ⟨g, a, b, L, ℓ, ha, hab, hb, hL, hℓ, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    sum_lower_bound (c := c) (B := B) hz (C g) hnz' (hconj z hz g) hgap] with T hT hsum' t ht ht'
  obtain ⟨x, hx, hx', hw⟩ := hwin T t
  refine ⟨x, hx, hx', fun u hu => ?_⟩
  have hinter : u / T ∈ Icc a b :=
    ⟨(le_div_iff₀ hT).mpr ((ht.trans hx).trans hu.1),
     (div_le_iff₀ hT).mpr ((hu.2.trans hx').trans ht')⟩
  exact hsum' u (hs _ hinter).1 (hs _ hinter).2 (hw _ hu)

end
noncomputable section

open Filter Real Set Topology

/-! ### The exponents

Take `δ = 50 / (2 J + 100)`, so at log scale `T = log(m^2 b^100)`,

* `δ T = 50 log b`,
* `log m = (1/2 - δ) T`.

This allows log dilations in `[0, log b]` and a cutoff radius of
`(log b)/2` in the finite explicit formula. With this choice the
dominant contribution from the pole set can exceed both the error
term and the excess margin `2 b / m`.
-/

def delta (J : ℕ) : ℝ := 50 / (2 * J + 100)

lemma delta_pos (J : ℕ) : 0 < delta J := by
  unfold delta
  positivity

lemma delta_limit : Tendsto delta atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_add_const_right _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))

lemma error_margin {b m T δ : ℝ} (hb : 4 ≤ b) (hm : 0 < m)
    (hb' : δ * T = 50 * log b) (hm' : log m = (1 / 2 - δ) * T) :
    2 * (b / m) + exp ((-1 / 2 + 5 * δ) * T) ≤ exp ((-1 / 2 + 6 * δ) * T) := by
  have hb₀ : 0 < b := by linarith
  have hb₁ : 0 < log b := log_pos (by linarith)
  have hsurplus : 4 ≤ exp (δ * T) :=
    le_trans hb ((log_le_iff_le_exp hb₀).mp (by linarith))
  have hbase : b / m ≤ exp ((-1 / 2 + 5 * δ) * T) := by
    rw [← log_le_iff_le_exp (by positivity), log_div hb₀.ne' hm.ne']
    linarith
  rw [show (-1 / 2 + 6 * δ) * T = δ * T + (-1 / 2 + 5 * δ) * T by ring, exp_add]
  exact le_trans (by linarith [exp_pos ((-1 / 2 + 5 * δ) * T)])
    (mul_le_mul_of_nonneg_right hsurplus (exp_pos _).le)

lemma scale_logs (J : ℕ) (b : ℕ) :
    let m := b ^ J
    let T := log (Xval b m)
    delta J * T = 50 * log b ∧ log m = (1 / 2 - delta J) * T := by
  simp only [delta, Xval, Nat.cast_pow, ← pow_mul, ← pow_add, log_pow]
  constructor <;> push_cast <;> field_simp
  ring

lemma scale_limit (J : ℕ) :
    Tendsto (fun b : ℕ => log (Xval b (b ^ J))) atTop atTop := by
  refine tendsto_log_atTop.comp ?_
  simpa only [Function.comp_def, Xval, Nat.cast_pow, ← pow_mul, ← pow_add] using
    (tendsto_pow_atTop (α := ℝ) (show J * 2 + 100 ≠ 0 by omega)).comp
      tendsto_natCast_atTop_atTop

/-! ### Producing a band -/

/-- Fill a dilation band with interior-disjoint windows from consecutive blocks on log scale. -/
lemma pack {lo hi L ℓ : ℝ} (hlo : 0 < lo) (hwidth : lo < hi) (hL : 0 < L) (hℓ : 0 < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (b m : ℕ) (T : ℝ) (P : ℝ → Prop), 1 ≤ b →
      1 / c ≤ log m → log m ≤ T → hi * T ≤ log b →
      (∀ t, lo * T ≤ t → t + L ≤ hi * T →
        ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ), P u) →
      ∃ H, RegularH b m c H ∧
        ∀ s ∈ H.carrier, log s ∈ Icc 0 (log b) ∧ P (log s) := by
  classical
  obtain ⟨c, hc, hc₁, hcℓ, hcL⟩ :
      ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ c ≤ ℓ ∧ c ≤ (hi - lo) / (2 * L) :=
    ⟨min _ (min _ _), by positivity, min_le_left ..,
      (min_le_right ..).trans (min_le_left ..), (min_le_right ..).trans (min_le_right ..)⟩
  refine ⟨c, hc, ?_⟩
  intro b m T P hb hm hmT hTb hblock
  have hlogm : 0 < log m := lt_of_lt_of_le (by positivity) hm
  have hT := hlogm.trans_le hmT
  -- How many blocks fit?
  let n := ⌈c * log m⌉₊
  have hn : (n : ℝ) ≤ 2 * c * log m := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ c * log m by positivity),
      (div_le_iff₀ hc).mp hm]
  have hfit : lo * T + n * L ≤ hi * T := by
    calc
      _ ≤ lo * T + 2 * c * T * L := by gcongr; exact hn.trans (by gcongr)
      _ ≤ lo * T + (hi - lo) * T := by
        rw [show 2 * c * T * L = (c * (2 * L)) * T by ring]
        gcongr
        exact (le_div_iff₀ (by positivity)).mp hcL
      _ = _ := by ring
  -- Place the windows.
  let t (i : Fin n) := lo * T + (i.val : ℝ) * L
  have htlo (i : Fin n) : lo * T ≤ t i := le_add_of_nonneg_right (by positivity)
  have hthi (i : Fin n) : t i + L ≤ hi * T := by
    have hin : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    unfold t
    linarith [mul_le_mul_of_nonneg_right hin hL.le]
  choose x hlo' hhi' hP using fun i => hblock (t i) (htlo i) (hthi i)
  let p (i : Fin n) := (exp (x i), exp (x i + ℓ))
  have hlt (i) : (p i).1 < (p i).2 := exp_lt_exp.mpr (lt_add_of_pos_right _ hℓ)
  have hsep {i j} (h : i < j) : (p i).2 ≤ (p j).1 := by
    apply exp_le_exp.mpr
    refine (hhi' i).trans (le_trans ?_ (hlo' j))
    have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    unfold t
    linarith [mul_le_mul_of_nonneg_right this hL.le]
  have hmono : StrictMono (fun i => (p i).1) := fun _ _ h => (hlt _).trans_le (hsep h)
  let emb : Fin n ↪ ℝ × ℝ :=
    ⟨p, fun _ _ e => hmono.injective (congrArg Prod.fst e)⟩
  let H : Band :=
    { intervals := Finset.univ.map emb
      pos := by
        intro z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        exact exp_pos _
      lt := by
        intro z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        exact hlt _
      separated := by
        intro z hz z' hz' h
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hz'
        exact (lt_or_gt_of_ne (ne_of_apply_ne _ h)).imp hsep hsep }
  have hcard : H.card = n := by simp [Band.card, H]
  -- Verify excess predicate and band requirements.
  have hgood : ∀ s ∈ H.carrier, log s ∈ Icc 0 (log b) ∧ P (log s) := by
    intro s hs
    have hpos := H.pos_of_mem hs
    obtain ⟨z, hz, hs₁, hs₂⟩ := H.mem_carrier.mp hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
    have hinter : log s ∈ Icc (x i) (x i + ℓ) :=
      ⟨(le_log_iff_exp_le hpos).mpr hs₁, (log_le_iff_le_exp hpos).mpr hs₂⟩
    exact ⟨⟨le_trans (by positivity) (((htlo i).trans (hlo' i)).trans hinter.1),
      ((hinter.2.trans (hhi' i)).trans (hthi i)).trans hTb⟩, hP _ _ hinter⟩
  refine ⟨H, ⟨?_, ?_, ?_, ?_⟩, hgood⟩
  · intro s hs
    have hb₁ : 1 ≤ (b : ℝ) := by exact_mod_cast hb
    have hpos := H.pos_of_mem hs
    obtain ⟨⟨hs₁, hs₂⟩, -⟩ := hgood s hs
    exact ⟨(div_le_one_of_le₀ hb₁ (by linarith)).trans ((log_nonneg_iff hpos).mp hs₁),
      (log_le_log_iff hpos (by linarith)).mp hs₂⟩
  · rw [hcard]
    exact Nat.le_ceil _
  · rw [hcard]
    refine hn.trans (mul_le_mul_of_nonneg_right ?_ hlogm.le)
    exact le_trans (by linarith) ((one_le_inv₀ hc).mpr (by linarith))
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
    change c ≤ log (exp (x i + ℓ)) - log (exp (x i))
    simpa

end

/-- Weighted excess assuming a nonnegative real part for the sum of real-axis residues. -/
public theorem selects :
  ∀ {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {d : ℕ},
    Gaussian.Explicit w r →
    (∀ g, r g 1 = 1 / (d : ℂ)) →
    (∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z)) →
    (∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re) →
    (∃ (g : G) (z : ℂ), 1 / 2 < z.re ∧ z.re < 1 ∧ r g z ≠ 0) →
    ∀ᶠ J : ℕ in atTop, ∀ q : ℕ, 1 < q →
      ∃ g c, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
        let m := b ^ J
        ∃ H, RegularH b m c H ∧ Smoothed b m q H d (w g) := by
  intro G _ w r d hexp hmain hconj hreal hpole
  obtain ⟨g₀, ρ, hρ₀, hρ₁, hρ⟩ := hpole
  -- For all sufficiently large J we can use ρ as the witness.
  have hsmall := delta_limit.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))
  have hsmall' := delta_limit.eventually
    (gt_mem_nhds (div_pos (sub_pos.mpr hρ₀) (show (0 : ℝ) < 10 by norm_num)))
  filter_upwards [eventually_gt_atTop 0, hsmall, hsmall'] with J hJ hδ₁ hδ₂ q hq
  let δ := delta J
  have hδ := delta_pos J
  have hρδ : 1 / 2 + 10 * δ < ρ.re := by
    change δ < _ at hδ₂
    linarith
  -- Get the explicit formula at period log q for one sufficiently small
  -- c > 0 so that ρ's score is high.
  let B := -1 / 2 + 6 * δ
  have hnear : ∀ᶠ c in 𝓝[>] (0 : ℝ), B < score c ρ 0 := by
    have hc : Continuous (fun c => score c ρ 0) := by unfold score; fun_prop
    have : B < score 0 ρ 0 := by unfold score B; linarith
    exact (hc.continuousAt.eventually (lt_mem_nhds this)).filter_mono nhdsWithin_le_nhds
  specialize hexp δ hδ hδ₁ ρ hρδ hρ₁ ⟨g₀, hρ⟩
  obtain ⟨c, hc, hscore, S, hρS, _, hS, hnz, hexp⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hnear.and hexp)).exists
  obtain ⟨A, hA, hAc, hApos, hexp⟩ := hexp (log q) (log_pos (by exact_mod_cast hq))
  -- Apply dominance lemma. No sign choice outside this lemma.
  let C (g : G) (z : ℂ) := r g z * A z
  have hd := positive_windows hc (div_pos hδ (show (0 : ℝ) < 50 by norm_num)) hρS hscore C
    (fun z hz => (hnz z hz).imp fun g hg => mul_ne_zero hg (hA _ hz))
    (by
      intro z hz g
      unfold C
      rw [map_mul, hconj _ _ (hS _ hz).1, hAc _ hz])
    (by
      intro z hz him
      have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
      have h := hreal z.re (hS z hz).1 (hS z hz).2
      simp only [he] at h
      have hAim : (A z).im = 0 := Complex.conj_eq_iff_im.mp (by
        rw [← hAc z hz, Complex.conj_eq_iff_im.mpr him])
      simp only [C, ← Finset.sum_mul, Complex.mul_re, hAim, mul_zero, sub_zero]
      exact mul_nonneg h (hApos z hz him).le)
  obtain ⟨g, lo, hi, L, ℓ, hlo, hwidth, hhi, hL, hℓ, hd⟩ := hd
  -- Pack the good windows into regular bands.
  obtain ⟨k, hk, hpack⟩ := pack hlo hwidth hL hℓ
  refine ⟨g, k, hk, ?_⟩
  have hm : Tendsto (fun b : ℕ => log ((b ^ J : ℕ) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop hJ.ne'))
  filter_upwards [eventually_ge_atTop 4, hm.eventually (eventually_ge_atTop (1 / k)),
    (scale_limit J).eventually hd, (scale_limit J).eventually hexp] with b hb hm₁ hd hexp
  let m := b ^ J
  let T := log (Xval b m)
  obtain ⟨hscale, hm₂⟩ := scale_logs J b
  have hb' : 1 < (b : ℝ) := by exact_mod_cast show 1 < b from by omega
  have hlog := log_pos hb'
  have hT : 0 < T := pos_of_mul_pos_right (by rw [hscale]; positivity) hδ.le
  have hmT : log m ≤ T := by
    rw [hm₂]
    exact mul_le_of_le_one_left hT.le (by linarith)
  have hhiT : hi * T ≤ log b := by
    linarith [mul_le_mul_of_nonneg_right hhi.le hT.le]
  obtain ⟨H, hH, hgood⟩ := hpack b m T _ (by omega) hm₁ hmT hhiT hd
  obtain ⟨W, hW, hlip, hper, hbound⟩ := hexp
  refine ⟨H, hH, W, hW, hlip, hper, ?_⟩
  -- The dominant signal more than absorbs the error.
  intro s hs
  obtain ⟨⟨hs₀, hslog⟩, hsum⟩ := hgood s hs
  refine le_trans ?_ (hbound g (log s) _ (by rw [abs_of_nonneg hs₀]; linarith) (by linarith))
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast pow_pos (show 0 < b by omega) J
  have hmarg := error_margin (by exact_mod_cast hb) hm₀ hscale hm₂
  have hmain' : log q / d = log q * (r g 1).re := by
    rw [hmain, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re, mul_one_div]
  rw [hmain', add_sub_assoc]
  exact add_le_add le_rfl (le_sub_iff_add_le.mpr (hmarg.trans hsum))

end FieldTarget.PrimePairs.PositiveSelection

#print axioms FieldTarget.PrimePairs.PositiveSelection.selects
