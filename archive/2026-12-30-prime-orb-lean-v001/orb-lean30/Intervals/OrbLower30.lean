import OrbitDenseRates
import OrbitDenseRound
import OrbitPacking
import OrbitGaussBox
import OrbitGaussRead
import OrbitLeader
import OrbitSignal

/- Quantitative parameters from Round/OrbDenseSharp30.lean -/
/-!
# Numeric parameters at the lower endpoint of the prime band

I use m³ cells. The trim m⁻³² gives one contact. Taking the tilt
to be √(L log m) / log U gives a total price 2ε of order
√(log m) log U / √L. The construction works for real q > 1.
-/
namespace FieldTarget.OrbitDenseSharp
open Real Filter OrbitDenseRates
open private log_budget from OrbitRates

private theorem parameters {q b m L U n δ θ ε : ℝ}
    (hq : 1 < q) (hb : 1 < b) (hm : 0 < m)
    (hw : 4 * log q ≤ log b) (hbig : 10 ≤ log b)
    (hlo : 128 * log b ≤ log m) (hhi : log m ≤ b)
    (blo : -log b ≤ log (log q))
    (hL : L = m^2*b^100 / b^2) (hU : U = m^2*b^100*b^2)
    (hn : n = m^3) (hd : δ = 1/m^32)
    (ht : θ = m*b^49 * exp (log (log m)/2) / log U)
    (he : ε = 8*log m/θ) :
    Bounds q b m L U n δ θ ε ∧ contacts q b U n δ = 1 := by
  have b0 := zero_lt_one.trans hb
  have q0 := zero_lt_one.trans hq
  have L0 : 0 < L := hL.symm ▸ by positivity
  have U0 : 0 < U := hU.symm ▸ by positivity
  have n0 : 0 < n := hn.symm ▸ by positivity
  have d0 : 0 < δ := hd.symm ▸ by positivity
  have m1 : 1 ≤ log m := by linarith
  have m2 : 0 < log m := by linarith
  have B0 := log_pos hq
  have bhi := log_le_self B0.le
  have b1 := log_pos hb
  have b2 := log_le_self b1.le
  have zl : log L = 2*log m + 98*log b := by
    rw [hL,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow]
    push_cast
    ring
  have zu : log U = 2*log m + 102*log b := by
    rw [hU,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow]
    push_cast
    ring
  have zn : log n = 3*log m := by rw [hn, log_pow]; norm_num
  have zd : log δ = -(32*log m) := by rw [hd, one_div, log_inv, log_pow]; norm_num
  have Z : 0 < log U := by linarith
  have θ0 : 0 < θ := ht.symm ▸ by positivity
  have ε0 : 0 < ε := he.symm ▸ by positivity
  have lower := log_nonneg (by linarith : 1 ≤ log U)
  have upper := log_le_log Z (by linarith : log U ≤ 3*b)
  rw [log_mul (by norm_num) b0.ne'] at upper
  have lowm := log_nonneg m1
  have upm := log_le_log m2 hhi
  have zt : log θ = log m + 49 * log b + log (log m)/2 - log (log U) := by
    rw [ht,log_div (by positivity) Z.ne', log_mul (by positivity) (by positivity),
      log_exp,log_mul hm.ne' (by positivity),log_pow]
    norm_num
  have ze : log ε = log 8 + log (log m) - log θ := by
    rw [he,log_div (by positivity) θ0.ne', log_mul (by positivity) m2.ne']
  have h2 := log_le_self (by norm_num : (0:ℝ) ≤ 2)
  have h3 := log_le_self (by norm_num : (0:ℝ) ≤ 3)
  have h8 := log_le_self (by norm_num : (0:ℝ) ≤ 8)
  have h8' := log_nonneg (by norm_num : (1:ℝ) ≤ 8)
  have h9 := log_le_self (by norm_num : (0:ℝ) ≤ 9)
  have gap : 2*δ < 1 / (U * (9*n*q)^2 * b^2) := by
    rw [← log_lt_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    push_cast
    linarith
  have one : contacts q b U n δ = 1 := if_pos gap
  have henergy : θ^2/2*((2*(log q/n)*U + 1) * (2*(log U)^2/L)) ≤ 2*log m := by
    rw [add_mul,one_mul,mul_add,two_mul (log m)]
    refine add_le_add ?_ ?_
    all_goals
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
      try push_cast
      linarith
  have hread : θ*ε = 8*log m := by rw [he]; field_simp
  have hcard : 2 * (n * (2*log b/log q) * U) + 1 ≤
      exp (θ*ε - θ^2/2*((2*(log q/n)*U + 1) * (2*(log U)^2/L))) := by
    rw [hread]
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    all_goals
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div,log_mul,log_exp,log_one]
      linarith
  have herr : contacts q b U n δ * (log U/L) + U * (log U/L * (log q / n)) ≤ ε := by
    rw [one,one_mul]
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    all_goals
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div,log_mul]
      linarith
  refine ⟨⟨hb,hm,L0,Z,n0,d0,θ0,?_,hw,hcard,herr,?_,?_,?_,?_,?_⟩,one⟩
  all_goals
    first
    | rw [← log_lt_log_iff (by positivity) (by positivity)]
    | rw [← log_le_log_iff (by positivity) (by positivity)]
  all_goals
    try simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    try push_cast
    linarith

/-- No integrality condition on q or b is needed for the finite inequalities. -/
theorem of_size {q b : ℝ} {J : ℕ} (hq : 1 < q) (hJ : 128 ≤ J)
    (hb : 1 < b) (hw : 4 * log q ≤ log b) (hbig : 10 ≤ log b)
    (blo : -log b ≤ log (log q)) (hj : (2 * (J:ℝ))^2 ≤ b) :
    let m := b^J
    let X := m^2 * b^100
    let θ := m * b^49 * exp (log (log m)/2) / log (X*b^2)
    Bounds q b m (X/b^2) (X*b^2) (m^3) (1/m^32) θ (8*log m/θ) ∧
    contacts q b (X*b^2) (m^3) (1/m^32) = 1 := by
  have h : 128 ≤ (J:ℝ) := by exact_mod_cast hJ
  have b0 := zero_lt_one.trans hb
  refine parameters hq hb (by positivity) hw hbig ?_ ?_ blo rfl rfl rfl rfl rfl rfl
  · rw [log_pow]
    exact mul_le_mul_of_nonneg_right h (log_pos hb).le
  · rw [log_pow]
    exact log_budget (by linarith) hj

/-- Both copies of the rounding price fit the requested saving. -/
private theorem cost {b m U θ ξ : ℝ} {J : ℕ}
    (hJ : 128 ≤ J) (hb : 1 < b) (hξ : 0 < ξ)
    (hbig : 10 ≤ log b) (hj : (2 * (4 / ξ))^2 ≤ log b)
    (hfix : (10 + 2*log (2*(J:ℝ)+102))*2/ξ ≤ log b)
    (hm : m = b^J) (hu : U = m^2*b^100*b^2)
    (ht : θ = m * b^49 * exp (log (log m)/2) / log U) :
    2*(8*log m/θ) ≤ exp ((-(J:ℝ)-49+ξ)*log b) := by
  have b0 := zero_lt_one.trans hb
  have b1 := log_pos hb
  have m0 : 0 < m := hm.symm ▸ by positivity
  have h : 128 ≤ (J:ℝ) := by exact_mod_cast hJ
  have zm : log m = (J:ℝ)*log b := by rw [hm, log_pow]
  have hlo : 128*log b ≤ log m := by
    rw [zm]
    exact mul_le_mul_of_nonneg_right h b1.le
  have m1 : 1 ≤ log m := by linarith
  have m2 : 0 < log m := by linarith
  have zu : log U = 2*log m + 102*log b := by
    rw [hu,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow]
    push_cast
    ring
  have Z : 0 < log U := by linarith
  have θ0 : 0 < θ := ht.symm ▸ by positivity
  have zt : log θ = log m + 49 * log b + log (log m)/2 - log (log U) := by
    rw [ht,log_div (by positivity) Z.ne',log_mul (by positivity) (by positivity),log_exp,
      log_mul m0.ne' (by positivity),log_pow]
    norm_num
  have zzu : log (log U) = log (2*(J:ℝ)+102) + log (log b) := by
    rw [show log U = (2*(J:ℝ)+102)*log b by rw [zu,zm]; ring,
        log_mul (by positivity) b1.ne']
  have hlog := log_budget (by positivity : 0 < 4 / ξ) hj
  rw [div_mul_eq_mul_div] at hlog
  have hlog' := (div_le_iff₀ hξ).mp hlog
  have hfix' := (div_le_iff₀ hξ).mp hfix
  have lowm := log_nonneg m1
  have highm := log_le_log m2 (by linarith : log m ≤ log U)
  have h2 := log_le_self (by norm_num : (0:ℝ) ≤ 2)
  have h8 := log_le_self (by norm_num : (0:ℝ) ≤ 8)
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) only [log_div,log_mul,log_exp]
  linarith

/-- The construction holds for every sufficiently large integer b.
No extra condition b^J = q^u is required. -/
theorem eventual {q ξ : ℝ} {J : ℕ} (hq : 1 < q) (hJ : 128 ≤ J) (hξ : 0 < ξ) :
    ∀ᶠ b : ℕ in atTop,
      let m := b^J
      let X := (m:ℝ)^2 * (b:ℝ)^100
      let θ := (m:ℝ) * b^49 * exp (log (log m)/2) / log (X*b^2)
      let ε := 8*log m/θ
      Bounds q b m (X/b^2) (X*b^2) ((m^3:ℕ):ℝ) (1/(m:ℝ)^32) θ ε ∧
      contacts q b (X*b^2) ((m^3:ℕ):ℝ) (1/(m:ℝ)^32) = 1 ∧
      0 < ε ∧ 2*ε ≤ exp ((-(J:ℝ)-49+ξ)*log b) := by
  have hcast : Tendsto (fun b : ℕ => (b:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  filter_upwards [hcast.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_ge_atTop (4*log q)),
    hlog.eventually (eventually_ge_atTop 10),
    hlog.eventually (eventually_ge_atTop (-log (log q))),
    hcast.eventually (eventually_ge_atTop ((2*(J:ℝ))^2)),
    hlog.eventually (eventually_ge_atTop ((2*(4/ξ))^2)),
    hlog.eventually (eventually_ge_atTop ((10+2*log (2*(J:ℝ)+102))*2/ξ))]
    with b hb hw hbig hlo hj hvar hfix
  change 1 < (b:ℝ) at hb
  change -log (log q) ≤ log b at hlo
  have blo : -log b ≤ log (log q) := by linarith
  dsimp
  push_cast
  obtain ⟨h,one⟩ := of_size hq hJ hb hw hbig blo hj
  refine ⟨h,one,div_pos (mul_pos (by norm_num) ?_) h.angle,?_⟩
  · rw [log_pow]
    exact mul_pos (by exact_mod_cast (by omega : 0 < J)) (log_pos hb)
  · exact cost hJ hb hξ hbig hvar hfix rfl rfl rfl

/-- Parameters in the order required by the simultaneous capture lemma. -/
theorem exists_bounds {q ξ : ℝ} {J : ℕ} (hq : 1 < q) (hJ : 100000 ≤ J) (hξ : 0 < ξ) :
    ∀ᶠ b : ℕ in atTop,
      let m := b^J
      let X := (m:ℝ)^2 * (b:ℝ)^100
      ∃ (n : ℕ) (δ θ ε : ℝ),
        Bounds q b m (X/b^2) (X*b^2) n δ θ ε ∧
          ε ≤ exp ((-(J:ℝ)-49+ξ)*log b) := by
  filter_upwards [eventual hq (show 128 ≤ J from by omega) hξ] with b hb
  obtain ⟨h,_,hp,he⟩ := hb
  exact ⟨(b^J)^3,_,_,_,h,le_trans (by linarith only [hp]) he⟩

end FieldTarget.OrbitDenseSharp

#print axioms FieldTarget.OrbitDenseSharp.of_size
#print axioms FieldTarget.OrbitDenseSharp.eventual
#print axioms FieldTarget.OrbitDenseSharp.exists_bounds

/- Widened sampling window and translation -/
/-!
The sampling estimate with a full logarithmic window up to two periods at
either end. The midpoint proof, finite exposure and simultaneous choice
are adapted from the Orbit sources in L37/port-source/grid435/src.
They use the OpenAI math mesh and period interface in Primes/Round.
-/
namespace PrimeOrb.Continuous.Rounding
open FieldTarget Real Finset Filter
open FieldTarget.OrbitExposure (center)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
set_option maxHeartbeats 1300000
set_option maxRecDepth 6200
variable {ι : Type*} {B R U V M δ θ ε : ℝ} {N : ℕ}

/- Adapted from OrbitExposure.lean, SHA-256 5b240a0151efb2b03a4520f19d0742eb019b29844cefc1f8fc9553f3305a50dc -/
theorem locate (g : Mesh B N) (_hR : 4*B ≤ R)
    (K : Finset ℤ) (hK : ∀ k : ℤ, k ∈ K ↔ -R ≤ (k:ℝ)*B ∧ (k:ℝ)*B+B ≤ R)
    {y : ℝ} (hy : |y| ≤ R-2*B)
    (away : ¬∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |y - g.left i k| ≤ δ) :
    ∃ (i : Fin N) (k : ℤ), k ∈ K ∧
      (g.left i k + δ ≤ y ∧ y ≤ g.right i k - δ) ∧
      |y - (center g i + (k:ℝ)*B)| ≤ B/N := by
  obtain ⟨i,k,hl,hr⟩ := g.cover y
  obtain ⟨ha,hb⟩ := g.bounds i k
  obtain ⟨h₀,h₁⟩ := abs_le.mp hy
  have hB := g.period_pos
  have hk : k ∈ K := (hK k).mpr (by constructor <;> linarith)
  have left : δ < |y - g.left i k| :=
    lt_of_not_ge fun h => away ⟨i,k,abs_le.mpr (by constructor <;> linarith),h⟩
  have right : δ < |y - g.right i k| := by
    obtain ⟨j,l,h,he⟩ := g.right_eq_left i k
    have hl' : |(l:ℝ)*B| ≤ R := by
      rcases h with rfl|rfl <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
    rw [he]
    exact lt_of_not_ge fun h => away ⟨j,l,hl',h⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at left
  rw [abs_of_nonpos (sub_nonpos.mpr hr)] at right
  refine ⟨i,k,hk,⟨by linarith,by linarith⟩,?_⟩
  have eq : center g i + (k:ℝ)*B = (g.left i k + g.right i k)/2 := by
    unfold center Mesh.left Mesh.right
    ring
  rw [eq,abs_le]
  constructor <;> linarith only [hl,hr,(g.length i k).2]

/- Adapted from OrbitDenseExposure.lean, SHA-256 e12ee14ad15bd553432e009b4e01fc991edc122f7393d85f01cba91ae9ad5a5d -/
theorem bound (g : Mesh B N) (P : Finset ι) (x w W' : ι → ℝ)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hR : 4*B ≤ R) {C : ℝ}
    (hbulk : ∀ (t : ℝ) (S : Finset ι), S ⊆ P →
      (∀ p ∈ S, ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |x p+t-g.left i k| ≤ δ) →
      (S.card:ℝ) ≤ C)
    (K : Finset ℤ) (hK : ∀ k : ℤ, k ∈ K ↔ -R ≤ (k:ℝ)*B ∧ (k:ℝ)*B+B ≤ R)
    (t : ℝ) (hread : ∀ p ∈ P, W' p = if |x p + t| ≤ R-2*B then W (x p+t) else 0) :
    (∑ p ∈ P, w p * W' p) ≤
      (∑ i, ∑ k ∈ K, W (center g i + (k:ℝ)*B) * g.score P x w δ i k t) +
      (C*M + (∑ p ∈ P, w p)*(B/N)) := by
  classical
  let bad (p : ι) := ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |x p + t - g.left i k| ≤ δ
  let S := P.filter bad
  have hcount : (S.card : ℝ) ≤ C := hbulk t S (filter_subset _ _)
    (fun _ hp => (mem_filter.mp hp).2)
  have hbad : (∑ p ∈ P, if bad p then w p else 0) ≤ C*M := by
    rw [← sum_filter]
    have h := sum_le_card_nsmul S w M (fun p hp => (hw p (mem_filter.mp hp).1).2)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hcount hM)
  let A (p : ι) (i : Fin N) (k : ℤ) :=
    W (center g i + (k:ℝ)*B) * if g.left i k + δ ≤ x p+t ∧ x p+t ≤ g.right i k-δ then w p else 0
  have hB := g.period_pos
  have hstep (p : ι) (hp : p ∈ P) :
      w p * W' p ≤ (∑ i, ∑ k ∈ K, A p i k) +
        ((if bad p then w p else 0) + w p * (B/N)) := by
    have h0 := (hw p hp).1
    have hA (i : Fin N) (k : ℤ) : 0 ≤ A p i k :=
      mul_nonneg (hW _) (by split <;> [exact h0; exact le_rfl])
    have ha : 0 ≤ ∑ i, ∑ k ∈ K, A p i k :=
      sum_nonneg fun i _ => sum_nonneg fun k _ => hA i k
    have ht : 0 ≤ w p * (B/N) := by positivity
    rw [hread p hp]
    by_cases h : bad p
    · rw [ite_eq_left h]
      refine le_trans (mul_le_of_le_one_right h0 ?_) (by linarith only [ha,ht])
      split <;> [apply hW'; exact zero_le_one]
    rw [ite_eq_right h]
    split
    · rename_i hy
      obtain ⟨i,k,hk,hit,hd⟩ := locate g hR K hK hy h
      have row : A p i k ≤ ∑ j, ∑ l ∈ K, A p j l :=
        (single_le_sum (f := A p i) (fun l _ => hA i l) hk).trans
          (single_le_sum (f := fun j => ∑ l ∈ K, A p j l)
            (fun j _ => sum_nonneg fun l _ => hA j l) (mem_univ i))
      unfold A at row
      rw [ite_eq_left hit,mul_comm] at row
      have step := (hlip (x p+t) (center g i + (k:ℝ)*B)).trans (add_le_add le_rfl hd)
      have hwstep := mul_le_mul_of_nonneg_left step h0
      rw [mul_add] at hwstep
      linarith only [hwstep,row]
    · rw [mul_zero]
      exact add_nonneg ha (add_nonneg le_rfl ht)
  have htotal := sum_le_sum hstep
  simp only [sum_add_distrib, ← sum_mul] at htotal
  refine htotal.trans (add_le_add ?_ (add_le_add hbad le_rfl))
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  unfold A Mesh.score
  rw [mul_sum]

/- Adapted from OrbitDenseSample.lean, SHA-256 4a9cd49967f23995d2db55b169b18350c42cae45627edf0abdd0863631d284b5 -/
theorem simultaneous (g : Mesh B N) (P : Finset ι) (x w : ι → ℝ)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z+k*B) ≤ 1)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hR : 4*B ≤ R) {C : ℝ}
    (hbulk : ∀ (t : ℝ) (S : Finset ι), S ⊆ P →
      (∀ p ∈ S, ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |x p+t-g.left i k| ≤ δ) →
      (S.card:ℝ) ≤ C)
    (hδ : 0 < δ) (hθ : 0 < θ) (hU : 0 < U)
    (hspace : ∀ p ∈ P, ∀ r ∈ P, p ≠ r → 1/U ≤ |x p - x r|)
    (hv : (2*(B/N)*U+1) * (∑ p ∈ P, (w p)^2) ≤ V) (hP : (P.card:ℝ) ≤ U)
    (hc : 2*((N:ℝ)*(2*R/B)*U)+1 ≤ exp (θ*ε - θ^2/2*V)) :
    ∃ a : Fin N → ℤ, (∀ i, -R ≤ g.left i (a i) ∧ g.right i (a i) ≤ R) ∧
      ∀ t : ℝ, (∑ p ∈ P, w p * if |x p+t| ≤ R-2*B then W (x p+t) else 0) ≤
        ((∑ i, g.score P x w δ i (a i) t) + ε) +
          (C*M + (∑ p ∈ P, w p) * (B/N)) := by
  have hB := g.period_pos
  obtain ⟨K,hK,hsize,hmem⟩ := OrbitPeriods.choose hB hR
  let u (i : Fin N) (k : ℤ) := W (OrbitExposure.center g i + k*B)
  have hcount := (OrbitPeriods.event_bound (N := N) hB (by linarith : 0 ≤ R) hsize hP).trans hc
  obtain ⟨a,ha,h⟩ := OrbitDenseSample.all_shifts g P x w K hK u (fun _ _ _ => hW _) (fun _ => hprob _ _)
    (fun p hp => (hw p hp).1) hδ hθ hU hspace hv hcount
  refine ⟨a,fun i => ?_,fun t => ?_⟩
  · obtain ⟨hl,hr⟩ := (hmem _).mp (ha i)
    exact ⟨hl.trans (g.bounds _ _).1,(g.bounds _ _).2.trans hr⟩
  · have h1 (z : ℝ) : W z ≤ 1 := by simpa using hprob z {0}
    exact (bound g P x w (fun p => if |x p+t| ≤ R-2*B then W (x p+t) else 0)
      W hW h1 hlip hM hw hR hbulk K hmem t (fun _ _ => rfl)).trans (add_le_add (h t) le_rfl)

/- Adapted from OrbitWindow.lean, SHA-256 38c57e207af8ebba8e1dc554f5a214ee49de15765388435bdf30045ea63cfc09 -/
theorem support {v X b t : ℝ} (hv : 0 < v) (hX : 0 < X) (hb : 1 < b)
    (ht : |t| ≤ log b) (h : |log v - log X + t| ≤ log b) :
    |log v - log X| ≤ 2 * log b ∧ X/b^2 ≤ v ∧ v ≤ X*b^2 := by
  have h0 := zero_lt_one.trans hb
  have hr := log_pos hb
  have ha : |log v - log X| ≤ 2 * log b := by
    have h' := abs_add_le (log v - log X + t) (-t)
    rw [← sub_eq_add_neg,add_sub_cancel_right,abs_neg] at h'
    linarith
  refine ⟨ha,?_,?_⟩
  · rw [← log_le_log_iff (by positivity) hv, log_div hX.ne' (by positivity),log_pow]
    push_cast
    linarith [(abs_le.mp ha).1]
  · rw [← log_le_log_iff hv (by positivity), log_mul hX.ne' (by positivity),log_pow]
    push_cast
    linarith [(abs_le.mp ha).2]

/- Adapted from OrbitDenseRound.lean, SHA-256 ffb0cf8d9683b55389d928bfe5cb77f8a3a97dd5a832251f2eda398b1efa9c7d -/
theorem capture {q b m N : ℕ} {δ θ ε : ℝ} (hq : 2 ≤ q)
    (h : OrbitDenseRates.Bounds q b m (Xval b m/(b:ℝ)^2) (Xval b m*(b:ℝ)^2) N δ θ ε)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z) (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z+k*log q) ≤ 1)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p, w p ≤ log p.val / p.val) :
    ∃ L core, RegularL b m q L core ∧ L.card = N ∧ core.card = N ∧
      core.logLength = log q - N*(2*δ) ∧
      ∀ s : ℝ, s ∈ Set.Icc (1/(b:ℝ)) b →
      (∑' p, w p * if |log p.val - log (Xval b m) + log s| ≤ log b - 2 * log q
        then W (log p.val - log (Xval b m) + log s) else 0) ≤
      core.weight (s / Xval b m) w + 2*ε := by
  let X := Xval b m
  let U := X*(b:ℝ)^2
  let A := X/(b:ℝ)^2
  let x (p : Nat.Primes) := log p.val - log X
  let M := log U / A
  have hb := zero_lt_one.trans h.b_gt
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hX : 0 < X := by
    change 0 < (m:ℝ)^2 * (b:ℝ)^100
    exact mul_pos (pow_pos h.m_pos _) (pow_pos hb _)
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
  let C := OrbitDenseRates.contacts q b U N δ
  have hex : ∃ g : Mesh (log q) N, ∀ (t : ℝ) (S : Finset Nat.Primes), S ⊆ P →
      (∀ p ∈ S, ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*log q| ≤ log b ∧ |x p+t-g.left i k| ≤ δ) →
      (S.card:ℝ) ≤ C := by
    unfold C OrbitDenseRates.contacts
    split
    · rename_i hgap
      obtain ⟨g,free⟩ := GlobalSquareMesh.make hq h.b_gt.le h.n_pos hu hgap
      exact ⟨g,OrbitDenseExposure.single (free P X fun p hp' =>
        ⟨by exact_mod_cast h.primes.trans_le (hp _ hp').1,(hp _ hp').2⟩)⟩
    · have hn := h.n_pos
      obtain ⟨g,_⟩ := GlobalSquareMesh.make (δ := 0) hq h.b_gt.le hn hu
        (by rw [mul_zero]; positivity)
      exact ⟨g,OrbitCrowd.strips g P x hu h.d_pos.le h.window hsep⟩
  obtain ⟨g,bulk⟩ := hex
  have hmax (p) (hp' : p ∈ P) : w p ∈ Set.Icc 0 M :=
    ⟨hw p,(hw' p).trans (OrbitWeights.point ha (le_refl (log U)) h.z_pos (hp p hp'))⟩
  have htail := OrbitWeights.tail ha (le_refl (log U)) h.z_pos hw hw' hp
  have hB := log_pos (by exact_mod_cast hq : 1 < (q:ℝ))
  have hv := mul_le_mul_of_nonneg_left htail
    (by positivity : 0 ≤ 2*(log q/N)*U + 1)
  obtain ⟨a,bounds,read⟩ := simultaneous g P x w W hW hlip hprob
    hM hmax h.window bulk h.d_pos h.angle hu hsep hv pc h.events
  have count : N ≤ m^100 := by exact_mod_cast h.count
  obtain ⟨L,core,hl,_,readCore,lc,cc,size⟩ :=
    OrbitBands.pair hb hq0 g bounds count h.d_pos h.small h.buffer h.loss
  have mass : ∑ p ∈ P, w p ≤ U * M := by
    have hv := sum_le_card_nsmul P w M (fun p hp' => (hmax p hp').2)
    rw [nsmul_eq_mul] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right pc hM)
  have budget : C*M + (∑ p ∈ P, w p)*(log q/N) ≤ ε := by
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
      (support (by exact_mod_cast p.property.pos) hX h.b_gt ht (by linarith only [hh,hB])).2)


/-- This is a single fundamental band and core for every shift s. A translation
of the test function costs no Lipschitz factor or period mass. -/
theorem translate {q b m N : ℕ} {δ θ ε a V T : ℝ} (hq : 2 ≤ q)
    (h : OrbitDenseRates.Bounds q b m (Xval b m/(b:ℝ)^2) (Xval b m*(b:ℝ)^2) N δ θ ε)
    (tid : T + 2*a = log (Xval b m)) (rad : V+|a| ≤ log b - 2*log q)
    (W : ℝ → ℝ) (hW : ∀ z, 0 ≤ W z) (hlip : ∀ a b, W a ≤ W b + |a-b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z+k*log q) ≤ 1)
    (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p, w p ≤ log p.val / p.val) :
    ∃ L core, RegularL b m q L core ∧
      ∀ s : ℝ, s ∈ Set.Icc (1/(b:ℝ)) b →
      (∑' p, w p * if |log p.val - T + (log s-a)| ≤ V
        then W (log p.val - T + (log s-a)) else 0) ≤
      core.weight (s / Xval b m) w + 2*ε := by
  have prob (z : ℝ) (S : Finset ℤ) : ∑ k ∈ S, W (z+k*log q+a) ≤ 1 := by
    have eq (k : ℤ) : z+k*log q+a = z+a+k*log q := by ring
    simp_rw [eq]
    exact hprob _ _
  obtain ⟨L,core,reg,_,_,_,read⟩ := capture hq h (fun z => W (z+a))
    (fun z => hW _) (fun x y => by simpa only [add_sub_add_right_eq_sub] using hlip (x+a) (y+a))
    prob w hw hw'
  refine ⟨L,core,reg,fun s hs => ?_⟩
  have hb := zero_lt_one.trans h.b_gt
  have hq0 : 0 ≤ log q := (log_pos (by exact_mod_cast hq : 1 < (q:ℝ))).le
  let X := Xval b m
  have hX : 0 < X := by
    change 0 < (m:ℝ)^2 * (b:ℝ)^100
    exact mul_pos (pow_pos h.m_pos _) (pow_pos hb _)
  have ht : |log s| ≤ log b := by
    have h1 := log_le_log (by positivity) hs.1
    rw [one_div,log_inv] at h1
    exact abs_le.mpr ⟨h1,log_le_log (lt_of_lt_of_le (by positivity) hs.1) hs.2⟩
  obtain ⟨P,_,_,mem⟩ := OrbitWindow.interval (show 0 < X/(b:ℝ)^2 by positivity)
    (show 0 < X*(b:ℝ)^2 by positivity)
  have id (p : Nat.Primes) : log p.val - T + (log s-a) = log p.val - log X + log s + a := by
    unfold X
    linarith only [tid]
  have imp (p : Nat.Primes) (hp : |log p.val - T + (log s-a)| ≤ V) :
      |log p.val - log X + log s| ≤ log b - 2*log q := by
    rw [id p] at hp
    have d := abs_sub (log p.val - log X + log s + a) a
    rw [add_sub_cancel_right] at d
    exact d.trans ((add_le_add_left hp |a|).trans rad)
  have inside (p : Nat.Primes) (hp : |log p.val - log X + log s| ≤ log b - 2*log q) :
      p ∈ P := (mem p).mpr (support (by exact_mod_cast p.property.pos) hX h.b_gt ht
        (by linarith only [hp,hq0])).2
  refine le_trans ?_ (read s hs)
  rw [tsum_eq_sum (s := P),tsum_eq_sum (s := P)]
  · refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw p)
    split
    · rename_i hit
      rw [ite_eq_left (imp p hit),id p]
    · split <;> [apply hW; exact le_rfl]
  · intro p hp
    rw [ite_eq_right (fun hx => hp (inside p hx)),mul_zero]
  · intro p hp
    rw [ite_eq_right (fun hx => hp (inside p (imp p hx))),mul_zero]

end PrimeOrb.Continuous.Rounding
#print axioms PrimeOrb.Continuous.Rounding.locate
#print axioms PrimeOrb.Continuous.Rounding.bound
#print axioms PrimeOrb.Continuous.Rounding.simultaneous
#print axioms PrimeOrb.Continuous.Rounding.support
#print axioms PrimeOrb.Continuous.Rounding.capture
#print axioms PrimeOrb.Continuous.Rounding.translate

/- Gaussian lower estimate -/
/-!
From a pole in the indicated open strip to a family of regular intervals.
The time origin is translated in both variables. All widths and regularity
constants are chosen before the base q. The contour argument adapts
FieldTarget.AxisMean.select, AxisMean.lean SHA-256 7dc975ae03c5488f652ad81910ae2602dd4e21021a27ce68a516b32439a9f373.
The single reading lets us pack the arcs directly, with no polynomial approximation.
The selection and Gaussian interfaces are from OpenAI math, Primes/Select
and Primes/Gaussian, version 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace PrimeOrb.Continuous.Shift
open FieldTarget
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection (score phase)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open scoped ComplexConjugate
open Filter Real Set Topology FieldTarget.OrbitGauss
set_option maxHeartbeats 1600000
set_option maxRecDepth 6100
private theorem margin {A B δ : ℝ} (hAB : A < B) (he : -1/2 + 3*δ ≤ A)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ T : ℝ in atTop, 0 < T ∧
      6 * exp (A*T) + C * exp ((-1/2 + 3*δ)*T) ≤ exp (B*T) := by
  have hl : Tendsto (fun T : ℝ => exp ((B-A)*T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hAB))
  filter_upwards [eventually_gt_atTop 0, hl.eventually (eventually_ge_atTop (6 + C))] with T ht hx
  refine ⟨ht,?_⟩
  have h := mul_le_mul_of_nonneg_right hx (exp_pos (A*T)).le
  rw [← exp_add,show (B-A)*T + A*T = B*T by ring] at h
  linarith only [h,mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right he ht.le)) hC]

/- Adapted from OrbitGaussUniform.lean, SHA-256 41d2b526d4eb2744327009278f0ce86d637ff6868ddce08a40e5843d6960f40d -/
private theorem widths (c : ℝ) (z : ℂ)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ A : ℂ, (z.im = 0 → A.arg = 0) →
      ∀ T t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), κ ≤ cos (A.arg + (phase c T u z).im) := by
  by_cases hz : z.im = 0
  · refine ⟨1,1,one_pos,one_pos,fun A harg T t => ⟨t,le_rfl,le_rfl,fun u _ => ?_⟩⟩
    simpa [phase, harg hz, hz, pow_two] using hκ1.le
  have hα := arccos_pos.mpr hκ1
  have hp := arccos_lt_pi_div_two.mpr hκ
  have hf := abs_pos.mpr hz
  refine ⟨2*π/|z.im| + 2*(arccos κ/|z.im|), 2*(arccos κ/|z.im|),
    by positivity, by positivity, fun A _ T t => ?_⟩
  obtain ⟨x,hl,hu,h⟩ := OrbitPhase.arc hz hα hp (A.arg + (phase c T 0 z).im) t
  refine ⟨x,hl,hu,fun u hmem => ?_⟩
  have hlin : A.arg + (phase c T u z).im =
      A.arg + (phase c T 0 z).im - z.im*u := by simp [phase]; ring
  rw [hlin]
  simpa only [cos_arccos (by linarith : -1 ≤ κ) hκ1.le] using h u hmem


def Read (q d : ℕ) (w : Nat.Primes → ℝ) (T u V : ℝ) (W : ℝ → ℝ) (E : ℝ) : Prop :=
  log q / d + 6*E ≤ ∑' p : Nat.Primes, w p * (if |log p.val - T + u| ≤ V
    then W (log p.val - T + u) else 0)

theorem high {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d : ℕ} {ρ : ℂ} {A α σ : ℝ}
    (han : PrimeAnalytic w r d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (r x).re)
    (hρ₁ : ρ.re < 1) (hpole : r ρ ≠ 0)
    (ha : -1/2 < A) (hcost : A < ρ.re-1)
    (hα : 0 ≤ α) (hσ : 0 < σ) :
    ∃ k > 0, ∀ q : ℕ, 1 < q → ∀ᶠ T : ℝ in atTop,
      ∀ b m : ℕ, 1 ≤ b → 1/k ≤ log m → log m ≤ T → (α+σ)*T ≤ log b →
        ∃ (H : Band) (W : ℝ → ℝ), RegularH b m k H ∧
          (∀ z, 0 ≤ W z) ∧ (∀ x y, W x ≤ W y + |x-y|) ∧
          (∀ z (s : Finset ℤ), ∑ j ∈ s, W (z+j*log q) ≤ 1) ∧
          ∀ s ∈ H.carrier, Read q d w T (log s-α*T) (σ*T) W (exp (A*T)) := by
  classical
  let δ := min σ (min (1/2000) ((A+1/2)/4))
  have hδ : 0 < δ := by
    have : 0 < A+1/2 := by linarith
    unfold δ
    positivity
  have hδσ : δ ≤ σ := min_le_left ..
  have hδ₁ : δ < 1/1000 :=
    ((min_le_right ..).trans (min_le_left ..)).trans_lt (by norm_num)
  have he : -1/2 + 3*δ ≤ A := by
    have le : δ ≤ (A+1/2)/4 := (min_le_right ..).trans (min_le_right ..)
    linarith
  obtain ⟨B,hB,hpoleB⟩ := exists_between hcost
  have hnear : ∀ᶠ c in 𝓝[>] (0 : ℝ), B < score c ρ 0 := by
    have hc : Continuous (fun c => score c ρ 0) := by unfold score; fun_prop
    have h0 : B < score 0 ρ 0 := by simpa [score] using hpoleB
    exact (hc.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have hn : ∀ᶠ c : ℝ in 𝓝[>] 0, c ∈ Ioc 0 (δ^2/10^12) :=
    eventually_mem_set.mpr (Ioc_mem_nhdsGT (by positivity))
  obtain ⟨c,⟨hc,hc'⟩,hscore⟩ := (hn.and hnear).exists
  have hρ : 1/2 + δ < ρ.re := by linarith
  obtain ⟨S,hρS,hS,hnz,hbox⟩ := boxes
    (G := Unit) (w := fun _ => w) (r := fun _ => r)
    (fun _ => han) hδ hδ₁ hc hρ hρ₁ ⟨(),hpole⟩
  obtain ⟨z,hz,lo,hi,gap,hlo,hwidth,hhi,hgap,hdom⟩ := OrbitLeader.leading_score hc hδ hρS hscore
  obtain ⟨hz₁,hz₂⟩ := hS z hz
  obtain ⟨_,hg⟩ := hnz z hz
  have harg (him : z.im = 0) : (r z).arg = 0 := by
    have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
    exact Complex.arg_eq_zero_iff.mpr ⟨by simpa only [he] using hreal z.re hz₁ hz₂,
      Complex.conj_eq_iff_im.mp (by rw [← han.conj hz₁, Complex.conj_eq_iff_im.mpr him])⟩
  obtain ⟨a,H₀,F,hF,hbox'⟩ := hbox ()
  have hone : (1:ℂ) ∉ S := fun hy => by simpa using (hS 1 hy).2
  obtain ⟨L,ℓ,hL,hℓ,hwin⟩ : ∃ L ℓ : ℝ, 0 < L ∧ 0 < ℓ ∧ ∀ A : ℂ,
      (z.im = 0 → A.arg = 0) → ∀ T t : ℝ, ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧
      ∀ u ∈ Icc x (x + ℓ), 1/2 ≤ cos (A.arg + (phase c T u z).im) :=
    widths c z (κ := 1/2) (by norm_num) (by norm_num)
  obtain ⟨k,hk,hpack⟩ := OrbitPacking.pack (lo := lo+α) (hi := hi+α)
    (by linarith) (by linarith) hL hℓ
  refine ⟨k,hk,fun q hq => ?_⟩
  have hq' : 0 < log q := log_pos (by exact_mod_cast hq)
  obtain ⟨K,hK,hread⟩ := reading hbox' hF hone hδ hδ₁ hc hc' hq'
  let C (y : ℂ) := r y * intervalFactor (log q) y
  have hne : C z ≠ 0 := mul_ne_zero hg (intervalFactor_ne_zero hq' hz₂)
  have hconj : C (conj z) = conj (C z) := by
    unfold C
    rw [map_mul,han.conj (hS z hz).1,intervalFactor_conj hq'.le]
  have harg' (him : z.im = 0) : (C z).arg = 0 := by
    have hi : (C z).im = 0 := Complex.conj_eq_iff_im.mp
      (by rw [← hconj,Complex.conj_eq_iff_im.mpr him])
    obtain ⟨hre,him'⟩ := Complex.arg_eq_zero_iff.mp (harg him)
    refine Complex.arg_eq_zero_iff.mpr ⟨?_,hi⟩
    simp only [C,Complex.mul_re,him',zero_mul,sub_zero]
    exact mul_nonneg hre (intervalFactor_pos hq' him).le
  have hd := OrbitPhase.sum_lower_bound (c := c) (B := B) hz C hne hconj hgap
  filter_upwards [hd, (tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop 2),
    (tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop (4*log q)),
    margin hB he (mul_nonneg hq'.le hK)] with T hd hv hbuf hmargin
  intro b m hb hm hmT hZ
  obtain ⟨hT,hgain⟩ := hmargin
  change 2 ≤ c*T at hv
  change 4*log q ≤ δ*T at hbuf
  have hmain : r 1 = 1 / (d : ℂ) := by simpa using han.boundary 1 (by simp)
  have hmain' : log q / d = log q * (r 1).re := by
    rw [hmain, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re, mul_one_div]
  let P (t : ℝ) := Read q d w T (t-α*T) (σ*T) (weight (log q) (c*T)) (exp (A*T))
  have windows (t : ℝ) (ht : (lo+α)*T ≤ t) (ht' : t+L ≤ (hi+α)*T) :
      ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ v ∈ Icc x (x + ℓ), P v := by
    obtain ⟨x,hx,hx',hw⟩ := hwin (C z) harg' T (t-α*T)
    refine ⟨x+α*T,by linarith only [hx],by linarith only [hx'],fun v pv => ?_⟩
    let u := v-α*T
    have hu : u ∈ Icc x (x+ℓ) :=
      ⟨by unfold u; linarith only [pv.1],by unfold u; linarith only [pv.2]⟩
    have hlow : lo*T ≤ u := by linarith only [ht,hx,hu.1]
    have hhigh : u ≤ hi*T := by linarith only [ht',hx',hu.2]
    have hu₀ := (mul_pos hlo hT).le.trans hlow
    have huδ := hhigh.trans (mul_le_mul_of_nonneg_right hhi.le hT.le)
    have hr : δ*T/2 ≤ σ*T := by
      linarith only [mul_le_mul_of_nonneg_right hδσ hT.le,mul_pos hδ hT]
    have hbound := hread T hv hbuf u (σ*T) hu₀ huδ hr
    obtain ⟨hl,hr⟩ := hdom (u/T) ⟨(le_div_iff₀ hT).mpr hlow,(div_le_iff₀ hT).mpr hhigh⟩
    have hsum := hd u hl hr (hw u hu)
    unfold P Read
    refine le_trans ?_ (sub_le_iff_le_add.mpr hbound)
    rw [hmain', add_sub_assoc]
    exact add_le_add le_rfl (le_sub_iff_add_le.mpr (hgain.trans hsum))
  have hr : (hi+α)*T ≤ log b := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hT.le) hZ
    linarith only [hhi,hδσ]
  obtain ⟨H,hreg,hgood⟩ := hpack b m T P hb hm hmT hr windows
  have hv' : 1 ≤ c*T := by linarith
  refine ⟨H, weight (log q) (c*T), hreg, weight_nonneg hq'.le _,
    fun x y => sub_le_iff_le_add'.mp (abs_le.mp (weight_lipschitz hv' (log q) x y)).2,
    weight_periodic_sum hq'.le (lt_of_lt_of_le zero_lt_one hv'),?_⟩
  exact fun s hs => (hgood s hs).2

end PrimeOrb.Continuous.Shift

#print axioms PrimeOrb.Continuous.Shift.high

/- The lower end of the prime band -/
namespace PrimeOrb.Continuous.Shift
open FieldTarget Filter Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400

def UpperPower (θ : ℝ) (Δ : ℕ → ℝ) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∀ᶠ b : ℕ in atTop, Δ b ≤ exp ((-θ+ξ)*log b)

structure Choice (J : ℕ) (θ β : ℝ) where
  D : ℝ
  A : ℝ
  α : ℝ
  σ : ℝ
  ξ : ℝ
  length : (J:ℝ) ≤ D
  pos : 0 < D
  start : 0 ≤ α
  width : 0 < σ
  margin : 0 < ξ
  fit : (α+σ)*D < 1
  identity : D+2*α*D = 2*J+100
  low : -1/2 < A
  high : A < β-1
  rate : -θ+ξ ≤ A*D

/-- Move the center towards X/b² and keep positive margins in both windows. -/
theorem parameters {J : ℕ} {θ β : ℝ} (ht : θ ≤ (J:ℝ)+49)
    (h : 1-θ/(2*J+98) < β) (hu : β < 1) : Nonempty (Choice J θ β) := by
  let D₀ : ℝ := 2*J+98
  have hp : 0 < D₀ := by unfold D₀; positivity
  have h₀ : (1-β)*D₀ < θ := (lt_div_iff₀ hp).mp (by dsimp [D₀]; linarith)
  have hp' : 1/2 ≤ 1-θ/D₀ := by
    rw [le_sub_comm,div_le_iff₀ hp]
    unfold D₀
    linarith
  let s := min (1/2) ((θ-(1-β)*D₀)/4)
  have sp : 0 < s := lt_min (by norm_num) (by linarith)
  have sl : s ≤ 1/2 := min_le_left ..
  have sh : s ≤ (θ-(1-β)*D₀)/4 := min_le_right ..
  let D := D₀ + 2*s
  have dp : 0 < D := by unfold D; positivity
  have gb : 0 < β := by change 1-θ/D₀ < β at h; linarith
  have bd : -θ/D < β-1 := by
    rw [div_lt_iff₀ dp]
    unfold D
    nlinarith only [sp,sh,mul_pos gb sp]
  obtain ⟨A,ha,hb⟩ := exists_between bd
  have ah := (div_lt_iff₀ dp).mp ha
  refine ⟨⟨D,A,(1-s)/D,(s/2)/D,A*D+θ,?_,dp,?_,?_,?_,?_,?_,?_,hb,?_⟩⟩
  · unfold D D₀
    linarith [Nat.cast_nonneg (α := ℝ) J]
  · exact div_nonneg (by linarith) dp.le
  · positivity
  · linarith
  · rw [add_mul, div_mul_cancel₀ _ dp.ne',div_mul_cancel₀ _ dp.ne']
    linarith
  · rw [mul_assoc,div_mul_cancel₀ _ dp.ne']
    unfold D D₀
    ring
  · refine lt_trans ?_ ha
    rw [lt_div_iff₀ dp]
    unfold D D₀
    linarith only [sp,ht]
  · linarith

/-- The lower estimate holds on every sufficiently large integer scale b.
The admissibility equation enters only when we turn the data into a Scale. -/
theorem obstruction {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d J : ℕ} {ρ : ℂ}
    {θ : ℝ} {Δ : ℕ → ℝ} (han : PrimeAnalytic w r d)
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (r x).re)
    (hJ : 100000 ≤ J) (ht : θ ≤ (J:ℝ)+49) (hu : UpperPower θ Δ)
    (hρ : 1-θ/(2*J+98) < ρ.re) (hρ₁ : ρ.re < 1) (hpole : r ρ ≠ 0) :
    ∃ k > 0, ∀ q : ℕ, 1 < q → ∀ᶠ b : ℕ in atTop,
      ∃ H L core, RegularH b (b^J) k H ∧ RegularL b (b^J) q L core ∧
        ∀ s ∈ H.carrier, log q / d + Δ b ≤ core.weight (s / Xval b (b^J)) w := by
  obtain ⟨p⟩ := parameters ht hρ hρ₁
  obtain ⟨k,hk,hhigh⟩ := high han hreal hρ₁ hpole p.low p.high p.start p.width
  refine ⟨k,hk,fun q hq => ?_⟩
  have qpos : 1 < (q:ℝ) := by exact_mod_cast hq
  have ln : Tendsto (fun b : ℕ => log (b:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hm := ln.const_mul_atTop (show 0 < (J:ℝ) by exact_mod_cast (show 0 < J by omega))
  have hT := ln.const_mul_atTop p.pos
  have fit := ln.const_mul_atTop (sub_pos.mpr p.fit)
  filter_upwards [eventually_ge_atTop 2,
    hm.eventually (eventually_ge_atTop (1/k)),
    fit.eventually (eventually_ge_atTop (2*log q)),
    hT.eventually (hhigh q hq),hu _ p.margin,
    OrbitDenseSharp.exists_bounds qpos hJ p.margin] with b hb bm bg good be bounds
  let T := p.D * log b
  let m := b^J
  have hlog : 0 < log b := log_pos (by exact_mod_cast (show 1 < b by omega))
  have Tp : 0 < T := mul_pos p.pos hlog
  have ml : log (m:ℝ) = J*log b := by simp only [m,Nat.cast_pow,log_pow]
  have mT : log (m:ℝ) ≤ T := by
    rw [ml]
    exact mul_le_mul_of_nonneg_right p.length hlog.le
  have hs : (p.α+p.σ)*T ≤ log b - 2*log q := by
    change 2*log q ≤ (1-(p.α+p.σ)*p.D)*log b at bg
    unfold T
    linarith only [bg]
  obtain ⟨H,W,hH,wp,lip,prob,read⟩ :=
    good b m (by omega) (by rw [ml]; exact bm) mT (hs.trans
      (sub_le_self _ (by have := log_pos qpos; positivity)))
  obtain ⟨N,δ,t,ε,bounds,hε⟩ := bounds
  have tid : T + 2*(p.α*T) = log (Xval b m) := by
    rw [Xval,log_mul (pow_ne_zero 2 (by positivity)) (pow_ne_zero 100 (by positivity)),
      log_pow,log_pow,ml]
    push_cast
    unfold T
    linarith only [congrArg (fun x => x*log b) p.identity]
  have rad : p.σ*T + |p.α*T| ≤ log b - 2*log q := by
    rw [abs_of_nonneg (mul_nonneg p.start Tp.le),add_comm,← add_mul]
    exact hs
  obtain ⟨L,core,reg,cap⟩ := Rounding.translate hq bounds tid rad W wp lip prob w han.nonneg han.le
  refine ⟨H,L,core,hH,reg,fun s hs' => ?_⟩
  have hr := (read s hs').trans (cap s (hH.subset hs'))
  have step : exp ((-θ+p.ξ)*log b) ≤ exp (p.A*T) := by
    rw [exp_le_exp]
    unfold T
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right p.rate hlog.le
  have small : ε ≤ exp (p.A*T) := hε.trans (le_trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [ht]) hlog.le)) step)
  exact le_trans (add_le_add le_rfl (be.trans step))
    (by linarith only [hr, small, exp_pos (p.A*T)])

end PrimeOrb.Continuous.Shift
#print axioms PrimeOrb.Continuous.Shift.parameters
#print axioms PrimeOrb.Continuous.Shift.obstruction
