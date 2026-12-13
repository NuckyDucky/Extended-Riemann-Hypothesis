/-
Adapted from OpenAI math Primes/Round/Proof.lean, copyright OpenAI,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Uses SquareMesh.make at a larger eventual lower threshold.
-/
import SquareMesh
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Proof

namespace FieldTarget.SquareRound
open Filter Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
open private primeWindow log_separation smooth_support weight_bound from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Proof

private theorem roundScale {b m q N : ℕ} {δ : ℝ} (hq : 1 < (q : ℝ))
    (hq2 : 2 ≤ (q : ℝ)) (hbig : 27 * (q : ℝ)^2 * log q < (b : ℝ))
    (hf : Fits (log q) b m (Xval b m * (b : ℝ) ^ 2) ((b : ℝ) ^ 3 / Xval b m) N δ)
    (H : Band) (d : ℕ) (w : Nat.Primes → ℝ)
    (hH : H.carrier ⊆ Set.Icc (1 / (b : ℝ)) b)
    (hw : ∀ p, 0 ≤ w p)
    (hw' : ∀ p, w p ≤ log p.val / p.val)
    (h : Smoothed b m q H d w) :
    ∃ L core, RegularL b m q L core ∧ BandExcess b m q H core d w := by
  obtain ⟨W, hW, hlip, hprob, hsmooth⟩ := h
  let X := Xval b m
  let U := X * (b : ℝ) ^ 2
  let M := (b : ℝ) ^ 3 / X
  let x (p : Nat.Primes) := log p.val - log X
  have hb : 0 < (b : ℝ) := zero_lt_one.trans hf.one_lt
  have hX : 0 < X := mul_pos (pow_pos hf.m_pos _) (pow_pos hb _)
  have hU : 0 < U := by unfold U; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hN : 0 < N := by exact_mod_cast hf.n_pos
  have hB : 0 < log q := log_pos hq
  have hδ := hf.trim_pos
  -- Relevant sample: size, spacing, weights.
  obtain ⟨P, hcard, hP⟩ := primeWindow hb hX
  have hspace : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 1 / U ≤ |x p - x p'| := by
    intro p hp p' hp' hne
    unfold x
    rw [sub_sub_sub_cancel_right]
    exact log_separation p.property.pos p'.property.pos ((hP _).mp hp).2 ((hP _).mp hp').2
      (fun he ↦ hne (Nat.Primes.coe_nat_injective he))
  have hbound : ∀ p ∈ P, w p ∈ Set.Icc 0 M := fun p hp ↦ ⟨hw p,
    (hw' p).trans (weight_bound hb hX hf.log_bound ((hP _).mp hp))⟩
  -- Sample and exponentiate.
  have hmcard : N ≤ m ^ 100 := by exact_mod_cast hf.count
  have hm : 0 < m := by exact_mod_cast hf.m_pos
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hm1) (one_le_pow₀ hf.one_lt.le)
  have hlarge : 27 * (q : ℝ)^2 * log q < U :=
    hbig.trans_le (le_trans (show (b : ℝ) ≤ (b : ℝ)^2 by nlinarith [hf.one_lt])
      (le_mul_of_one_le_left (sq_nonneg _) hX1))
  obtain ⟨g, hall⟩ := SquareMesh.make (N := N) hq2 hf.n_pos hlarge hf.room
  have hdisp := hall P X fun p hp ↦ ((hP p).mp hp).2
  obtain ⟨a, ha, hsample⟩ := g.sample hdisp hW hlip hprob hf.window hδ
    (fun p hp p' hp' hne ↦ hf.width.trans_le (hspace p hp p' hp' hne))
    hM hbound hf.m_pos hf.tilt hf.union_bd
  obtain ⟨L, core, hreg, hscore⟩ := g.realize hb (zero_lt_one.trans hq) ha hmcard hδ
    hf.small hf.buffer hf.loss
  -- Transfer the excess throughout H.
  refine ⟨L, core, hreg, ?_⟩
  intro s hs
  have hs0 := H.pos_of_mem hs
  have ht : |log s| ≤ log b := by
    obtain ⟨hs₀, hs₁⟩ := hH hs
    refine abs_le.mpr ⟨?_, log_le_log hs0 hs₁⟩
    simpa using log_le_log (by positivity) hs₀
  have hsm := hsmooth s hs
  rw [tsum_eq_sum (s := P)] at hsm
  swap
  · intro p hp
    rw [ite_eq_right, mul_zero]
    intro hv
    exact hp ((hP p).mpr (smooth_support hf.one_lt hX ht (by exact_mod_cast p.property.pos) hv))
  have herr : 2 * log b / log q * M + P.card * (M * (2 * (log q / N))) ≤
      (b : ℝ) / m / 2 := by
    refine le_trans ?_ hf.errors
    gcongr
  have Hfin := hsm.trans ((hsample _ ht).trans
    (add_le_add (add_le_add_left (hscore P hw hs0 hX) _) herr))
  change _ ≤ core.weight (s / X) w
  linarith only [Hfin]


theorem rounded : RoundStatement := by
  intro q J hq hJ
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hq2 : 2 ≤ (q : ℝ) := by exact_mod_cast (show 2 ≤ q from hq)
  have hb : Tendsto (fun b : ℕ ↦ (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_fits (log_pos hq') hJ,
    hb.eventually (eventually_gt_atTop (27 * (q : ℝ)^2 * log q))] with b h hbig
  obtain ⟨_, _, hf⟩ := h
  exact roundScale hq' hq2 hbig hf

end FieldTarget.SquareRound

#print axioms FieldTarget.SquareRound.rounded
