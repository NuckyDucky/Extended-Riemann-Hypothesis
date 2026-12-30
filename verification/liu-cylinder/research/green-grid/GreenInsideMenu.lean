import GreenInsideTransfer
import AxisColorCells

/-! Pick a common direction and weight from local choices on separated
log intervals. No polynomial approximation is used in this selection. -/
noncomputable section
namespace GreenInsideMenu
open FieldTarget NumberField Finset Filter Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

def Legal (q : ℕ) (W : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ W x) ∧ (∀ x y, W x ≤ W y + |x-y|) ∧
  (∀ x (S : Finset ℤ), ∑ k ∈ S, W (x + k * log q) ≤ 1)

def Hits (b m q d : ℕ) (w : Nat.Primes → ℝ) (W : ℝ → ℝ) (u : ℝ) : Prop :=
  log q / d + 2 * ((b : ℝ) / m) ≤ ∑' p : Nat.Primes, w p *
    (if |log p.val - log (Xval b m) + u| ≤ log b / 2 then
      W (log p.val - log (Xval b m) + u) else 0)

variable {K : Type} [Field K] [NumberField K]

def Local (K : Type) [Field K] [NumberField K] (b m q : ℕ) (c : ℝ) : Prop :=
  ∃ (R n : ℕ) (_ : 0 < R) (g : Fin R → Gal(K/ℚ)) (W : Fin R → ℝ → ℝ)
    (x : Fin n → ℝ),
    R * ⌈c * log m⌉₊ ≤ n ∧
    (∀ i j, i ≠ j → x i + c < x j ∨ x j + c < x i) ∧
    ∀ i, ∃ r, Legal q (W r) ∧ ∀ u ∈ Set.Icc (x i) (x i+c),
      u ∈ Set.Icc 0 (log b) ∧ Hits b m q (Module.finrank ℚ K) (primeWeight (g r)) (W r) u

theorem pack {b m q : ℕ} {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2)
    (hb : 1 ≤ b) (hm : 1/c ≤ log m) (h : Local K b m q c) :
    ∃ g : Gal(K/ℚ), ∃ H, RegularH b m c H ∧
      Smoothed b m q H (Module.finrank ℚ K) (primeWeight g) := by
  obtain ⟨R,n,hR,g,W,x,hn,hs,hwin⟩ := h
  let k := ⌈c * log m⌉₊
  have hbase : 1 ≤ c * log m := by linarith only [(div_le_iff₀ hc).mp hm]
  have hm0 : 0 < log m := lt_of_lt_of_le (by positivity) hm
  have hl : c * log m ≤ k := Nat.le_ceil _
  have hk : (k : ℝ) ≤ log m := by
    have e : (k : ℝ) < c * log m + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hbase,e,mul_le_mul_of_nonneg_right hc' hm0.le]
  choose winner hgood using hwin
  have : NeZero R := ⟨hR.ne'⟩
  have he : (univ : Finset (Fin R)).card * k ≤ (univ : Finset (Fin n)).card := by
    simpa only [card_univ,Fintype.card_fin] using hn
  obtain ⟨r,_,hr⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun i _ => mem_univ (winner i)) univ_nonempty he
  obtain ⟨S,hS,heq⟩ := exists_subset_card_eq hr
  have same : ∀ i ∈ S, winner i = r := fun _ hi => (mem_filter.mp (hS hi)).2
  have hpos : 0 < S.card := by
    rw [heq]
    exact_mod_cast (show 0 < (k : ℝ) by linarith only [hl,hbase])
  obtain ⟨i,hi⟩ := card_pos.mp hpos
  have hlegal : Legal q (W r) := (same i hi) ▸ (hgood i).1
  obtain ⟨H,hH,hits⟩ := AxisColor.assemble S x hc le_rfl hb (by rwa [heq])
    (by rw [heq]; exact hk.trans (le_mul_of_one_le_left hm0.le
      ((one_le_inv₀ hc).mpr (by linarith only [hc'])))) hs
    (Hits b m q (Module.finrank ℚ K) (primeWeight (g r)) (W r))
    (fun j hj => by rw [← same j hj]; exact (hgood j).2)
  exact ⟨g r,H,hH,W r,hlegal.1,hlegal.2.1,hlegal.2.2,hits⟩

theorem frequent {q : ℕ} (hq : 1 < q) {sa : ScaleParams} (hc : sa.c ≤ 1/2)
    (hl : ∃ᶠ t : ℕ in atTop, Local K (q^t) ((q^t)^sa.J) q sa.c) :
    ∃ᶠ t in atTop, GreenOffsetSmooth.witness K q sa t := by
  have hJ := sa.J_large
  have hpos : 0 < sa.J := by omega
  have hm : Tendsto (fun t : ℕ => log (((q^t)^sa.J : ℕ) : ℝ)) atTop atTop :=
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_pow_atTop hpos.ne'))).comp (tendsto_pow_atTop_atTop_of_one_lt hq)
  exact (hl.and_eventually (hm.eventually (eventually_ge_atTop (1/sa.c)))).mono
    fun _ h => pack sa.c_pos hc (Nat.one_le_pow _ _ (by omega)) h.2 h.1

#print axioms pack
#print axioms frequent
end GreenInsideMenu
