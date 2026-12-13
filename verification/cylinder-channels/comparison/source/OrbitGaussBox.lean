import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.DirichletAPI
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Contour

/-!
# Finite common pole sets for the selected contour

Adapted from OpenAI math, Primes/Gaussian/Proof, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The rectangle and residue verification are retained here. Selection needs
only a box for the winning direction and no uniform smoothed formula.
-/
namespace FieldTarget.OrbitGauss
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
open Filter Set
open scoped Topology ComplexConjugate

variable {δ c : ℝ}

private lemma avoid {s : Set ℝ} (hs : s.Finite) {x y : ℝ} (hxy : x < y) :
    ∃ z ∈ Ioo x y, z ∉ s := by
  by_contra! h
  exact (Ioo_infinite hxy) (hs.subset h)

/-- Choose a rectangle around the pole using only local finiteness. -/
private lemma rectangle (s : Set ℂ) (ρ : ℂ)
    (hδ : 0 < δ) (hc : 0 < c)
    (hf : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, 1 / 2 < z.re) → (K ∩ s).Finite) :
    ∃ a ∈ Ioo (1 / 2) (1 / 2 + δ), ∃ H > |ρ.im|, 32 ≤ c * H ^ 2 ∧
    ∃ S : Finset ℂ,
      (∀ z ∈ S, a < z.re ∧ |z.im| < H) ∧
      ∀ z, z ∈ S ↔ a ≤ z.re ∧ z.re < 1 ∧ |z.im| ≤ H ∧ z ∈ s := by
  obtain ⟨x, hx₁, hx₂⟩ := exists_between (show (1 : ℝ) / 2 < 1 / 2 + δ by linarith)
  let L := max |ρ.im| (Real.sqrt (32 / c))
  let K := (Icc x 1) ×ℂ (Icc (-(L + 1)) (L + 1))
  have hK := hf K (isCompact_Icc.reProdIm isCompact_Icc)
    (fun z hz => hx₁.trans_le (Complex.mem_reProdIm.mp hz).1.1)
  obtain ⟨a, ha, hn⟩ := avoid (hK.image Complex.re) hx₂
  obtain ⟨H, hH, hm⟩ := avoid (hK.image (fun z => |z.im|)) (show L < L + 1 by linarith)
  refine ⟨a, ⟨hx₁.trans ha.1, ha.2⟩, H, (le_max_left _ _).trans_lt hH.1, ?_, ?_⟩
  · rw [← div_le_iff₀' hc]
    calc
      _ = Real.sqrt (32 / c) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hH.1.le) _
  · let t := {z : ℂ | a ≤ z.re ∧ z.re < 1 ∧ |z.im| ≤ H ∧ z ∈ s}
    have hsub : t ⊆ K ∩ s := by
      rintro z ⟨hle, hlt, hy, hs⟩
      exact ⟨Complex.mem_reProdIm.mpr
        ⟨⟨ha.1.le.trans hle, hlt.le⟩, abs_le.mp (hy.trans hH.2.le)⟩, hs⟩
    have ht := hK.subset hsub
    refine ⟨ht.toFinset, ?_, fun _ => ht.mem_toFinset⟩
    intro z hz
    have hz' := ht.mem_toFinset.mp hz
    exact ⟨hz'.1.lt_of_ne (fun e => hn ⟨z, hsub hz', e.symm⟩),
      hz'.2.2.1.lt_of_ne (fun e => hm ⟨z, hsub hz', e⟩)⟩

private lemma exists_goodBox
    {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d : ℕ}
    (h : PrimeAnalytic w r d)
    (hδ : δ < 1 / 1000)
    {a H : ℝ} (ha : a ∈ Ioo (1 / 2) (1 / 2 + δ))
    (hH : 0 < H) (hhigh : 32 ≤ c * H ^ 2)
    {S : Finset ℂ}
    (hint : ∀ z ∈ S, z.re ∈ Ioo a 1 ∧ |z.im| < H)
    (hS : ∀ z : ℂ, a ≤ z.re → z.re < 1 → |z.im| ≤ H → r z ≠ 0 → z ∈ S) :
    ∃ F : ℂ → ℂ, AtTwo F w ∧ GoodBox F r (insert 1 S) δ c a H := by
  classical
  obtain ⟨F, han, hr⟩ := h.hasResidues
  have inside (z : ℂ) (hz : z ∈ insert 1 S) :
      z.re ∈ Ioo a 2 ∧ z.im ∈ Ioo (-H) H := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simpa [hH] using (show a < 1 by linarith [ha.2])
    · exact ⟨⟨(hint z hz).1.1, (hint z hz).1.2.trans (by norm_num)⟩,
        abs_lt.mp (hint z hz).2⟩
  refine ⟨F, fun z hz => (hr z (by rw [hz]; norm_num)).2, Ioo_subset_Icc_self ha,
    by linarith [ha.2], hH, hhigh, inside, ?_, ?_⟩
  · intro z hx hy hz
    rw [Finset.mem_insert, not_or] at hz
    have hzero : r z = 0 := by
      rcases lt_trichotomy z.re 1 with lt | eq | gt
      · by_contra ne
        exact hz.2 (hS z hx.1 lt (abs_le.mpr hy) ne)
      · rw [h.boundary z eq, ite_eq_right hz.1]
      · exact (hr z gt).1
    simpa [hzero] using (han z (ha.1.trans_le hx.1)).differentiableAt
  · intro z hz
    have hz' := ha.1.trans (inside z hz).1.1
    simpa only [mul_comm] using HasResidues.tendsto_residue (han z hz')

theorem boxes {G : Type} [Finite G]
    {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {d : ℕ}
    (h : ∀ g, PrimeAnalytic (w g) (r g) d)
    (hδ : 0 < δ) (hδ' : δ < 1 / 1000) (hc : 0 < c)
    {ρ : ℂ} (hρ : 1 / 2 + δ < ρ.re) (hρ' : ρ.re < 1) (hρpole : ∃ g, r g ρ ≠ 0) :
    ∃ S : Finset ℂ, ρ ∈ S ∧ (∀ z ∈ S, 1/2 < z.re ∧ z.re < 1) ∧
      (∀ z ∈ S, ∃ g, r g z ≠ 0) ∧ ∀ g, ∃ (a H : ℝ) (F : ℂ → ℂ),
        AtTwo F (w g) ∧ GoodBox F (r g) (insert 1 S) δ c a H := by
  classical
  let s := ⋃ g, Function.support (r g)
  have hf (K : Set ℂ) (hK : IsCompact K) (hRe : ∀ z ∈ K, 1 / 2 < z.re) :
      (K ∩ s).Finite := by
    rw [show K ∩ s = ⋃ g, K ∩ Function.support (r g) from inter_iUnion K _]
    exact finite_iUnion (fun g => (h g).hasResidues.finite hK hRe)
  obtain ⟨a, ha, H, hH, hhigh, S, hlo, hS⟩ := rectangle s ρ hδ hc hf
  have hi (z : ℂ) (hz : z ∈ S) : z.re ∈ Ioo a 1 ∧ |z.im| < H :=
    ⟨⟨(hlo z hz).1, ((hS z).mp hz).2.1⟩, (hlo z hz).2⟩
  have hr (z : ℂ) (hz : z ∈ S) : ∃ g, r g z ≠ 0 :=
    mem_iUnion.mp ((hS z).mp hz).2.2.2
  refine ⟨S, (hS ρ).mpr ⟨by linarith [ha.2], hρ', hH.le, mem_iUnion.mpr hρpole⟩,
    fun z hz => ⟨ha.1.trans (hi z hz).1.1, (hi z hz).1.2⟩, hr, fun g => ⟨a,H,?_⟩⟩
  exact exists_goodBox (h g) hδ' ha ((abs_nonneg _).trans_lt hH) hhigh hi
    (fun z hz hz' hy hn => (hS z).mpr ⟨hz, hz', hy, mem_iUnion.mpr ⟨g, hn⟩⟩)

end FieldTarget.OrbitGauss

#print axioms FieldTarget.OrbitGauss.boxes
