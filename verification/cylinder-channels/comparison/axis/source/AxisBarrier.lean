import OrbitGuard

/-!
# The price obstruction before any distribution theorem

We keep the signed direction free. A terminal block and an auxiliary
split prime give a separate obstruction for each automorphism, without
using an asymptotic for that automorphism. Sensor installation and the
conjugation step follow OrbitPrices and OpenAI math, Activation/Theorem
and Activation/High/Bridge, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0.
-/
namespace FieldTarget.AxisBarrier
open Real NumberField Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Activation Primes OAI.NumberTheory.Transcendence.Tensor
open OrbitPrices
open private conjugate_view height_range reduction from CylinderCeiling
open private step from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge

def Locked {q : ℕ} {P : ScaleParams} (s : Scale q P)
    (wa wb : Nat.Primes → ℝ) (d : ℕ) (C A : ℝ) : Prop :=
  ∃ cost : High.Hist → ℝ, High.Step s wa wb (High.height s d C) cost ∧
    ∃ ell : ℝ, 1 < ell ∧ log ell ≤ A * (s.m : ℝ)^2 ∧
      ∀ hist, High.Covers (High.radius P) hist ell → cost [] + 1 < cost hist

def Split (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ᶠ m : ℝ in atTop, ∃ p : Nat.Primes,
    m ^ 2 ≤ log p.val ∧ log p.val ≤ 2 * m ^ 2 ∧ Splits K p

def Barrier (K : Type) [Field K] [NumberField K] (q : ℕ) : Prop :=
  ∀ P : ScaleParams, ∃ C A : ℝ, ∀ᶠ s in Scale.large q P,
    ∀ g : Gal(K/ℚ), Locked s (primeWeight g) (primeWeight (1 : Gal(K/ℚ)))
      (Module.finrank ℚ K) C A

theorem obstruct [Mask.Law] [Sensors.Law] [Gain.Law] (tr : Transfer.Theorem)
    {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
    (auxiliary : Split K) (Q : DigitPrime K)
    (H : ColdPrice A) (i : K →+* A) (hf : H.ProductFormulaAt i)
    (J : ColdPrice (ZMod Q.q)) (hJ : Extraction.IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (C : ℕ) :
    ∃ A : ℝ, ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ),
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
        ceiling K sa < gain (H.restrict i) J V lows y →
        Locked s (primeWeight g) (primeWeight (1 : Gal(K/ℚ))) (Module.finrank ℚ K) C A := by
  obtain ⟨r,hr⟩ := exists_nat_gt (Q.c + (C:ℝ))
  have hr' : 0 < r := by
    exact_mod_cast (add_pos_of_pos_of_nonneg Q.c_pos (Nat.cast_nonneg C)).trans hr
  have ht : Tendsto (fun s => r * s.m) (Scale.large Q.q sa) atTop :=
    tendsto_atTop_mono (fun s => Nat.le_mul_of_pos_left s.m hr') Scale.tendsto_m
  refine ⟨2*(r:ℝ)^2,?_⟩
  have read := OrbitReadout.fixed K 1 (OrbitUnitHigh.site sa) zero_le_one
  filter_upwards [OrbitLow.install tr Q sa C 0,
    (tendsto_natCast_atTop_atTop.comp ht).eventually auxiliary,
    ht.eventually read] with s low aux readout
  obtain ⟨p, hp, hp', hs⟩ := aux
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨ρ⟩ := hs.exists_map
  obtain ⟨J', hJ'⟩ := reduction hf ρ
  obtain ⟨h0, hw⟩ := height_range (Q := Q) s C
  have haux : log p.val ≤ 2 * (r:ℝ)^2 * (s.m:ℝ)^2 := by
    change log p.val ≤ 2 * ((↑(r*s.m):ℝ))^2 at hp'
    rwa [Nat.cast_mul,mul_pow,← mul_assoc] at hp'
  have hwidth : High.height s (Module.finrank ℚ K) C ≤ 1 * (↑(r*s.m):ℝ) := by
    rw [Nat.cast_mul,one_mul]
    exact hw.trans (mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg _))
  intro g E _ _ ι _ n _ V lows y adm hgain
  let j := g⁻¹
  obtain ⟨S, hS, hc, cover, cert⟩ := low (H.global i) adm
  have hz (k : Fin n) (e : E) :
      WidthLE ((j • y) k e) (High.height s (Module.finrank ℚ K) C) :=
    (adm.height k e).map (MulSemiringAction.toRingHom _ _ j)
  have elig : ∀ k, High.Eligible s g V S ((j • y) k) := by
    intro k
    have aux : High.Eligible s j⁻¹ V S ((j • y) k) := cert j k
    rw [show j⁻¹ = g from inv_inv _] at aux
    exact aux
  refine ⟨_, step hf h0 hz hc elig, p.val, by exact_mod_cast p.property.one_lt, haux, ?_⟩
  intro hist cov
  by_contra! cost
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  change (High.install (High.shape (High.radius sa)) (j • y) S hist).bar V (H.global i) / n ≤
    S.bar V (H.global i) / n + 1 at cost
  rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne'] at cost
  let T := High.install (High.shape (High.radius sa)) (j • y) S hist
  have hT : T.bar V (H.global i) ≤ S.bar V (H.global i) + 1 * n := cost
  have small : ∀ k, T.CoversSmall ((j • y) k) p.val (1 / 100) (OrbitUnitHigh.site sa) :=
    cov.install_covers _ _ (High.shape_small _) (fun _ _ => High.shape_high_core) _
  have hread := readout H i Q J hJ p.val ρ J' hJ' hp V lows (j • y) T
    (fun a => (cover a).mono (fun _ _ => High.install_has_old _ _ _)) small (fun j e => (hz j e).mono hwidth)
  rw [conjugate_view] at hread
  apply hgain.not_ge
  rw [gain, H.restrict_center]
  rw [pow_zero,div_one] at hS
  change _ ≤ H.center V + _ + _ at hS
  rw [div_le_iff₀ (by exact_mod_cast NeZero.pos n)]
  rw [ceiling_eq]
  linarith only [hS,hT,hread]

attribute [local instance] readKnowledge

/-- A price is needed only on the embedding used for this field. -/
def EmbeddingPrice : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (i : K →+* AlgebraicClosure ℚ),
    ∃ C : ColdPrice (AlgebraicClosure ℚ), C.ProductFormulaAt i

theorem supply (hp : EmbeddingPrice)
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (hsplit : Split K) :
    ∃ q : ℕ, q.Prime ∧ Barrier K q := by
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨H,hf⟩ := hp i
  obtain ⟨J,hJ⟩ := reduction hf Q.res
  refine ⟨Q.q,Q.prime_q,fun P => ?_⟩
  obtain ⟨C,blocks⟩ := OrbitGuard.crosses (OrbitContext.from_circuits
    (OrbitJob.digit Fan.splitting Resonance.pulse Q hq.le P (H.restrict i) J))
  obtain ⟨A,hA⟩ := obstruct Transfer.transfer hsplit Q H i hf J hJ P C
  refine ⟨C,A,?_⟩
  filter_upwards [blocks,hA] with s hs cap
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,R,hr,b⟩ := hs
  obtain ⟨_,ad,price⟩ := b.realize
  exact fun g => cap g ad (hr.trans_le price)

end FieldTarget.AxisBarrier

#print axioms FieldTarget.AxisBarrier.obstruct
#print axioms FieldTarget.AxisBarrier.supply
