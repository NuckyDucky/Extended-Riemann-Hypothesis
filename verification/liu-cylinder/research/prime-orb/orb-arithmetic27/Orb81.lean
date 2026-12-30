import OrbJoint
import OrbSigned

/-!
## The original 81-bit proposal at the field prices

The pairing includes a literal copy of any incomplete last block.
One display ignores that block. The proof pays for each such bit in full.
-/
namespace OrbArithmetic
open Filter NumberField Real FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction DigitSum FieldTarget.WordTrial
attribute [local instance] readKnowledge

variable {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {Q : DigitPrime K} {sa : ScaleParams} {H : ColdPrice A} {i : K →+* A}
  {J : ColdPrice (ZMod Q.q)}

theorem loss81 (r n : ℕ) :
    log (↑(2^((3^3*(r / 3^(3+1))+r%3^(3+1))*n) : ℕ)) =
      n * (r - (54:ℝ)*(r/81:ℕ)) * log 2 := by
  have h : 3^3*(r / 3^(3+1))+r%3^(3+1) + 54*(r/81) = r := by omega
  have he := congrArg (fun a : ℕ => (a:ℝ)) h
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul]
  push_cast at he ⊢
  linear_combination (n : ℝ) * log 2 * he

theorem signed_floor {G : ColdPrice K} {m n : ℕ} [NeZero n] {E ι : Type}
    [Finite E] [Nonempty E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}
    {y : Fin n → E → 𝓞 K} {r : ReadFrame} {B : ℝ}
    (hx : ∀ j u, u ∈ r.anchors → V.center.Has u (y j))
    (hg : rate r * extra m * log 2 - B ≤ gain G J V a (visible Q m y))
    (e : Signed.Packing 3 (extra m)) :
    rate r * (54 * ↑(extra m / 81 : ℕ)) * log 2 - B ≤
      observedGain (m := m) G J V a y (Signed.report (n := n) e) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h := (fiber_bound (H := G) (J := J) (a := a) (m := m) hx
    (Signed.report e) (Signed.ambiguity e)).1
  rw [loss81] at h
  refine le_trans ?_ h
  rw [le_sub_comm,div_le_iff₀ hn]
  linear_combination (n : ℝ) * hg

theorem paired_price {G : ColdPrice K} {m n : ℕ} [NeZero n] {E ι : Type}
    [Finite E] [Nonempty E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}
    {y : Fin n → E → 𝓞 K} (e : Signed.Packing 3 (extra m)) :
    observedGain (m := m) G J V a y (Signed.paired (n := n) e) = gain G J V a (visible Q m y) := by
  unfold observedGain gain
  rw [visible_eq]
  have eq : observation (m := m) V a y (Signed.paired (n := n) e) =
      observation V a y (id : (Fin n → Word m) → _) := by
    ext u x z
    simp only [observation,View.rel_sup,View.rel_copy,Function.comp_apply,id_eq,
      (Signed.paired_injective e).eq_iff]
  rw [eq]

theorem actual_signed [IsGalois ℚ K] (hq : 1000000 ≤ Q.q)
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) : PartialCap Q sa (H.restrict i) J := by
  intro C
  have ev : ∀ᶠ m : ℕ in atTop, (324:ℝ) + 0 * slack m ≤ 1 * extra m :=
    OrbitSurplus.reserve _ _ one_pos
  refine ⟨1,1/2,by norm_num,?_⟩
  filter_upwards [actual_observation hq hPF hred sa C one_pos,
    Scale.tendsto_m.eventually ev] with s hs hm
  intro g he E _ _ ι _ n _ V a y adm _
  let e := Signed.pack 3 (extra s.m)
  refine ⟨_,Signed.report e,_,Signed.ambiguity e,?_,hs g he adm _⟩
  simp only [zero_mul,add_zero,one_mul] at hm
  have large : 324 ≤ extra s.m := by exact_mod_cast hm
  have hh : (extra s.m:ℝ) ≤ 108 * ↑(extra s.m / 81 : ℕ) := by
    exact_mod_cast (by omega : extra s.m ≤ 108 * (extra s.m / 81))
  rw [loss81]
  have hl : 0 < log 2 := log_pos (by norm_num)
  linear_combination (n:ℝ) * log 2 / 2 * hh

/-- The signed one-report contradiction itself, with no sketch assumption. -/
theorem signed_exclusion [IsGalois ℚ K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) : ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  exact no_excess_of_partial (circuits Q hq sa _ J) (actual_signed hq hPF hred sa)

#print axioms signed_floor
#print axioms paired_price
#print axioms actual_signed
#print axioms signed_exclusion
end OrbArithmetic
