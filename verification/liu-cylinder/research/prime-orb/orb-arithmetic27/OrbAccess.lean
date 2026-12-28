import OrbThird
import OrbDirect
import Orb81

/-!
## Access to each transformed term on the actual two cylinders

The tag of each summand is preserved up to the summation. The same
digit-prime price applies whether one asks to see these terms, their
two totals, or the first total with a literal short suffix.
-/
noncomputable section
namespace OrbArithmetic.Cylinders
open Filter NumberField Real FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction DigitSum FieldTarget.WordTrial Signed
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
set_option linter.concreteInstances false
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

variable {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {Q : DigitPrime K} {sa : ScaleParams} {H : ColdPrice A} {i : K →+* A}
  {J : ColdPrice (ZMod Q.q)}

theorem unchanged {G : ColdPrice K} {m n : ℕ} [NeZero n] {E ι X : Type}
    [Finite E] [Nonempty E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}
    {y : Fin n → E → 𝓞 K} {f : (Fin n → Word m) → X} (hf : Function.Injective f) :
    observedGain (m := m) G J V a y f = gain G J V a (visible Q m y) := by
  unfold observedGain gain
  rw [visible_eq]
  have eq : observation (m := m) V a y f =
      observation V a y (id : (Fin n → Word m) → _) := by
    ext u x z
    simp only [observation,View.rel_sup,View.rel_copy,Function.comp_apply,id_eq,hf.eq_iff]
  rw [eq]

theorem cheap [IsGalois ℚ K] (hq : 1000000 ≤ Q.q)
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
    Admissible Q s C V lows y →
    ∀ {X : Type} (f : (Fin n → Word s.m) → X),
      observedGain (H.restrict i) J V lows y f ≤ ε := by
  filter_upwards [Windows.direct_joint Q hq sa C hε] with s hs
  intro g hex E _ _ ι _ n _ V lows y adm X f
  exact hs g hex H i hPF adm J hred (f ∘ tuple Q s.m y)
    (fun _ _ h => congrArg f (funext fun j => congrArg (word Q s.m) (h j)))

theorem paid [IsGalois ℚ K] (hq : 1000000 ≤ Q.q)
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K},
    Admissible Q s C V a y →
    ∀ (P R : Type) [Field P] [Field R] [IsAlgClosed P] [IsAlgClosed R]
      [CharP P 277] [CharP R 139] (d : ℕ) (e : Packing d (extra s.m))
      (t : Choices d (extra s.m) n),
    let G := H.restrict i
    observedGain (m := s.m) G J V a y (before P R e t) = gain G J V a (visible Q s.m y) ∧
    observedGain (m := s.m) G J V a y (totals P R e t) = gain G J V a (visible Q s.m y) ∧
    observedGain (m := s.m) G J V a y (before P R e t) ≤ ε ∧
    observedGain (m := s.m) G J V a y (totals P R e t) ≤ ε ∧
    observedGain (m := s.m) G J V a y (first P R e t) ≤ ε := by
  filter_upwards [cheap hq hPF hred sa C hε] with s hs
  intro g hex E _ _ ι _ n _ V a y adm P R _ _ _ _ _ _ d e t
  exact ⟨unchanged (access P R e t),unchanged (injective P R e t),
    hs g hex adm _,hs g hex adm _,hs g hex adm _⟩

variable (P R : Type) [Field P] [Field R] [IsAlgClosed P] [IsAlgClosed R]
  [CharP P 277] [CharP R 139]

theorem at_least {G : ColdPrice K} {m n : ℕ} [NeZero n] {E ι : Type}
    [Finite E] [Nonempty E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}
    {y : Fin n → E → 𝓞 K} {r : ReadFrame} {B : ℝ}
    (hx : ∀ j u, u ∈ r.anchors → V.center.Has u (y j))
    (hg : rate r * extra m * log 2 - B ≤ gain G J V a (visible Q m y))
    {d : ℕ} (e : Packing d (extra m)) (t : Choices d (extra m) n) :
    rate r * ((extra m:ℝ) - missed d (extra m)) * log 2 - B ≤
      observedGain (m := m) G J V a y (first P R e t) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h := (fiber_bound (H := G) (J := J) (a := a) (m := m) hx
    (first P R e t) (first_fiber P R e t)).1
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul] at h
  refine le_trans ?_ h
  rw [le_sub_comm,div_le_iff₀ hn]
  linear_combination (n : ℝ) * hg

include P R in
/-- One actual 277 reading on each complete block, plus a literal tail. -/
theorem one_cap [IsGalois ℚ K] (hq : 1000000 ≤ Q.q)
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (d : ℕ) : PartialCap Q sa (H.restrict i) J := by
  intro C
  refine ⟨1,2/3,by norm_num,?_⟩
  filter_upwards [cheap hq hPF hred sa C one_pos] with s hs
  intro g he E _ _ ι _ n _ V a y adm _
  let e := pack d (extra s.m)
  let t : Choices d (extra s.m) n := fun _ _ _ => ordinary d
  exact ⟨_,first P R e t,_,first_fiber P R e t,two_thirds d (extra s.m) n,hs g he adm _⟩

include P R in
/-- Last-mask measurements paired with an exact copy of the short tail. -/
theorem pair_cap [IsGalois ℚ K] (hq : 1000000 ≤ Q.q)
    (hPF : H.ProductFormulaAt i) (hred : IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (d : ℕ) : PartialCap Q sa (H.restrict i) J := by
  intro C
  refine ⟨1,1,by norm_num,?_⟩
  filter_upwards [cheap hq hPF hred sa C one_pos] with s hs
  intro g he E _ _ ι _ n _ V a y adm _
  let e := pack d (extra s.m)
  let t : Choices d (extra s.m) n := fun _ _ _ => ordinary d
  exact ⟨_,totals P R e t,1,singleton (injective P R e t),by simp,hs g he adm _⟩

#print axioms cheap
#print axioms paid
#print axioms at_least
#print axioms one_cap
#print axioms pair_cap
end OrbArithmetic.Cylinders
